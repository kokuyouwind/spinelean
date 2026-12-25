# frozen_string_literal: true

# バイト列の String（UTF-8 として正しくないリテラル・ASCII-8BIT）のメソッドのランダムな差分テスト
# （docs/decisions/2026-12-24-byte-literals.md）。式展開と Hash のキー（docs/decisions/2026-12-24-binary-keys-symbols.md）も混ぜる。
#
# `"\xFF"`・`"é".b` などを受け手や引数にする呼び出しをランダムに作り、結果と、呼んだ後の受け手を、CRuby と意味論（CRuby モード）、
# Spinel と意味論（Spinel モード）で比べる。CRuby と Spinel は、場合ごとにメソッドに分けた1つのプログラムで一度に動かし、意味論は場合ごとに
# 動かす（1つが意味論の対象外でも、ほかを比べられるように）。--cruby-only では CRuby と意味論だけを比べ、Spinel が CRuby と違う形
# （SPINEL_DIFFERS・SPINEL_DIFFERS_BINARY）も作る。
#
#   harness/byte_str_check.rb [--seed N] [--count N] [--cruby-only] [--show N]

ENV["LC_ALL"] = "C.UTF-8"
Encoding.default_external = Encoding::UTF_8
require_relative "runners"
require "etc"

seed = 1
count = 400
cruby_only = false
show = 5
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  when "--show" then show = Integer(args.shift)
  else abort "usage: harness/byte_str_check.rb [--seed N] [--count N] [--cruby-only] [--show N]"
  end
end

class ByteCaseGen
  BROKEN = ['"\xFF"', '"a\xFFb"', '"\xE3\x81"', '"é\xFF a"', '"\x82x"', '" \xC3é\n"', '"\xF0\x9F\x98"'].freeze
  BINARY = ['"".b', '"abc".b', '"é".b', '"a b\n".b', '"\x80a\xC3".b', '"\xFF\x00".b', '"  B1\xA9 ".b', '"b,\xFF,c".b'].freeze
  PLAIN = ['""', '"a"', '"é"', '"b "', '"\u3042"', '","'].freeze
  # 引数のない読むだけのメソッド
  READS = %w[bytes bytesize length ascii_only? valid_encoding? inspect reverse upcase downcase capitalize swapcase strip lstrip rstrip chomp
             chop squeeze chr chars split lines empty? to_i to_f hex oct ord codepoints b dup scrub to_sym to_s].freeze
  STR_ARG = %w[+ == != < <= > >= <=> eql? include? index rindex start_with? end_with? delete_prefix delete_suffix chomp split partition
               rpartition count delete squeeze casecmp casecmp? lines].freeze
  WRITES = %w[<< concat prepend replace append_as_bytes].freeze

  # Spinel が CRuby と違う形: 壊れた UTF-8 で例外にならないメソッド（下書き reports/2026-12-19-broken-utf8-no-error.md）と、範囲の外の
  # `chr(enc)` のメッセージ（reports/2026-12-24-chr-encoding-range-message.md）
  SPINEL_DIFFERS = /
    \.(?:casecmp\?|(?:tr|tr_s|delete|squeeze|count|to_sym|upcase|downcase|capitalize|swapcase|strip|lstrip|rstrip|split|ord|codepoints|chop|index|rindex)\b)
  /x
  # 受け手がバイト列の String でも Spinel が違うもの
  SPINEL_DIFFERS_BINARY = /
    \.(?:prepend|casecmp\?|include\?|setbyte\(-|unpack1?\("U)| s\ =\ (?:256|12354)\n\ \ r\ =\ s\.chr\(
  /x

  def initialize(rng, cruby_only)
    @rng = rng
    @cruby_only = cruby_only
  end

  def case_body
    loop do
      b = body
      return b if @cruby_only
      next if b.match?(SPINEL_DIFFERS_BINARY)
      return b if !b.match?(SPINEL_DIFFERS) || b.match?(/\As = "[^"]*"\.b\n/)
    end
  end

  def pick(xs) = xs.sample(random: @rng)
  def bytes = pick(@rng.rand(2).zero? ? BROKEN : BINARY)
  def any = pick([BROKEN, BINARY, PLAIN, PLAIN].sample(random: @rng))
  def int = @rng.rand(-4..5)

  # Hash のキーにする値（同じ文字の UTF-8 とバイナリ、制御文字も混ぜる）
  KEYS = ['"\xFF"', '"\xFF".b', '"é"', '"é".b', '"a"', '"a".b', '"\x01".b', '["\xFF".b]', '["a".b, 1]', "1", ":a"].freeze

  def hash_case
    k = pick(KEYS)
    lit = "{ #{Array.new(@rng.rand(0..3)) { |i| "#{pick(KEYS)} => #{i}" }.join(", ")} }"
    pick(["s = #{lit}\n  r = s[#{k}]", "s = #{lit}\n  s[#{k}] = 7\n  r = s.keys.map { |x| x.frozen? }",
          "s = #{lit}\n  r = [s.key?(#{k}), s.fetch(#{k}, 9), s.delete(#{pick(KEYS)}), s.size]",
          "t = \"\\xFFa\".b\n  s = #{lit}\n  s[t] = 1\n  t << \"z\"\n  r = [s[t], s[\"\\xFFa\".b], t]",
          "s = #{lit}\n  r = s.merge({ #{k} => 8 })", "s = #{lit}\n  r = s == { #{k} => 0 }", "s = #{lit}\n  r = s.fetch(#{k})",
          "s = [#{Array.new(4) { pick(KEYS) }.join(", ")}]\n  r = #{pick(["s.uniq", "s.tally", "s.group_by { |x| x }", "s - [#{k}]"])}"])
  end

  # 1つの場合の本体（`r` に結果、`s` に受け手）
  def body
    case @rng.rand(16)
    when 12, 13 then hash_case
    when 14, 15
      parts = Array.new(@rng.rand(1..3)) { pick([any, bytes, '"\x01".b', "1", "nil", "2.5", ":a", "[1]", "1.to_s"]) }
      "s = #{parts[0]}\n  r = \"#{pick(["", "", "-", "é"])}\#{s}#{parts.drop(1).map { "\#{#{_1}}" }.join}#{pick(["", "!", "é"])}\""
    when 0, 1 then "s = #{bytes}\n  r = s.#{pick(READS)}"
    when 2, 3 then "s = #{bytes}\n  r = s.#{pick(STR_ARG)}(#{any})"
    when 4 then "s = #{any}\n  r = s #{pick(%w[+ == != < <=])} #{bytes}"
    when 5 then "s = #{bytes}\n  r = s[#{pick([int.to_s, "#{int}, #{@rng.rand(0..3)}", "#{int}..#{int}", "#{int}..."])}]"
    when 6 then "s = #{bytes}\n  r = s.#{pick(%w[ljust rjust center])}(#{@rng.rand(0..8)}, #{pick(['"-"', '"ab"', '"é"', '"\xFF".b'])})"
    when 7 then "s = #{bytes}\n  r = s.#{pick(["tr(\"a-c\", \"x\")", "sub(\"b\", \"Z\")", "gsub(\"a\", \"\")", "gsub(\"b\", \"\\xFF\".b)", "delete(\"a-b\")", "tr_s(\"ab\", \"c\")"])}"
    when 8, 9
      w = pick(WRITES)
      arg = w == "append_as_bytes" || (w == "<<" && @rng.rand(3).zero?) ? pick(["65", "200", "255"]) : any
      "s = #{pick(["(#{any}).dup", "+#{any}", "String.new(#{any})"])}\n  r = s.#{w}(#{arg})"
    when 10
      pick(["s = #{bytes}.dup\n  r = s.setbyte(#{int}, #{pick([65, 233, 300])})",
            "s = #{bytes}\n  r = s * #{@rng.rand(-1..3)}",
            "s = [#{any}, #{any}, #{pick([any, "1"])}]\n  r = s.join(#{pick(['', any])})",
            "s = #{pick([65, 127, 128, 233, 255, 256, 0x3042])}\n  r = s.chr#{pick(["", "(Encoding::UTF_8)", "(Encoding::BINARY)", '("UTF-8")', '("us-ascii")'])}",
            "s = #{bytes}\n  r = s.unpack#{pick(["", "1"])}(#{pick(['"C*"', '"a*"', '"a1C"', '"U*"', '"n"', '"H*"', '"b*"'])})"])
    else
      pick(["s = #{any}\n  r = \"\#{s}\#{#{any}}\"", "s = #{any}\n  r = \"-\#{s}é\"",
            "s = #{bytes}\n  r = []\n  s.each_char { |c| r << c }", "s = #{bytes}\n  r = 0\n  s.each_byte { |c| r += c }",
            "s = #{bytes}.dup\n  r = s.scrub!(\"?\")", "s = #{bytes}.dup\n  s.freeze\n  r = [s.frozen?, s.dup.frozen?, (s << \"x\")]",
            "s = #{bytes}.dup\n  r = s.force_encoding(#{pick(['"UTF-8"', '"BINARY"'])})"])
    end
  end

  def method_def(i, body)
    enc = @rng.rand(2).zero? ? "  p r.encoding.to_s if r.is_a?(String) && !r.ascii_only?\n" : "  p r.valid_encoding? if r.is_a?(String)\n"
    enc = "" if body.include?("r = 0\n") || body.include?("r = []")
    "def t#{i}\n  #{body}\n  p r\n#{enc}  p s\nrescue ArgumentError, IndexError, RangeError, TypeError, EncodingError, FrozenError => e\n" \
      "  p e.class.to_s, e.message\nend\nputs \"@@#{i}\"\nt#{i}\n"
  end
end

rng = Random.new(seed)
gen = ByteCaseGen.new(rng, cruby_only)
cases = Array.new(count) { |i| gen.method_def(i, gen.case_body) }
build = File.join(ROOT, "build", "byte_str_check")
FileUtils.mkdir_p(build)

# 場合の番号ごとの出力
def split_cases(out) = out.b.split(/^(?=@@\d+$)/n).to_h { |t| [t[2..].to_i, t] }

jobs = [Etc.nprocessors, 4].min
want = Hash.new { |h, k| h[k] = {} }
cases.each_with_index.each_slice((count / jobs.to_f).ceil).with_index.map do |part, k|
  Thread.new do
    path = File.join(build, "b#{seed}_#{k}.rb")
    File.write(path, part.map(&:first).join)
    [["cruby", run_cruby(path, timeout: 60)], *([["spinel", run_spinel(path, build, timeout: 300)]] unless cruby_only)]
  end
end.each { |t| t.value.each { |m, r| want[m].merge!(split_cases(r.stdout)) } }

counts = Hash.new(0)
wrong = []
lock = Mutex.new
queue = cases.each_with_index.to_a
Array.new(jobs) do
  Thread.new do
    while (job = lock.synchronize { queue.shift })
      src, i = job
      json = lock.synchronize { JSON.generate(SpinelAst.program(src, "case #{i}")) rescue ($!.is_a?(SpinelAst::Unsupported) ? nil : raise) }
      want.each_key do |m|
        got = json && run_lean(json, m, timeout: 60)
        lock.synchronize do
          if json.nil? then counts[:"unreadable_#{m}"] += 1
          elsif got.stopped? && (want[m][i].nil? || want[m][i].start_with?(got.stdout.b)) then counts[:"oom_#{m}"] += 1
          elsif want[m][i].nil? then counts[:"missing_#{m}"] += 1
          elsif got.stdout.b == want[m][i] then counts[:"ok_#{m}"] += 1
          else wrong << [m, src, want[m][i], got]
          end
        end
      end
    end
  end
end.each(&:join)
wrong.first(show).each { |m, src, w, got| puts "違う (#{m})\n#{src}  #{m}: #{w.dup.force_encoding("UTF-8").inspect}\n  意味論: #{got.show}" }
puts "byte-str-check: seed=#{seed} 場合 #{count} 個 #{counts.sort.to_h} 違うもの #{wrong.size} 件"
exit(wrong.empty? && counts[:ok_cruby] * 2 > count ? 0 : 1)
