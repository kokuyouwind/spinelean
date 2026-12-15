# frozen_string_literal: true

# String#unpack・unpack1 のランダムな差分テスト（docs/decisions/2026-12-15-string-unpack.md）。
#
# ランダムな ASCII の文字列と書式（整数・文字列・ビット・16進・UTF-8・BER・base64・quoted-printable・
# uuencode・位置の型と、修飾子・数・`*`・空白・`#` の注釈・知らない型）で `unpack`・`unpack1`・ブロックつきの `unpack` を呼ぶ
# プログラムを作り、CRuby・Spinel・意味論（CRuby モード / Spinel モード）で実行して stdout と終了ステータスを比べる。
# 例外はクラスとメッセージを出す。意味論の対象外になる呼び出し（ASCII でないバイトの String・2**63 以上の整数を取り出すもの、
# ブロックつきで例外になるもの）は CRuby で前もって調べて外す。
#
# Spinel が CRuby と違う書式（base64 の `m`、quoted-printable の `M`、`u`、修飾子の誤りの例外、数のない `@`、数の 0、
# `pack length too big`。Artifact の下書き T56）を
# 含む呼び出しは、CRuby と意味論だけで比べる。
#
#   harness/unpack_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 400
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/unpack_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
# spinelean の Ruby の文字列リテラルは ASCII だけ
CHARS = (("a".."f").to_a + %w[A Z 0 9 = + / \s _ . ~] + [" ", "\n", "\r", "\t", "\0", "\x01"]).freeze
TYPES = %w[c C s S i I l L q Q j J n N v V a A Z b B h H U w m M u x X @ % k 1].freeze

def rand_str(rng)
  case rng.rand(4)
  when 0 then Array.new(rng.rand(0..12)) { CHARS.sample(random: rng) }.join
  when 1 then Array.new(rng.rand(0..12)) { CHARS[0, 12].sample(random: rng) }.join
  when 2 then [Array.new(rng.rand(1..9)) { "hello world".bytes.sample(random: rng) }.pack("C*")].pack("m").chomp
  else Array.new(rng.rand(0..10)) { %w[= 4 1 a F \r \n x].sample(random: rng) }.join
  end
end

def rand_fmt(rng)
  Array.new(rng.rand(1..4)) do
    t = TYPES.sample(random: rng)
    mods = rng.rand < 0.15 ? %w[_ ! < >].sample(rng.rand(1..2), random: rng).join : ""
    cnt = case rng.rand(6)
          when 0 then "*"
          when 1, 2 then ""
          when 3 then rng.rand(0..3).to_s
          when 4 then rng.rand(0..12).to_s
          else ["", " ", "#c\n"].sample(random: rng)
          end
    t + mods + cnt + (rng.rand < 0.1 ? " " : "")
  end.join
end

# 意味論の対象外になる結果（ASCII でないバイトか名前のない制御文字の String・2**63 以上の整数）
SHOWN = ((32..126).to_a + [7, 8, 9, 10, 11, 12, 13, 27]).freeze
def in_model?(vals)
  vals.all? { |v| v.nil? || (v.is_a?(String) ? v.bytes.all? { SHOWN.include?(_1) } : v.is_a?(Integer) && v < 2**63) }
end

# Spinel が CRuby と違う書式: base64（`=` の後ろの読み方と厳密な m0）・quoted-printable の `=` の読み方・uuencode・
# 修飾子の誤り・数のない @・`@*`・数の 0
def spinel_safe_fmt?(f)
  !f.match?(/[mMu]|[_!<>].*[_!<>]|[^sSiIlLqQjJ][_!<>]|\A[_!<>]|@(?![0-9])|(?<![0-9])0(?![0-9])/)
end

cases = []
while cases.size < count
  s = rand_str(rng)
  f = rand_fmt(rng)
  begin
    a = s.unpack(f)
  rescue ArgumentError, RangeError => e
    a = nil
    # 印字できない文字を含む書式の知らない型の例外は、CRuby がメッセージの書式を escape するので意味論の対象外
    next if e.message.start_with?("unknown") && f.match?(/[^ -~]/)
  end
  next if a && !in_model?(a)
  if a.nil?
    # 例外になる書式の unpack1 は、例外より前に値があればその値
    one = begin
      [s.unpack1(f)]
    rescue ArgumentError, RangeError
      []
    end
    next unless in_model?(one)
  end
  # Spinel と比べる呼び出し: unpack1 とブロックつきは、例外にならず数の足りない nil もない書式だけ（Spinel は unpack1 で後ろの
  # 誤りも例外にし、nil を unpack1 の値にしたりブロックに渡したりする。下書き T56）
  plain = !a.nil? && !a.include?(nil)
  cases << [s, f, !a.nil?, spinel_safe_fmt?(f), plain]
end

def prog(cs, spinel)
  t = +<<~RUBY
    def t(s, f)
      p(s.unpack(f))
    rescue ArgumentError => e
      puts "ArgumentError: " + e.message
    rescue RangeError => e
      puts "RangeError: " + e.message
    end

    def t1(s, f)
      p(s.unpack1(f))
    rescue ArgumentError => e
      puts "ArgumentError: " + e.message
    rescue RangeError => e
      puts "RangeError: " + e.message
    end

    def tb(s, f)
      n = 0
      r = s.unpack(f) { |v| n += 1; p v }
      p [r, n]
    end
  RUBY
  cs.each_with_index do |(s, f, ok, safe, plain), i|
    next if spinel && !safe

    t << "puts \"case #{i}\"\n"
    t << "t(#{s.inspect}, #{f.inspect})\n"
    t << "t1(#{s.inspect}, #{f.inspect})\n" if !spinel || plain
    t << "tb(#{s.inspect}, #{f.inspect})\n" if ok && (!spinel || plain)
  end
  t
end

fixed = <<~RUBY
  x = +"hello"
  p x.unpack("C*"), x.unpack1("a2")
  x << "!"
  p x.unpack("A*")
  p "hello".unpack("l")
  p "hello".unpack1("l")
  p "hello".unpack("l") { |v| v }
RUBY

build = File.join(ROOT, "build", "unpack_check")
FileUtils.mkdir_p(build)
ok = true
safe = cases.count { |c| c[3] }
[["unpack_random.rb", prog(cases, true), true], ["unpack_random_cruby.rb", prog(cases, false), false],
 ["unpack_fixed.rb", fixed, true]].each do |name, src, with_spinel|
  f = File.join(build, name)
  File.write(f, src)
  c = run_cruby(f, timeout: 60)
  abort "unpack-check: CRuby の実行が失敗した（#{name}）: #{c.show[0, 300]}" unless c.status.zero?
  json = JSON.generate(SpinelAst.program(src, f))
  runs = [["意味論(cruby)", run_lean(json, "cruby", timeout: 300)], ["意味論(spinel)", run_lean(json, "spinel", timeout: 300)]]
  runs << ["Spinel", run_spinel(f, build, timeout: 120)] if with_spinel
  runs.each do |who, r|
    next if r.to_h == c.to_h

    ok = false
    diff = c.stdout.lines.zip(r.stdout.lines).each_with_index.find { |(x, y), _| x != y }
    puts "unpack-check: #{name} で #{who} が CRuby と違う: 行 #{diff&.last} #{diff&.first.inspect} #{r.show[0, 300]}"
  end
end

abort "unpack-check: 失敗" unless ok
puts "unpack-check: ok（unpack・unpack1・ブロックつきの unpack の #{cases.size} 件（うち Spinel とも比べたもの #{safe} 件）。" \
     "CRuby・Spinel・意味論が一致）"
