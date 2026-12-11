# frozen_string_literal: true

# String と Symbol の問い合わせと新しい String を返すメソッド（docs/decisions/2026-12-11-string-queries.md）のランダムな差分テスト。
#
# 空白・NUL・改行（\r\n）・大文字と小文字を混ぜた短い ASCII の文字列で strip・lstrip・rstrip・chomp・chop・capitalize・swapcase・
# squeeze・chr・to_str・intern・bytesize・ascii_only?・getbyte・slice・[]・ljust・rjust・center・eql?・===・casecmp・casecmp?・
# start_with?・end_with?・delete_prefix・delete_suffix・index・rindex・between?・clamp を呼び、Symbol でも同じ名前の仲間を呼ぶ
# プログラムを作って、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
#
#   harness/str_query_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/str_query_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
ALPHA = ["a", "b", "A", "B", "l", " ", "\t", "\n", "\r", "\0", "x", "-"].freeze
pick_str = lambda do |max = 6|
  case rng.rand(5)
  when 0 then ["", "\r\n", "\n\n", " a ", "hello", "Hello World\r\n"].sample(random: rng)
  else Array.new(rng.rand(0..max)) { ALPHA.sample(random: rng) }.join
  end
end
pick_pad = -> { ["ab", "x", "-=", " "].sample(random: rng) }
pick_int = -> { rng.rand(-8..9) }
pick_sym = -> { %w[a b ab az Zz hello ab_c].sample(random: rng) }

STR0 = %w[strip lstrip rstrip chomp chop capitalize swapcase squeeze chr to_str bytesize ascii_only?].freeze
STR1 = %w[eql? === casecmp casecmp? delete_prefix delete_suffix chomp slice [] index rindex].freeze
SYM0 = %w[upcase downcase capitalize swapcase succ next empty? name id2name length].freeze

# Spinel の `chr` と `s[t]`・`s.slice(t)` は、レシーバや t を NUL で終わる C の文字列のように扱う（reports/2026-12-11-str-nul-chr-aref.md）ので、
# そのレシーバと引数には NUL を入れない
NUL_UNSAFE = %w[chr [] slice].freeze
str_case = lambda do
  raw = pick_str.call
  s = raw.inspect
  recv = ->(f) { NUL_UNSAFE.include?(f) ? raw.delete("\0").inspect : s }
  case rng.rand(9)
  when 0 then f = STR0.sample(random: rng); "#{recv.(f)}.#{f}"
  # Symbol の inspect は識別子の形の名前だけが意味論の対象なので、intern は識別子の形の文字列に
  when 1 then rng.rand(4).zero? ? "#{pick_sym.call.inspect}.intern" : (f = STR0.sample(random: rng); "#{recv.(f)}.#{f}")
  when 2, 3
    f = STR1.sample(random: rng)
    t = NUL_UNSAFE.include?(f) ? pick_str.call(2).delete("\0") : pick_str.call(2)
    f == "[]" ? "#{recv.(f)}[#{t.inspect}]" : "#{recv.(f)}.#{f}(#{t.inspect})"
  when 4 then "#{s}.#{%w[index rindex].sample(random: rng)}(#{pick_str.call(1).inspect}, #{pick_int.call})"
  when 5 then "#{s}.#{%w[getbyte slice].sample(random: rng)}(#{pick_int.call})"
  when 6
    f = %w[ljust rjust center].sample(random: rng)
    rng.rand(2).zero? ? "#{s}.#{f}(#{pick_int.call})" : "#{s}.#{f}(#{pick_int.call}, #{pick_pad.call.inspect})"
  when 7
    f = %w[start_with? end_with?].sample(random: rng)
    "#{s}.#{f}(#{Array.new(rng.rand(0..2)) { pick_str.call(2).inspect }.join(', ')})"
  else
    ws = [pick_str.call(2), pick_str.call(2)].sort
    "#{s}.#{%w[between? clamp].sample(random: rng)}(#{ws.map(&:inspect).join(', ')})"
  end
end

sym_case = lambda do
  s = ":#{pick_sym.call}"
  case rng.rand(5)
  when 0, 1 then "#{s}.#{SYM0.sample(random: rng)}"
  when 2 then "#{s}.#{%w[start_with? end_with?].sample(random: rng)}(#{pick_str.call(2).inspect})"
  when 3 then "#{s}[#{rng.rand(2).zero? ? pick_int.call : pick_str.call(2).delete("\0").inspect}]"
  else
    f = %w[casecmp casecmp? === between? clamp].sample(random: rng)
    f.start_with?("b", "c") && f != "casecmp" && f != "casecmp?" ?
      "#{s}.#{f}(:#{[pick_sym.call, pick_sym.call].min}, :#{[pick_sym.call, pick_sym.call].max})" :
      "#{s}.#{f}(:#{pick_sym.call})"
  end
end

cases = Array.new(count) { rng.rand(4).zero? ? sym_case.call : str_case.call }

line = ->(call) { "begin\n  p(#{call})\nrescue ArgumentError => e\n  puts e.message\nend\n" }

build = File.join(ROOT, "build", "str_query_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "str-query-check: #{label} が違う:\n  期待: #{expected.show[0, 300]}\n  実際: #{actual.show[0, 300]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "str-query-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300))

abort "str-query-check: 失敗" unless ok
puts "str-query-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致）"
