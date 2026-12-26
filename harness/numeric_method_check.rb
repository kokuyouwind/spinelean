# frozen_string_literal: true

# 数のメソッドの、桁数・個数・位置に境目の値や Integer でない数を渡す形のランダムな差分テスト
# （docs/decisions/2026-12-26-numeric-methods.md）。丸め・累乗・変換・`step`・Range の `cover?`・個数の引数・`sum`・並べ替えのブロックなど。
#
#   harness/numeric_method_check.rb [--seed N] [--count N]
#
# CRuby と違う値を返す Spinel の丸め（15 桁から）は、Spinel モードの意味論と Spinel の出力も比べる。

require_relative "random_compare"

seed = 1
count = 100
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/numeric_method_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

INTS = %w[0 1 2 3 -1 -7 12 100].freeze
BIGS = ["2**62", "2**63 - 1", "2**63", "-2**63", "2**64", "2**70"].freeze
FLOATS = ["0.5", "2.5", "-1.5", "1.9", "-0.0", "0.1", "1.0e20", "123.456", "Float::INFINITY", "-Float::INFINITY", "Float::NAN"].freeze
RATS = ["Rational(1, 2)", "Rational(5, 2)", "Rational(-7, 3)", "Rational(3, 1)"].freeze
CPXS = ["Complex(2, 0)", "Complex(1, 2)", "Complex(1.5, 0)"].freeze
OTHERS = ["nil", "true", ":a", "\"2\"", "[1]", "(1..2)"].freeze
# 個数・位置・桁数に渡す値
counts = -> { pick.([INTS, INTS, FLOATS, RATS, CPXS, OTHERS, BIGS].sample(random: rng)) }
nums = -> { pick.([INTS, FLOATS, RATS].sample(random: rng)) }

SHAPES = [
  -> { "#{pick.(FLOATS)}.#{pick.(%w[round floor ceil truncate])}(#{pick.(%w[-2 0 1 2 14 15 16 17 18 22 30 -400]) })" },
  -> { "#{pick.(FLOATS + INTS)}.#{pick.(%w[round floor ceil truncate])}(#{counts.()})" },
  -> { "(#{nums.()}) ** #{nums.()}" },
  -> { "(#{pick.(INTS + BIGS)}).pow(#{nums.()})" },
  -> { "(#{pick.(INTS + BIGS)}).fdiv(#{pick.(RATS + CPXS + FLOATS)})" },
  -> { "(#{pick.(INTS + BIGS)}).digits(#{counts.()})" },
  -> { "(#{pick.(INTS + BIGS)})[#{counts.()}]" },
  -> { "(#{pick.(INTS + BIGS)})[#{counts.()}, #{counts.()}]" },
  -> { "(#{pick.(INTS + BIGS + %w[65 200 0x3042 0x110000])}).chr" },
  -> { "(#{nums.()}).coerce(#{pick.(INTS + FLOATS + RATS + CPXS + OTHERS)})" },
  -> { "(#{nums.()}).#{pick.(%w[between? clamp])}(#{pick.(%w[1 0.5 Rational(1,\ 2)])}, #{pick.(%w[2 2.5 Rational(9,\ 2)])})" },
  -> { "#{pick.(%w[Integer Float])}(#{pick.(FLOATS + RATS + CPXS + OTHERS)})" },
  -> { "[5, 1, 4, 2].#{pick.(%w[first last take drop pop shift rotate delete_at fetch cycle min max combination])}(#{counts.()}).then { |r| r.is_a?(Enumerator) ? r.first(3) : r }" },
  -> { "[1, 2, 3].fill(0, #{counts.()}, #{pick.(%w[1 2.9 nil])})" },
  -> { "[1, 2] * #{pick.(%w[0 2 2.9 -1.5 Rational(5,\ 2) Complex(2,\ 0) Float::NAN nil])}" },
  -> { "\"ab\" * #{pick.(%w[0 2 2.9 -1.5 Rational(5,\ 2) Complex(2,\ 0) Float::NAN nil])}" },
  -> { "\"abc\".#{pick.(%w[[] slice byteslice center ljust rjust])}(#{counts.()})".sub(".[](", ".slice(") },
  -> { "(#{pick.(%w[1..5 1...5 1..2.5 0.5..2.5 1.. ..5 'a'..'c'])}).#{pick.(%w[first last min max])}(#{pick.(INTS + FLOATS.first(4) + RATS + OTHERS.first(3))})" },
  -> { "(#{pick.(%w[1..5 1...5 1..2.5 0.5..2.5 1.. ..5])}).#{pick.(%w[cover? === overlap?])}(#{pick.(RATS + CPXS + OTHERS + %w[(2..3) (2...9) (0.5..) (..3) ("a".."b") ("a"..)])})" },
  -> { "a = []; #{pick.(%w[1 0.5 Rational(1,\ 2) 5])}.step(#{pick.(%w[3 2.5 Rational(7,\ 2) nil "x"])}, #{pick.(%w[1 0.5 Rational(1,\ 2) -1 0 "x"])}) { |x| a << x; break if a.size > 5 }; a" },
  -> { "#{pick.(%w[1 0.5 Rational(1,\ 2)])}.step(#{pick.(%w[3 2.5 Rational(7,\ 2)])}, #{pick.(%w[1 0.5 Rational(1,\ 2) -1])}).#{pick.(%w[to_a size inspect first(2)])}" },
  -> { "(1..#{pick.(%w[3 2.5])}).step(#{pick.(%w[1 0.5 Rational(1,\ 2)])}).to_a" },
  -> { "[#{Array.new(3) { nums.() }.join(", ")}].sum#{pick.(["", "(0.0)", "(Rational(1, 2))", " { |x| x * 2 }"])}" },
  -> { "a = []; [5, 1, 4, 2].#{pick.(%w[each_slice each_cons])}(#{counts.()}) { |xs| a << xs }; a" },
  -> { "a = []; (#{pick.(INTS)}).#{pick.(%w[upto downto])}(#{pick.(INTS + FLOATS + RATS + CPXS + OTHERS)}) { |x| a << x; break if a.size > 5 }; a" },
  -> { "[3, 1, 2].sort { |a, b| #{pick.(["Rational(a - b, 2)", "(a - b) * 0.5", "a <=> b"])} }" },
  -> { "+\"ab\" << #{pick.(%w[65 -1 0x110000 2**62 2**64])}" }
].freeze

HEAD = <<~RUBY
  def tried
    p yield
  rescue ArgumentError, TypeError, NoMethodError, ZeroDivisionError, FloatDomainError, RangeError, IndexError => e
    puts e.class, e.message
  end
RUBY
sources = Array.new(count) { HEAD + Array.new(6) { "tried { #{pick.(SHAPES).call} }\n" }.join }
RandomCompare.compare("numeric-method-check", seed, sources)

# 丸めの桁数の、Spinel モード。結果が int64 に収まらない組（1.0e20 の負の桁数）は対象外で止まるので作らない
EDGE_DIGITS = %w[-1 -5 -18 2147483647].freeze
lines = Array.new(count * 4) do
  f = pick.([-> { pick.(FLOATS) }, -> { (rng.rand * 10.0**rng.rand(-8..8)).inspect }, -> { "-#{rng.rand(1..999) / 1000.0}" }]).call
  digits = rng.rand < 0.8 || f == "1.0e20" ? rng.rand(12..24) : pick.(EDGE_DIGITS)
  "tried { x = [#{f}, 0][0]; x.#{pick.(%w[round floor ceil truncate])}(#{digits}) }\n"
end
source = HEAD + lines.join
build = File.join(ROOT, "build", "numeric_method_check")
path = File.join(build, "#{seed}_#{count}_spinel.rb")
File.write(path, source)
want = run_spinel(path, build)
got = run_lean_input(SpinelAst.program(source, path), ProgramInput.new, "spinel", timeout: 60)
unless want.to_h == got.to_h
  at = want.stdout.lines.zip(got.stdout.lines).index { |a, b| a != b }
  abort "numeric-method-check: Spinel モードの丸めが違います（#{path}、出力の #{at.to_i + 1} 行目）\nSpinel: #{want.show[0, 400]}\n意味論: #{got.show[0, 400]}"
end
puts "numeric-method-check: Spinel モードの丸め #{lines.size} 件が一致"
