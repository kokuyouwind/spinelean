# frozen_string_literal: true

# 64 ビットを超える整数の計算の、ランダムな差分テスト（docs/decisions/2026-12-25-int-overflow.md）。
#
# `while` の中で増える変数（Spinel が Bignum の型にするもの・しないもの）、大きい Rational、桁あふれを捕まえる rescue・ensure を組み合わせた
# 小さいプログラムを作り、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。harness/ast_growth.rb が、Spinel の
# Bignum の型にしない計算に印をつければ、ここで違いになる。意味論の対象外になったものは数えるだけで、多すぎれば失敗にする。
#
#   harness/int_growth_check.rb [--seed N] [--count N]

require "etc"
require_relative "runners"
Encoding.default_external = Encoding::UTF_8

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/int_growth_check.rb [--seed N] [--count N]"
  end
end

# 1つのプログラムを作る
class Gen
  VARS = %w[a b c d].freeze

  def initialize(rng) = @rng = rng

  def program
    case @rng.rand(10)
    when 0..5 then loop_program
    when 6..7 then rational_program
    else rescue_program
    end
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def var = pick(VARS)
  def small = pick([1, 2, 3, 5, 7, 10, 31, -3])
  def big = pick(["2**63 - 1", "2**62", "4611686018427387904", "9223372036854775807", "-(2**63)", "3037000500", "2**64", "2**70 + 1"])
  def atom = @rng.rand(3).zero? ? small.to_s : var

  # 代入の形。前の3つは Spinel が Bignum の型にする形、ほかは変数しだい
  def step
    x = var
    case @rng.rand(12)
    when 0 then "#{x} *= #{atom}"
    when 1 then "#{x} = #{x} * #{atom}"
    when 2 then "#{x} = #{pick(["#{x} * 256 + #{atom}", "(#{x} << 8) | #{var}", "#{x} * 1024 + 7", "(#{x} << 9) + #{small.abs}"])}"
    when 3 then "t = #{var} + #{var}\n#{x} = #{var}\n#{var} = t"
    when 4 then "#{x}, #{pick(VARS - [x])} = #{var}, #{var} + #{var}"
    when 5 then "#{x} += #{atom}"
    when 6 then "#{x} = #{atom} * #{var}"
    when 7 then "#{x} = #{var} - #{atom}"
    when 8 then "#{x} = #{var} #{pick(%w[% / & | ^])} #{pick([7, 1000, 65_537])}"
    when 9 then "#{x} = #{var}"
    when 10 then "#{x} = #{var} #{pick(%w[+ * -])} #{var} if i.#{pick(%w[even? odd?])}"
    else "#{x} **= 2 if i < #{pick([2, 4])}"
    end
  end

  # 変数を使った後の計算
  def use
    v = var
    pick([v, "#{v} + 1", "#{v} * 3", "#{v} - #{var}", "-#{v}", "#{v} % 1000", "#{v}.to_s.size", "#{v}.bit_length", "#{v} << 3", "#{v} >> 5",
          "#{v} & 255", "#{v} == #{var}", "#{v} > #{var}", "[#{v}, #{var}].max", "#{v}.gcd(12)", "#{v}.abs", "#{v}.to_f", "#{v}.lcm(6)",
          "#{v}.digits.sum", "#{v}.divmod(97)", "\"\#{#{v}}\"", "#{v}.hash == #{v}.hash", "#{v}.class"])
  end

  def loop_program
    init = VARS.map { "#{_1} = #{pick([0, 1, 1, 2, 3, 9])}" }.join("\n")
    body = Array.new(1 + @rng.rand(3)) { step }.join("\n")
    body = "#{pick(%w[2 1])}.times do\n#{body}\nend" if @rng.rand(8).zero?
    n = pick([3, 10, 25, 70])
    head, tail = pick([["while i < #{n}", "end"], ["while i < #{n}", "end"], ["begin", "end while i < #{n}"], ["until i >= #{n}", "end"], ["begin", "end until i >= #{n}"]])
    code = "#{init}\ni = 0\n#{head}\n  i += 1\n#{body}\n#{tail}\n#{Array.new(3) { "p(#{use})" }.join("\n")}"
    @rng.rand(2).zero? ? guarded(code) : "def loop_it\n#{code}\nend\n#{guarded("loop_it")}"
  end

  def rat = "Rational(#{pick([big, small])}, #{pick([3, 7, 2, "2**62 + 1", "9223372036854775807", "2**65 + 1"])})"

  def rational_program
    ops = Array.new(3) do
      e = pick(["x + y", "x - y", "x * y", "x / y", "x ** 2", "x ** 3", "-x", "x.abs", "x <=> y", "x == y", "x.floor", "x.round", "x.to_f", "x + 1",
                "x * 2", "x.numerator", "x.truncate", "x.ceil", "[x, y].max", "x.round(2)", "x.zero?", "x.to_i"])
      "p(#{e})"
    end
    guarded("x = #{rat}\ny = #{rat}\n#{ops.join("\n")}")
  end

  def rescue_program
    v = pick(["9223372036854775807", "4611686018427387904", "-9223372036854775807"])
    calc = pick(["n + #{pick([1, 2])}", "n * #{pick([2, 3])}", "n - #{pick([1, 2])}", "n * n", "n ** 2", "n << 2", "-n", "n + 0"])
    pre = @rng.rand(2).zero? ? "p(2**64)\n" : ""
    tail = pick(["ensure\n  puts \"e\"\n", "ensure\n  n = 0\n  p n\n", ""])
    "#{pre}def calc(n)\n  puts \"s\"\n  r = #{calc}\n  p r\n  r\nrescue #{pick(%w[RangeError StandardError ZeroDivisionError ArgumentError])} => e\n  p e.class\n  0\n" \
      "#{tail}end\np calc(#{v})\np calc(3)\n"
  end

  def guarded(code)
    return "#{code}\n" if @rng.rand(3).positive?

    "begin\n#{code}\nrescue RangeError, ZeroDivisionError => e\n  p e.class\nend\n"
  end
end

dir = File.join(ROOT, "build", "int-growth-check")
FileUtils.mkdir_p(dir)
queue = Queue.new
count.times { |i| queue << i }
results = Queue.new
Array.new([Etc.nprocessors, 4].min) do
  Thread.new do
    until queue.empty?
      i = queue.pop(true) rescue break
      src = File.join(dir, "case#{i}.rb")
      File.write(src, Gen.new(Random.new(seed * 1_000_003 + i)).program)
      json = JSON.generate(SpinelAst.program(File.read(src), src))
      # 桁が倍々に増えて終わらないプログラムがある。意味論が時間切れで何も出さなかったものは比べられないので、CRuby と Spinel も動かさない
      { "cruby" => -> { run_cruby(src, timeout: 20) }, "spinel" => -> { run_spinel(src, dir, timeout: 20) } }.each do |mode, real|
        got = run_lean(json, mode, timeout: 3)
        next results << [mode, :cut, src] if got.exc == "Timeout" && got.stdout.empty?

        want = real.call
        kind =
          # 対象外で止まっても、止まる前の出力は合っていなければならない
          if %w[LeanOutOfModel Timeout].include?(got.exc) && (want.exc.to_s.start_with?("SpinelCompileError") || want.stdout.b.start_with?(got.stdout.b)) then :cut
          elsif want.exc.to_s.start_with?("SpinelCompileError") then :refused
          elsif [want.stdout, want.status, want.exc] == [got.stdout, got.status, got.exc] then :same
          else :bad
          end
        results << [mode, kind, "#{src} #{mode}\n  期待   #{want.show}\n  意味論 #{got.show}"]
      end
    end
  end
end.each(&:join)

all = Array.new(results.size) { results.pop }
tally = all.group_by(&:first).transform_values { |rs| rs.map { _1[1] }.tally }
bad = all.select { |r| r[1] == :bad }
bad.each { |r| puts "FAIL #{r[2]}" }
abort "int-growth-check: #{bad.size} 件が不一致（種 #{seed}。#{tally}）" unless bad.empty?
%w[cruby spinel].each do |mode|
  t = tally.fetch(mode)
  abort "int-growth-check: #{mode} モードで比べられたものが少なすぎる（#{t}）" if t.fetch(:same, 0) * 2 < count
end
puts "int-growth-check: #{count} 件で CRuby・Spinel・意味論が一致（種 #{seed}。一致・対象外・Spinel が断ったものの数は #{tally}）"
