# frozen_string_literal: true

# 乱数の値を外から渡す読み方（docs/decisions/2026-12-25-random-input.md）のランダムな差分テスト。
#
#   $CRUBY harness/random_value_check.rb [--seed N] [--count N]
#
# 乱数の値をそのまま出力するプログラムを作り、CRuby で本物の乱数を使って動かす。そのとき取り出された値を整数の列に直して
# （harness/random_record.rb）意味論に渡し、同じ出力になるかを見る。列の長さも、ちょうど使い切る長さでなければならない。

require_relative "runners"
Encoding.default_external = Encoding::UTF_8

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/random_value_check.rb [--seed N] [--count N]"
  end
end

class RandomValueProgram
  NUMBERS = ["1", "2", "6", "100", "2**62", "2**64 + 3", "0", "-7", "3.9", "0.5", "1..6", "-3...3", "5..5", "5...5", "7..2", "1.5..4.25", "0.0...10.0", "2..3.5", "1.0..1.0", "2.5..1.0"].freeze
  ARRAYS = ["[]", "[7]", "[1, 2]", "[3, 1, 2, 5, 4]", '["a", "b", "c"]', "[nil, 1, 2.5, :x]", "[1, 1, 2]", "(1..12).to_a", "[1, 2, 3].freeze"].freeze
  SEEDS = [0, 1, 2, 42].freeze

  def initialize(rng) = @rng = rng

  def source
    "def show\n  p yield\nrescue ArgumentError, FrozenError, FloatDomainError => e\n  p e.message\nend\n" \
      "class Dice\n  def initialize(n) = @r = Random.new(n)\n  def roll(n) = @r.rand(n)\n  def mix(xs) = xs.shuffle(random: @r)\nend\n" \
      "g = Random.new(#{pick(SEEDS)})\nh = Random.new(#{pick(SEEDS)})\nd = Dice.new(#{pick(SEEDS)})\n#{"srand(#{pick(SEEDS)})\n" if @rng.rand(3) > 0}" +
      Array.new(14) { "#{statement}\n" }.join
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def statement
    x = pick(NUMBERS)
    xs = pick(ARRAYS)
    from = pick(["", "", "(random: g)", "(random: h)", "(random: Random.new(#{pick(SEEDS)}))"])
    case @rng.rand(15)
    when 0 then "srand(#{pick(SEEDS)})"
    when 1 then pick(["g", "h"]) + " = Random.new(#{pick([*SEEDS, "", "2.5"])})"
    when 2, 3 then "show { rand(#{x}) }"
    when 4 then "show { Random.rand(#{x}) }"
    when 5, 6 then "show { #{pick(%w[g h])}.rand(#{x}) }"
    when 7 then "show { #{pick(["rand", "g.rand", "Random.rand", "Kernel.rand", "Kernel.rand(9)"])} }"
    when 8, 9 then "show { #{xs}.shuffle#{from} }"
    when 10 then "show { #{xs}.sample#{from} }"
    when 11 then "show { #{xs}.sample(#{pick([0, 1, 2, 3, 4, 20])}#{from.sub("(", ", ").delete_suffix(")")}#{")" if from.count("(") > 1}#{")" if from.count("(") != 2}"
        .then { |s| "#{s.sub(/\)+\z/, "")}#{")" * (from.count("(") > 1 ? 2 : 1)} }" }
    when 12 then "show { xs = #{xs}; xs.shuffle!#{from}; xs }"
    when 13 then "show { d.#{pick(["roll(6)", "roll(1..3)", "mix([1, 2, 3])", "roll(2.5)"])} }"
    else pick(["show { g.bytes(#{pick([0, 1, 5])}).bytes }", "show { g.seed }", "show { [g.rand(9), rand(9), h.rand(9)] }", "3.times { |i| show { i + rand(10) } }"])
    end
  end
end

build = File.join(ROOT, "build", "random-value-check")
FileUtils.mkdir_p(build)
results = Array.new(count)
queue = Queue.new
count.times { queue << _1 }
Array.new([Integer(ENV.fetch("JOBS", "2")), 1].max) do
  Thread.new do
    while (i = (queue.pop(true) rescue nil))
      path = File.join(build, "#{seed}_#{i}.rb")
      text = RandomValueProgram.new(Random.new(seed * 100_000 + i)).source
      File.write(path, text)
      want, input = run_cruby_recorded(path, timeout: 30)
      draws = input.random
      begin
        prog = SpinelAst.program(text, path)
      rescue SpinelAst::Unsupported => e
        next results[i] = [:unread, e.message]
      end
      got = run_lean_input(prog, input, "cruby", timeout: 60)
      short = run_lean_input(prog, ProgramInput.new(random: draws[..-2]), "cruby", timeout: 60) if draws.any?
      results[i] = if got.exc == "LeanOutOfModel" && want.stdout.start_with?(got.stdout) then [:cut, got.show]
                   elsif got.to_h != want.to_h then [:bad, "CRuby: #{want.show}\n意味論: #{got.show}"]
                   elsif short && short.exc != "LeanOutOfModel" then [:bad, "列が余っています（#{draws.size} 個）"]
                   else [:same, nil]
                   end
    end
  end
end.each(&:join)

results.each_with_index { |(kind, note), i| puts "#{kind} #{File.join(build, "#{seed}_#{i}.rb")}\n#{note}" if kind == :bad || (ENV["SHOW"] == kind.to_s) }
tally = results.map(&:first).tally
puts "random-value-check: #{count} 本（種 #{seed}）: 同じ #{tally[:same].to_i}、対象外で止まる #{tally[:cut].to_i}、読めない #{tally[:unread].to_i}、違う #{tally[:bad].to_i}"
exit(tally[:bad] || tally[:unread] || tally[:same].to_i < count / 2 ? 1 : 0)
