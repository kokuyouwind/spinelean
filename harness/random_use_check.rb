# frozen_string_literal: true

# どの値が出ても同じ結果になる乱数の使い方（`rand(2) > 5`・`xs.shuffle.sort`・`[x].sample` など）の読み方のランダムな差分テスト
# （docs/decisions/2026-12-25-random-uses.md）。
#
#   $CRUBY harness/random_use_check.rb [--seed N] [--count N]
#
# 比べる数・範囲・配列の大きさは、結果が決まるところと決まらないところの境目を選ぶ。決まらないものは、読めないか対象外で止まるはず
# （CRuby は毎回ちがう種で動くので、誤って決まった値にしていれば、いずれ食い違う）。

require_relative "random_compare"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/random_use_check.rb [--seed N] [--count N]"
  end
end

class RandomUseProgram
  DRAWS = ["rand", "rand(1)", "rand(2)", "rand(-3)", "rand(0)", "rand(0.5)", "rand(3.5)", "rand(4..4)", "rand(2...5)", "Random.rand", "Random.rand(3)", "Random.rand(1.5)",
           "Kernel.rand(2)", "Random.new(7).rand(3)", "Random.random_number(2)", "rand(2**70)"].freeze
  ARRAYS = ["[]", "[7]", "[3, 1, 2]", "[2, 1, 2]", '["b", "a"]', '["a", "a"]', "[1, 2.0]", "[nil]", "[nil, 1]", "[:a, :b]", "[[1], [2]]", "[1, 2].freeze", "[].freeze"].freeze

  def initialize(rng, loose)
    @rng = rng
    @loose = loose
  end

  def source
    "def show\n  puts yield.inspect\nrescue ArgumentError, FrozenError, NoMethodError => e\n  puts e.class, e.message\nend\n" \
      "class Bag\n  def initialize(xs) = @xs = xs\n  def sorted = @xs.shuffle.sort\n  def one = @xs.sample\n  def size(n) = @xs.sample(n).size\nend\n" \
      "g = Random.new(3)\nshow { g.rand(3) >= 0 }\nv = rand(6)\nshow { v < 6 && v >= 0 }\n" +
      Array.new(10) { "show { #{statement} }\n" }.join
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  # 結果が決まるものだけを選ぶ。@loose なら、決まらないかもしれないものも混ぜる
  def statement
    @rng.rand(2).zero? ? drawn : picked
  end

  def drawn
    d = pick(DRAWS)
    big = d.include?("**") ? "2**70" : "5"
    loose = [0, 1, 2, 0.5, 1.0, 3].sample(random: @rng)
    case @rng.rand(@loose ? 9 : 7)
    when 0 then "#{d} < #{big}"
    when 1 then "-1 >= #{d}"
    when 2 then "#{d}.class"
    when 3 then "#{d}.is_a?(#{pick(%w[Integer Float String])})"
    when 4 then "#{d} >= 0 ? [1] : {}"
    when 5 then "(0..#{big}).include?(#{d})"
    when 6 then "#{d}.nil? || #{d} != -1"
    when 7 then "#{d} #{pick(%w[< <= > >= == !=])} #{loose}"
    else "(#{loose}...4) === #{d}"
    end
  end

  def picked
    xs = pick(ARRAYS)
    ints = pick(["[]", "[7]", "[3, 1, 2]", "[2, 1, 2]", '["b", "a"]', "[1, 2].freeze"])
    n = pick([0, 1, 2, 5, -1])
    case @rng.rand(@loose ? 13 : 9)
    when 0 then "#{ints}.shuffle.sort"
    when 1 then "#{xs}.shuffle(random: Random.new(#{n.abs})).size"
    when 2 then "#{xs}.sample(#{n}).size"
    when 3 then "#{ints}.sample(#{pick([0, 3, 5])}).sort"
    when 4 then "#{pick(["[]", "[7]", "[nil]", "[[1]]"])}.#{pick(["sample", "shuffle", "shuffle!", "sample(2)", "sample(random: Random.new(1))"])}"
    when 5 then "Bag.new(#{ints}).#{pick(["sorted", "size(2)"])}"
    when 6 then "#{ints}.sample.class"
    when 7 then "Bag.new(#{pick(["[]", "[8]"])}).one"
    when 8 then "xs = #{xs}; xs.include?(xs.sample) == !xs.empty?"
    when 9 then "#{xs}.shuffle"
    when 10 then "#{xs}.sample"
    when 11 then "#{xs}.shuffle!"
    else "#{xs}.sample.nil?"
    end
  end
end

RandomCompare.compare("random-use-check", seed, Array.new(count) { |i| RandomUseProgram.new(Random.new(seed * 100_000 + i), i % 3 == 0).source })
