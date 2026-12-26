# frozen_string_literal: true

# 数や nil・true・false に、数でない値や Rational・Complex を渡す形のランダムな差分テスト
# （docs/decisions/2026-12-25-numeric-edges.md）。`<=>`・`floor`・`ceildiv`・`step`・`nil?`・`dup` など。
#
#   harness/numeric_edge_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 100
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/numeric_edge_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

NUMS = ["0", "1", "-3", "7", "2.5", "-0.0", "0.0", "1.0e20", "Float::INFINITY", "-Float::INFINITY", "Float::NAN"].freeze
RATS = ["Rational(1, 3)", "Rational(-7, 2)", "Rational(5, 1)"].freeze
CPXS = ["Complex(1, 2)", "Complex(3, 0)"].freeze
OTHERS = ["nil", "true", "false", ":a", "\"ab\"", "[1]", "{ a: 1 }", "(1..2)", "\"3\""].freeze
DIGITS = %w[round floor ceil truncate].freeze

shape = lambda do
  any = pick.([NUMS, RATS, CPXS, OTHERS, OTHERS].sample(random: rng))
  case rng.rand(9)
  when 0, 1 then "#{(left = pick.(NUMS)).match?(/[.F]/) && CPXS.include?(any) ? 4 : left} <=> #{any}"
  when 2 then "#{pick.(NUMS + RATS)}.#{pick.(DIGITS)}(#{pick.(OTHERS + ["2", "-1", "0"])})"
  when 3 then "#{pick.(%w[7 -7 0 1])}.ceildiv(#{pick.(%w[2 -3 0] + RATS)})"
  when 4 then "#{pick.(%w[1 1.0 5 2.5])}.step(#{pick.(NUMS + OTHERS)}, #{pick.(NUMS.first(5) + OTHERS)}) { |x| break x }"
  when 5 then "#{pick.(%w[1 1.0])}.step(#{pick.(NUMS + OTHERS)}) { |x| break x }"
  when 6 then "#{pick.(OTHERS.first(3))}.#{pick.(%w[to_s inspect])}#{pick.(["", "(1)", "(nil, 2)"])}"
  when 7 then "#{pick.(OTHERS.first(3))}.#{pick.(["dup", "clone", "nil?", "upcase", "each { |x| x }", "each_slice(2) { |x| x }", "sum { |x| x }"])}"
  else "(#{pick.(OTHERS + NUMS)}).nil?"
  end
end

sources = Array.new(count) do
  lines = Array.new(12) do
    c = shape.call
    # 半分は、配列から取り出した値にする
    c = c.sub(/\A(-?[\w:]+(?:\.\d[\de.]*)?)(?=\.[a-z]| <=>)/) { "[#{$1}, 0][0]" } if rng.rand(2).zero?
    "tried { #{c} }"
  end
  <<~RUBY + lines.join("\n") + "\n"
    #{"class Blank\n  def nil? = true\nend\np Blank.new.nil?" if rng.rand(3).zero?}
    def tried
      p yield
    rescue ArgumentError, TypeError, NoMethodError, ZeroDivisionError, FloatDomainError, RangeError => e
      puts e.class, e.message
    end
  RUBY
end
RandomCompare.compare("numeric-edge-check", seed, sources)
