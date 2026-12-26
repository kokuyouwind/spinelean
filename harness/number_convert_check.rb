# frozen_string_literal: true

# `Rational(x)`・`Complex(x)` の書き換えが置く定義（source_rewrite_number_convert.rb）を CRuby で動かし、CRuby の `Kernel#Rational`・
# `Kernel#Complex` と、値・例外・評価の結果が同じかを、乱数の文字列といろいろな値の組で比べる
# （docs/decisions/2026-12-25-numeric-conversions.md）。
#
#   harness/number_convert_check.rb [--seed N] [--count N]

require_relative "source_rewrite"

seed = 1
count = 60_000
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/number_convert_check.rb [--seed N] [--count N]"
  end
end

Undecided = Class.new(StandardError)
def __sr_out_of_model(what) = raise(Undecided, what)
eval(SourceRewrite::NumberConvert::DEFS.values.join("\n"), TOPLEVEL_BINDING, "number_convert") # rubocop:disable Security/Eval

class Plain; end
class IntLike; def to_int = 7; end
class RationalLike; def to_r = Rational(7, 2); end

def shown
  yield.inspect
rescue Undecided
  :undecided
rescue StandardError => e
  "#{e.class}: #{e.message}"
end

VALUES = [nil, true, false, :a, [], [1], {}, { a: 1 }, 1..2, Plain.new, IntLike.new, RationalLike.new, Integer, proc {}, /a/, Time.at(3.5),
          0, 1, -2, 2**70, 2.5, -0.0, Float::INFINITY, Float::NAN, Rational(1, 3), Complex(1, 2), Complex(3, 0), Complex(3, 0.0),
          "3/4", "x", "0", "", " 1.5 ", "2i", "1+2i", StandardError.new("a"), [1].each, "1/0"].freeze
rng = Random.new(seed)
letters = %w[0 1 2 0 5 . / + - e E _ i j x @] + [" "]
texts = Array.new(count) { Array.new(rng.rand(1..7)) { letters.sample(random: rng) }.join }

bad = []
decided = undecided = 0
judge = lambda do |label, want, got|
  if got == :undecided then undecided += 1
  else
    decided += 1
    bad << "#{label}: CRuby #{want} / 書き換え #{got}" if want != got
  end
end
[true, false].each do |must|
  (VALUES + texts).each do |x|
    judge.("Rational(#{x.inspect}, exception: #{must})", shown { Rational(x, exception: must) }, shown { __sr_rational(x, must) })
    judge.("Complex(#{x.inspect}, exception: #{must})", shown { Complex(x, exception: must) }, shown { __sr_complex(x, must) })
  end
  VALUES.product(VALUES) do |a, b|
    judge.("Rational(#{a.inspect}, #{b.inspect}, exception: #{must})", shown { Rational(a, b, exception: must) }, shown { __sr_rational2(a, b, must) })
    judge.("Complex(#{a.inspect}, #{b.inspect}, exception: #{must})", shown { Complex(a, b, exception: must) }, shown { __sr_complex2(a, b, must) })
  end
end
puts bad.first(20)
abort "number-convert-check: 違うものが #{bad.size} 件（seed #{seed}）" unless bad.empty?
puts "number-convert-check: ok（決めたもの #{decided} 件が CRuby と同じ、決めないもの #{undecided} 件）"
