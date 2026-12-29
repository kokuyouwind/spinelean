# オブジェクトに混ぜるモジュールと、定数だけのモジュールの include（docs/decisions/2026-12-29-short-forms.md）
module Loud
  def speak = "#{word.upcase}!"
  def count = (@count = (@count || 0) + 1)
end

module Units
  module Metric
    SCALE = 1000
    NAMES = %w[g kg].freeze
  end
end
include Units::Metric

module Unused
  def speak = [super]
end

class Dog
  def word = "woof"
  def speak = word
  def loud? = is_a?(Loud)
end

a = Dog.new
b = Dog.new
p a.speak, a.loud?
a.extend(Loud)
p a.speak, a.count, a.count, a.loud?, a.is_a?(Loud), b.is_a?(Loud), b.speak
p SCALE, NAMES, Units::Metric::SCALE
