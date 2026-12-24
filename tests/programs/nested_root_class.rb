# モジュールの中の `class ::Integer`・`class ::Counter` は、トップレベルのクラスを開く
# （harness/source_rewrite_namespaces.rb、docs/decisions/2026-12-24-nested-root-class.md）

module Units
  SCALE = 10

  class ::Integer
    def tenfold = self * SCALE
  end

  # `::` のない Integer は、Units の中の別のクラス
  class Integer
    def tenfold = :own
  end

  class ::Counter
    def initialize = @n = 0

    def add(k)
      @n += k * SCALE
      self
    end

    def total = @n
  end

  LIMIT = 3
end

p 4.tenfold
p Units::Integer.new.tenfold
p Counter.new.add(2).add(5).total
p Units::LIMIT

module Outer
  class Inner
    module ::Greeting
      def greet = "hello from #{label}"
    end

    def label = "inner"
  end

  class ::Person
    include Greeting
    def label = "person"
  end
end

puts Person.new.greet
p Counter.new.is_a?(Counter)
