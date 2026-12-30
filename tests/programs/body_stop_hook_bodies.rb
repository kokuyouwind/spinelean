# `included` の中の `class_eval` に、return や yield のある def を書く（docs/decisions/2026-12-30-class-body-stops.md）

module Mix
  def self.included(base)
    twice = ->(x) { return x * 2 }
    puts "#{base.name} #{twice.call(4)}"
    base.class_eval do
      def each
        yield 3
        yield 1
      end

      def size_of(x)
        return :big if x > 2

        :small
      end
    end
  end
end

class A
  include Mix
end

A.new.each { |x| p x }
p A.new.size_of(3), A.new.size_of(1)
