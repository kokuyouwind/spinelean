# 組み込みのクラスに prepend したモジュールと、include のフックで変える組み込みのクラス
# docs/decisions/2026-12-28-core-reopen-rest.md
module Loud
  def upcase = super + "!"

  def size = super * 2
end

String.prepend(Loud)

module Doubled
  def first(*args)
    [:first, super]
  end
end

class Array
  prepend Doubled
end

p "ab".upcase, "ab".size, "ab".length
p [3, 4].first, [3, 4].first(1), [].first

module Tagged
  def self.included(base)
    base.class_eval do
      def one = [1, self]
    end
  end
end

Integer.include(Tagged)
p 3.one, 4.one
