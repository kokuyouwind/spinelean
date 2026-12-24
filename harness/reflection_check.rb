# frozen_string_literal: true

# 名前を実行時に決める書き方（`const_get`・`instance_variable_get` など・`respond_to?(m, all)`・`inject(op)`）、既定値のブロックを持つ Hash の
# 読み書き、`Set.new(xs) { … }` の書き換え（harness/source_rewrite_reflection.rb・source_rewrite_dispatch.rb）のランダムな差分テスト
# （docs/decisions/2026-12-24-array-pack.md）。CRuby の出力と意味論の出力を比べる。
#
#   $CRUBY harness/reflection_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class ReflectionProgram
  HEAD = <<~'RUBY'
    LIMIT = 7
    NAMES = [:a, :b]
    module Shapes
      SIDES = 4
      WORDS = %w[x y]
      def self.pick(k) = const_get(k)
    end
    class Point
      attr_accessor :x
      def initialize(x, y)
        @x = x
        @y = y
      end
      def swap(name, value) = instance_variable_set(name, value)
      def has(name) = instance_variable_defined?(name)
      def total = [@x, @y, @z]
    end
    class Deep < Point
      def initialize(x) = super(x, nil)
    end
    class Bag
      include Enumerable
      def each
        yield 4
        yield 5
      end
    end
    def helper(v) = v
    def note(v) = (puts "note #{v.inspect}"; v)
    pt = Point.new(1, 2)
    deep = Deep.new(3)
    xs = [3, 1, 2]
    h = { a: 1 }
    d = Hash.new { |t, k| t[k] = [k] }
    e = Hash.new { |_, k| note(k) }
    ops = [:+, :*, "-", :<<, :/, :%, 5, nil, :**, :-]
  RUBY
  CONSTANTS = ["LIMIT", "NAMES", "Point", "Deep", "SIDES", "Missing", "lower", "Integer", "Text"].freeze
  IVARS = ["@x", "@y", "@z", "@w", "x"].freeze
  KEYS = [":a", ":b", "\"s\"", "3", "nil", "note(:k)", "xs.size"].freeze
  METHODS = %w[x x= total puts nope initialize raise y zip2].freeze
  ERRORS = "NameError, ArgumentError, TypeError, ZeroDivisionError, IndexError, FrozenError"

  def initialize(rng) = @rng = rng

  def source = "#{HEAD}#{Array.new(4 + @rng.rand(3)) { "begin; #{call}; rescue #{ERRORS} => err; puts err.class, err.message; end" }.join("\n")}\np pt.total, deep.total, d, e, h\n"

  private

  def pick(list) = list[@rng.rand(list.size)]

  # 名前を、Symbol・文字列のリテラルか、実行時に決まる式で書く
  def name(list)
    n = pick(list)
    pick([":\"#{n}\"", "\"#{n}\"", "[\"#{n}\", 1][0]", "note(\"#{n}\").to_sym"])
  end

  def call
    hash = pick(%w[d e h])
    case @rng.rand(12)
    when 0 then "p Object.const_get(#{name(CONSTANTS - ["Point", "Deep"])})"
    when 1 then "p #{pick(["Shapes.const_get", "Shapes.pick"])}(#{name(%w[SIDES WORDS LIMIT Missing])})"
    when 2 then "p Object.const_get(#{name(%w[Point Deep])}).new(#{pick(["5", "5, 6"])}).total"
    when 3 then "p #{pick(%w[pt deep])}.instance_variable_get(#{name(IVARS)})"
    when 4 then "p #{pick(%w[pt deep note(pt).itself])}.#{pick(%w[swap instance_variable_set])}(#{name(IVARS)}, #{pick(%w[nil 9 xs note(8)])})"
    when 5 then "p #{pick(%w[pt deep])}.#{pick(%w[has instance_variable_defined?])}(#{name(IVARS)})"
    when 6 then "p #{pick(%w[pt deep xs h 5 "s" nil])}.respond_to?(#{name(METHODS)}, #{pick(["true", "false", "nil", "xs.empty?", "note(true)"])})"
    when 7 then "p #{pick(["xs", "[]", "Bag.new", "(1..4)", "[[1], [2]]", "[1.5, 2]", "h", "xs.each_with_index", "note(xs)"])}.#{pick(%w[inject reduce])}(#{pick(["", "", "2, ", "[], ", "note(1), "])}#{pick([":+", ":*", "ops[#{@rng.rand(10)}]", "note(:-)"])})"
    when 8 then "p #{hash}.#{pick(["default", "default(#{pick(KEYS)})", "default_proc.nil?", "default_proc&.lambda?"])}"
    when 9 then "p(#{hash}.#{pick(["default = #{pick(KEYS)}", "default_proc = nil", "default_proc = proc { |t, k| [k, t.size] }", "default_proc = ->(t, k) { k }"])}); p #{hash}[#{pick(KEYS)}]"
    when 10 then "p #{pick(["#{hash}.values_at(#{Array.new(@rng.rand(4)) { pick(KEYS) }.join(", ")})", "xs.values_at(0, #{pick(["1..2", "-1", "9"])})", "#{hash}.dig(#{pick(KEYS)}#{pick(["", ", 0", ", 0, 1"])})", "[#{hash}].dig(0, #{pick(KEYS)})", "\"kaab\".#{pick(%w[gsub sub])}(/[ab]/, #{hash})", "\"kab\".gsub(\"a\", #{hash})"])}"
    else "p Set.new(#{pick(["xs", "h", "(1..3)", "nil", "Bag.new", "[]"])}) { |v| #{pick(["note(v)", "v.to_s", "1", "next 2 if v == 1; v"])} }"
    end
  end
end

SemanticsCompare.run("reflection-check", SemanticsCompare.options(ARGV, seed: 29, count: 200)) { |rng| ReflectionProgram.new(rng).source }
