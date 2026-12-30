# frozen_string_literal: true

# Enumerator::Chain・Enumerator::Product・`to_enum`・`Enumerator.new` の `y << v` の値と、ArithmeticSequence での添字・Hash のキーにした値の、
# ランダムな差分テスト（docs/decisions/2026-12-29-blockless-enumerable.md）。
#
#   $CRUBY harness/enum_maker_check.rb [--seed N] [--count N] [--jobs N]
#
# いくつかの作り方で Enumerator を作り、同じ使い方をして、CRuby と意味論の出力を比べる。半分は `next` の途中で値を書き換える形（ChangedNextCase）。

require_relative "semantics_compare"

class EnumMakerCase
  SOURCES = ["[1, 2, 3]", "[]", "[[1, 2], [3]]", "{ a: 1, b: 2 }", "(1..3)", "(\"a\"..\"c\")", "Walk.new([5, 6])", "Walk.new([])", "[4, 5].each", "[4, 5].each_with_index", "[7, 8].map",
             "Pair.new(1, 2)", "Pair.new(1, 2).each", "Pair.new(1, 2).each_pair", "Gen.new.items", "Gen.new.items(3)", "Gen.new.pairs", "loop.first(2)"].freeze
  NAMES = %w[each map each_with_index select flat_map each_entry reverse_each each_char times each_pair each_slice(2) each_cons(2) with_index sort_by].freeze
  YIELDS = ["y << 1", "y << 1 << [2, 3]", "y.yield(1, 2)", "y.yield", "y << nil", "p(y.yield(4))", "z = y << 5; z << 6", "[7, 8].each { |v| y << v }", "p (y << 9).class", "y.yield([1, 2])", "return_nil(y << 3)"].freeze
  BODIES = ["true", "nil", "x", "[x, 1]", "x.to_s", "(p x; x)", "(p x; nil)", "x == 1"].freeze

  def initialize(rng) = @rng = rng

  def source
    <<~RUBY
      class Walk
        include Enumerable
        def initialize(xs) = @xs = xs
        def each
          return to_enum(:each) unless block_given?
          @xs.each { |x| yield(x) }
          self
        end
        def inspect = "walk"
      end
      Pair = Struct.new(:a, :b)
      class Gen
        def items(n = 2)
          return to_enum(:items, n) unless block_given?
          n.times { |i| p [:got, yield(i)] }
          :items
        end
        def pairs
          return enum_for(:pairs) unless block_given?
          yield 1, 2
          yield 3, 4
          :pairs
        end
        def inspect = "gen"
      end
      def return_nil(x) = nil
      def try
        yield
      rescue StandardError => e
        puts "\#{e.class}: \#{e.message}"
      end
      #{Array.new(1 + @rng.rand(3)) { |i| "try do\n  e#{i} = #{maker}\n#{Array.new(1 + @rng.rand(3)) { "  #{use("e#{i}")}\n" }.join}end" }.join("\n")}
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def some(least = 0) = Array.new(least + @rng.rand(3)) { pick(SOURCES) }.join(", ")

  def maker
    case @rng.rand(9)
    when 0, 1 then "#{pick(SOURCES)}.chain(#{some})"
    when 2 then "Enumerator::Chain.new(#{some})"
    when 3 then "Enumerator.product(#{some})"
    when 4 then "Enumerator::Product.new(#{some})"
    when 5 then "#{pick(["[1, 2].each", "(1..3).each_slice(2)", "Gen.new.items", "[3].each"])} + #{pick(["[9]", "[8].each", "(1..2)", "5"])}"
    when 6 then "Enumerator.new { |y| #{Array.new(1 + @rng.rand(3)) { pick(YIELDS) }.join("; ")} }"
    when 7
      name, arg = pick(NAMES).delete(")").split("(")
      "[#{pick(SOURCES)}, 0][0].#{pick(%w[to_enum enum_for])}(:#{[name, *arg].join(", ")})"
    else pick(["1.step(10, 3)", "(1..9).step(2)", "(1..9) % 4", "10.step(1, -4)", "1.0.step(2.0, 0.5)", "(0..).step(3)"])
    end
  end

  def use(e)
    one = "{ |x| #{pick(BODIES)} }"
    two = pick(["{ |x, i| p [x, i] }", "{ |(x, y), i| p [x, y, i] }", "{ |x, i| i }"])
    pick([
           "p #{e}.first(5)", "p #{e}.first(7)", "p #{e}.first", "p #{e}", "p #{e}.size", "p #{e}.class", "p #{e}.each { |x| break x }", "p #{e}.first(3).size",
           "p #{e}.take(4)", "p #{e}.lazy.map #{one}.first(3)", "p #{e}.each_slice(2).first(2)", "p #{e}.each_with_index.first(3)", "p #{e}.with_index(1).first(3)",
           "#{e}.each { |*r| p r; break if r == [2] }", "#{e}.each { |a, b| p [a, b]; break if a == 3 }", "p #{e}.next", "p [#{e}.next, #{e}.next]", "p #{e}.peek", "p #{e}.rewind.class", "p #{e}.next\n  #{e}.rewind\n  p #{e}.next",
           "p #{e}.respond_to?(:next)", "p #{e}.respond_to?(:feed)", "p #{e}.is_a?(Enumerator)", "p #{e}.is_a?(Enumerator::Chain)", "p #{e} == #{e}", "p #{e}.eql?(#{e})", "p #{e}.equal?(#{e}.each)",
           "p (#{e} + [1]).first(5)", "p #{e}.chain([1]).size", "p [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10][#{e}]", "p [0, 1, 2].slice(#{e})", "h = { #{e} => 1 }\n  p h[#{e}], h.size", "p [#{e}, #{e}].uniq.size",
           *(["p #{e}.map #{one}", "p #{e}.select #{one}", "p #{e}.to_a", "p #{e}.each #{one}.class", "p #{e}.with_index #{two}", "p #{e}.each_with_index #{two}", "p #{e}.count", "p #{e}.with_object([]) { |x, m| m << x }",
              "p #{e}.each_with_object([]) { |x, m| m << x }", "p #{e}.inject { |a, b| [a, b] }", "p #{e}.map(&:to_s)", "p #{e}.map(&:class)", "p #{e}.each_entry.to_a", "p #{e}.zip([1, 2])", "p #{e}.reverse_each.to_a"] * 2)
         ])
  end
end

# `next` で受け取った値や受け手を途中で変えてから、続きの `next` と `StopIteration#result` を見る。`each` が渡した値を持ち続ける形も入れる
class ChangedNextCase
  # 受け手の式と、途中で変える文
  RECEIVERS = {
    "[1, 2, 3]" => ["a[0] = 9", "a << 7", "a.pop", "a.clear"], "[[1], [2], [3]]" => ["a[0] = 9", "a[0] << 7"], "{ 1 => 2, 3 => 4 }" => ["a[1] = 9"], "(1..3)" => [],
    "Walk.new([1, 2, 3])" => ["a.xs[0] = 9"], "Keep.new" => [], "Keep.new.each_entry + [[1], 2]" => [], "Pair.new([1], 2)" => ["a.size << 4"],
    "Enumerator.new { |y| b = [0]; y << b; y << b.size; y.yield(b, 1); b << 3; y << [4]; b }" => []
  }.freeze
  STEPS = ["map", "flat_map", "collect_concat", "select", "reject", "filter_map", "each_with_index", "each_entry", "sort_by", "group_by", "partition", "min_by", "max_by", "minmax_by", "take_while",
           "drop_while", "find_index", "reverse_each", "each_slice(1)", "each_slice(2)", "each_cons(2)", "each_with_object([])", "with_index", "with_index(0)", "to_enum(:with_index, 0)", "each_entry"].freeze

  def initialize(rng) = @rng = rng

  def source
    a = pick(RECEIVERS.keys)
    e = ["a", *Array.new(1 + @rng.rand(2)) { pick(STEPS) }].join(".").sub(/\Aa\.(?=with_index|to_enum)/, "a.each_entry.")
    change = pick(["nil", "x << 5 if x.is_a?(Array)", "x[0] << 5 if x.is_a?(Array) && x[0].is_a?(Array)", *RECEIVERS[a]])
    <<~RUBY
      class Walk
        include Enumerable
        attr_reader :xs
        def initialize(xs) = @xs = xs
        def each
          @xs.each { |x| yield x }
          self
        end
        def inspect = "walk"
      end
      class Keep
        include Enumerable
        def each
          a = [0]
          yield a
          yield a.size
          #{pick(["yield a", "yield [a]", "a << 1", "yield 3"])}
          #{pick(["yield [4]", "yield [4]", "begin; yield a; ensure; #{pick(["a << 6", "raise \"left\"", "yield 7", "puts 5; yield 7", "puts 5", "a.size"])}; end"])}
          #{pick(%w[a nil self])}
        end
        def inspect = "keep"
      end
      Pair = Struct.new(:size, :b)
      a = #{a}
      e = #{e}
      begin
        p e, e.size
        x = e.next
        #{"p x\n  x = e.next" if @rng.rand(3).zero?}
        p x
        #{change}
        #{"Enumerator::#{pick(%w[Product Chain])}.new(e, [1]).rewind" if @rng.rand(6).zero?}
        y = e.next
        p x, y, x.equal?(y)
        6.times { p e.next }
      rescue StopIteration => z
        p z.result, x
      rescue StandardError => z
        p z.class
      end
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 200)
  SemanticsCompare.run("enum-maker-check", opts) { |rng| (rng.rand(2).zero? ? EnumMakerCase : ChangedNextCase).new(rng).source }
end
