# frozen_string_literal: true

# 組み込みと同じ名前（p・puts・raise・send・new・class など）のメソッドを定義したクラスと、組み込みが中で呼ぶ to_s・to_str・to_ary・coerce の
# 読み替え（docs/decisions/2026-12-25-own-names.md）の、CRuby と意味論のランダムな差分テスト。
#
#   ruby harness/own_name_check.rb [--seed N] [--count N] [--jobs N]
require_relative "semantics_compare"

class OwnNameCase
  NAMES = %w[p puts print raise new class send __send__ public_send instance_variable_get object_id equal? to_sym].freeze
  PLAIN = ["1", "nil", "\"s\"", ":y", "[1, 2]", "2.5"].freeze

  def initialize(rng) = @rng = rng

  def source
    kind = pick(%i[names names coerce spread text])
    "def t = (yield rescue [$!.class, $!.message])\n#{send(kind)}"
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def lines(n) = Array.new(n) { yield }.join("\n")

  # 1〜3個の名前を、クラス A・A の子 B・関係のないクラス D・モジュール M のどれかで定義する
  def names
    @names = Array.new(1 + @rng.rand(3)) { pick(NAMES) }.uniq
    @mixin = chance(0.4)
    @block = chance(0.3)
    <<~RUBY
      module M
        #{maybe_defs(0.3, "M")}
        def from_m(x) = #{own_call("x")}
      end
      class A
        #{"include M" if @mixin}
        #{maybe_defs(1, "A")}
        def initialize(v = 0) = @v = v
        attr_accessor :v
        def inspect = "A"
        def go(x) = #{own_call("x")}
        def each_go(xs) = xs.map { |x| #{own_call("x")} }
        def self.make = #{pick(["new", "new(3)", "self.new(4)"])}
      end
      class B < A
        #{maybe_defs(0.4, "B", sup: true)}
        def down(x) = #{own_call("x")}
      end
      class D
        def initialize(v = 0) = @v = v
        attr_accessor :v
        def inspect = "D"
        #{maybe_defs(0.2, "D")}
      end
      xs = [A.new, B.new(1), D.new, #{pick(PLAIN)}, #{pick(PLAIN)}]
      #{lines(5) { name_use }}
    RUBY
  end

  def maybe_defs(rate, where, sup: false)
    @names.filter_map { |m|
      next unless chance(rate)

      body = "[:#{where}, #{m.inspect}, a]"
      next "def #{m}(a = 0, *) = [:sup, super(a)]" if sup && chance(0.2) && @names.size == 1 && m != "new"

      next "def #{m}(a = 0, *r, &b) = #{body} + r + [b ? b.call(5) : nil]" if @block

      pick(["def #{m}(a = 0) = #{body}", "def own_#{where.downcase}(a = 0) = #{body}\n  alias #{m} own_#{where.downcase}"])
    }.uniq { _1[/own_\w/] || _1 }.join("\n  ")
  end

  # 自分のメソッドの中からの、受け手のない呼び出し
  def own_call(x)
    m = pick(@names)
    return "[self.class.to_s, #{x}]" if m == "class"
    return "self.#{m}(#{x})" if m == "new" || chance(0.3)

    case m
    when "send", "__send__", "public_send" then "self.#{m}(:v)"
    when "instance_variable_get" then "#{m}(:@v)"
    when "object_id" then "self.#{m}.class.to_s"
    when "equal?" then "self.#{m}(#{x})"
    when "to_sym" then "[#{x}]"
    when "raise" then "#{m}(\"r\#{#{x}}\")"
    else "#{m}(#{x})"
    end
  end

  def name_use
    m = pick(@names)
    arg = { "send" => ":v", "__send__" => ":v", "public_send" => ":v", "instance_variable_get" => ":@v", "raise" => "\"r\"", "equal?" => pick(["xs[0]", "2"]) }[m]
    args = %w[class object_id to_sym].include?(m) ? "" : "(#{arg || pick(%w[1 2 :k])})"
    recv = pick(["xs[#{@rng.rand(5)}]", "xs[0]", "A.new(7)", "B.new", "D.new"])
    value = m == "object_id" ? "(o.#{m} == o.#{m})" : "o.#{m}#{args}"
    pick([
           "p t { #{pick(["A.new(7).go", "xs[0].go", "xs[1].go", "xs[1].down", *(["xs[0].from_m", "B.new.from_m"] if @mixin)])}(#{pick(PLAIN)}) }",
           "p t { #{pick(%w[A B])}.new.each_go([1, 2]) }",
           "o = #{recv}\nx = t { #{value} }\np x unless x.is_a?(A) || x.is_a?(D)",
           "xs.each { |o| x = t { #{value} }; p x unless x.is_a?(A) || x.is_a?(D) }",
           "p A.make.v, B.make.v",
           *(["p t { [A.new, B.new].map(&:#{m}) }"] if @names.size == 1 && args.empty? && m != "object_id"),
           *(["p t { #{recv}.send(:#{m}#{", #{arg || 3}" unless args.empty?}) }"] unless %w[send object_id new].include?(m) || @names.include?("send"))
         ])
  end

  NUMS = ["7", "-7", "2**70", "7.5", "0", "3r", "-0.5"].freeze
  CALLS = %w[fdiv div divmod modulo remainder quo pow].freeze

  def coerce
    ret = pick(["[o, @v]", "[@v, o]", "[o.to_f, @v]", "[o, @v]", "nil", "[o]", "(raise \"no\")", "[K.new(o), @v]"])
    <<~RUBY
      class K
        def initialize(o) = @o = o
        #{%w[+ - / % ** divmod fdiv].select { chance(0.7) }.map { |m| "def #{m}(x) = \"K#{m} \#{@o} \#{x}\"" }.join("\n  ")}
      end
      class N
        def initialize(v) = @v = v
        def coerce(o)
          puts "coerce \#{o}"
          #{ret}
        end
      end
      xs = [N.new(2), N.new(#{pick(["0", "2.5", "-3", "nil"])}), #{pick(["4", "0", "1.5", "nil", "\"s\""])}]
      #{lines(4) { coerce_use }}
    RUBY
  end

  def coerce_use
    pick([
           "xs.each { |a| p t { #{number}.#{pick(CALLS)}(a) } }",
           "xs.each { |a| p t { #{number} #{pick(%w[+ - * / % **])} a } }",
           "p t { [#{pick(NUMS)}, xs[#{@rng.rand(3)}], 3].sum }",
           "p t { [1, 2].sum(xs[#{@rng.rand(3)}]) }",
           "p t { [1, 2.5].sum { |x| x == 1 ? xs[#{@rng.rand(3)}] : x } }"
         ])
  end

  def number = "(#{pick(NUMS)})"

  def spread
    <<~RUBY
      class P
        def initialize(a) = @a = a
        def to_ary
          puts "ary"
          @a
        end
        def inspect = "P"
      end
      class Q; def inspect = "Q"; end
      o = P.new(#{pick(["[1, 2]", "[1]", "[]", "nil", "[1, [2, 3], 4]", "3"])})
      xs = [o, #{pick(["[8, 9]", "P.new([7])", "4", "Q.new", "nil"])}, #{pick(["[P.new([5, 6]), 1]", "P.new([[1, 2], 3])", "Q.new"])}]
      h = { k: o, j: #{pick(PLAIN)} }
      #{lines(4) { spread_use }}
    RUBY
  end

  def spread_use
    params, value = pick([["a, b", "[a, b]"], ["a, (b, c)", "[a, b, c]"], ["(a, b), c", "[a, b, c]"], ["(a, *b)", "[a, b]"], ["a", "a"], ["a, ", "a"]])
    params = params.delete_suffix(", ") + "," if params == "a, "
    pick([
           "p t { xs.#{pick(%w[map each flat_map select reject each_with_index.map])} { |#{params}| p #{value} } }",
           "p t { h.#{pick(%w[each map each_value transform_values each_pair])} { |#{params}| p #{value} } }",
           "p t { xs.each_with_index { |#{params}| p #{value} } }",
           "a, b = xs[#{@rng.rand(3)}]\np a, b",
           "p t { xs.sum { |#{params}| 1 } }"
         ])
  end

  def text
    <<~RUBY
      class T
        def initialize(v) = @v = v
        #{pick(["def to_s = \"T\#{@v}\"", "def to_s(b = 10) = \"T\#{@v}/\#{b}\"", "def to_s(*a) = \"T\#{a.size}\"", "def to_s(k: 1) = \"T\#{k}\"", "def to_s = 5"])}
        #{"def to_str = \"S\#{@v}\"" if chance(0.4)}
        #{"def inspect = \"I\#{@v}\"" if chance(0.7)}
        def show = "<\#{self}>"
      end
      class U
        #{"def to_ary = [T.new(8), 9]" if chance(0.3)}
        def inspect = "U"
        def to_s = "U"
      end
      xs = [T.new(1), T.new(:b), #{pick(PLAIN)}, U.new]
      #{lines(4) { text_use }}
    RUBY
  end

  def text_use
    v = pick(["xs[0]", "xs[1]", "xs[2]", "T.new(4)", "U.new"])
    pick([
           "puts t { \"a\#{#{v}}b\" }", "p t { #{v}.to_s }", "p t { #{v}.to_s(#{pick(%w[2 16])}) }", "puts #{v}", "puts xs.first(3)",
           "p t { [T.new(1), 2, U.new].join(#{pick(["", "\"-\""])}) }", "p t { xs.map(&:to_s).size }", "p t { T.new(5).show }",
           "p t { \"x\" + #{v} }", "p t { xs.first(2).map { |x| x.to_s } }", "print #{v}, \"\\n\"", "p t { String(#{v}) }"
         ])
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 11, count: 100)
  SemanticsCompare.run("own-name-check", opts) { |rng| OwnNameCase.new(rng).source }
end
