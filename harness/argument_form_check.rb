# frozen_string_literal: true

# メソッドとブロックの引数の形の残り（呼び先がわからない `**h`、rescue などのある既定値、受け手がわからない `xs.map { |*r| … }`、
# 並びの違う Data の `K.new(b: 1, a: 2)` など）の、ランダムな差分テスト（docs/decisions/2026-12-27-argument-forms.md）。
#
#   $CRUBY harness/argument_form_check.rb [--seed N] [--count N] [--jobs N]
#
# 引数の値・評価の順・例外のメッセージを、CRuby と意味論で比べる。

require_relative "semantics_compare"

class ArgumentFormCase
  HEAD = <<~RUBY
    def note(x)
      print "<", x.inspect, ">"
      x
    end

    def try
      p yield
    rescue ArgumentError, TypeError, NoMethodError => e
      puts "\#{e.class}: \#{e.message}"
    end

    E = {}
    H = { k: 7 }
    S = { z: 1, l: 2 }

  RUBY

  def initialize(rng) = @rng = rng

  def source = HEAD + pick([method(:splatted), method(:hidden), method(:defaults), method(:receivers), method(:receivers), method(:records), method(:lambdas)]).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &).join("\n")

  def values(n) = Array.new(@rng.rand(n)) { |i| chance(0.3) ? "note(#{i})" : i.to_s }

  # 空かもしれない `**h`
  def spread = pick(["**E", "**E", "**H", "**S", "**{}", "**note(E)", "**note(H)", "**nil", "k: 1, **E", "z: note(2), **H", "**E, **E"])

  # 必須でない引数を持つ、キーワードを取らない引数の並びと、その値
  def plain_parameters
    pick([%w[a [a]], ["a, b = note(5)", "[a, b]"], ["a = 1", "[a]"], ["*r", "r"], ["a, *r", "[a, r]"], ["", "[]"], ["a, b", "[a, b]"]])
  end

  # キーワードを取らない def と initialize を、`f(**h)` で呼ぶ
  def splatted
    a, va = plain_parameters
    b, vb = plain_parameters
    c, vc = plain_parameters
    t, vt = plain_parameters
    call = lambda do
      args = [*values(3), spread].join(", ")
      pick(["A.new(#{args}).v", "[A, B][#{@rng.rand(2)}].new(#{args}).v", "A.make(#{args}).v", "B.make(#{args}).v", "A.new(*[1, 2]).go(#{args})", "A.new(*[1]).send(:go, #{args})", "top(#{args})", "R.new(1, #{args})", "D.new(x: #{args[/\d/] || 0})",
            "C.new(#{args}).v", "[A, C, R][#{@rng.rand(3)}].new(#{args})"])
    end
    <<~RUBY
      class A
        def initialize(#{a}) = @v = #{va}
        def v = @v
        def go(#{b}) = #{vb}
        def self.make(*xs, **o) = #{pick(%w[new self.new])}(*xs, **o)
        def inspect = "A(\#{@v})"
      end
      class B < A
        #{chance(0.5) ? "def initialize(#{c}) = @v = [:b, #{vc}]" : "def other = 1"}
      end
      class C
        attr_reader :v
        def initialize(#{pick(["x = 1, k: 2", "k:", "x, **o"])}) = @v = [#{pick(%w[:c 3])}]
        def inspect = "C"
      end
      R = Struct.new(:x, :y)
      D = Data.define(:x)
      def top(#{t}) = #{vt}
      #{times(5) { "try { #{call.call} }" }}
    RUBY
  end

  # キーワードを取る def のあるファイルで、Proc・yield・別のクラスの同じ名前へ渡すキーワード
  def hidden
    f = pick(["proc { |a, k: 0| [a, k] }", "lambda { |a, k: 0| [a, k] }", "proc { |*a, **o| [a, o] }", "proc { |a| a }", "proc { |*a| a }"])
    g = pick(["{ |a, k: 3| [a, k] }", "{ |a, **o| [a, o] }", "{ |*a| a }", "{ |a| a }"])
    keys = -> { pick(["k: 4", "k: note(5)", "**H", "**E", "**S", "k: 1, z: 2", "z: note(3)"]) }
    call = lambda do
      pick(["f.call(#{[*values(3), keys.call].join(", ")})", "give { |a, b| [a, b] }", "give #{g}", "[A.new, W.new][#{@rng.rand(2)}].size(#{keys.call})", "[A.new, W.new][#{@rng.rand(2)}].size",
            "[A.new, W.new].map { |v| v.send(:tag, #{keys.call}) }", "A.new.tag(*xs, note(1), #{keys.call})", "A.new.tag(*xs, xs.size, #{keys.call})", "A.new.tag(*xs, #{pick(["xs.pop", "(xs << 3; 0)", "drop(xs)"])}, #{chance(0.3) ? "*xs, " : ""}#{keys.call})", "W.new.go(#{keys.call})", "W.new(#{[*values(2), keys.call].join(", ")}).size", "relay(#{keys.call})"])
    end
    <<~RUBY
      class A
        def size(k: 9) = [:size, k]
        def tag(*a, **o) = [a, o]
      end
      class W
        attr_reader :size
        def initialize(*a) = @size = a
        def tag(x = 0) = [:w, x]
        def go(k: 1) = [:go, k]
      end
      def drop(a) = a.shift
      xs = [1, 2]
      f = #{f}
      def give = yield(1, #{pick(["k: 5", "**H", "z: 6"])})
      def relay(...) = A.new.tag(...)
      #{times(5) { "try { #{call.call} }" }}
    RUBY
  end

  # rescue・ブロック・代入のある既定値
  def defaults
    value = lambda do |i|
      prior = i.zero? ? "1" : "a#{i - 1}"
      pick(["(Integer(#{pick(['"z"', '"4"', prior])}) rescue #{prior})", "begin; raise ArgumentError, \"no\" if #{prior} == 1; #{i}; rescue ArgumentError; note(:r#{i}); end", "[1, 2].map { |v| [v, #{prior}] }",
            "(@s = note(#{i}))", "(#{prior}.nil? ? raise(ArgumentError, \"nil\") : #{prior})", "note(#{i})", "(block_given? ? yield(#{i}) : #{prior})", "begin\n    note(#{i})\n  ensure\n    print \"!\"\n  end"])
    end
    names = Array.new(2 + @rng.rand(2)) { |i| "a#{i}" }
    lead = @rng.rand(2)
    list = names.each_with_index.map { |n, i| i < lead ? n : "#{n} = #{value.call(i)}" }
    list << pick(["*r", "last"]) if chance(0.4)
    seen = "[#{(names + list.grep(/\A(?:\*r|last)\z/).map { _1.delete("*") }).join(", ")}, @s]"
    call = -> { "K.new.go(#{Array.new(@rng.rand(5)) { |i| pick([i.to_s, "nil", "note(#{i})", "\"5\""]) }.join(", ")})#{" { |v| [v] }" if chance(0.3)}" }
    <<~RUBY
      class K
        def go(#{list.join(", ")})
          #{seen}
        end
        #{"def up = go(1, 2)" if chance(0.4)}
      end
      class L < K
        def go(*) = [:l, super]
      end
      #{times(5) { "try { #{call.call.then { |c| chance(0.3) ? c.sub("K", "L") : c } } }" }}
    RUBY
  end

  # 受け手の種類が文面からわからない、組み込みのメソッドのブロック
  def receivers
    kinds = ["[1, [2, 3], [4], []]", "{ a: 1, b: [2, 3] }", "(1..3)", "[[1, 2], [3, 4]]", "[[5, 6]].each", "[1, 2].each_with_index", "%w[a b].each", "[1, 2, 3].each_slice(2)", "[[1, 2]].lazy", "{ c: 3 }.each", "[3, [4]].map", "Pairs.new", "Pairs.new.each_entry"]
    list = pick(["*r", "a, *r", "a, b = 5", "a, b = note(5)", "*r, z", "a, (b, *c)", "a, *", "a, k: 1", "a, b = 5, *r", "*r, **o"])
    names = list.scan(/\b[a-z]\b/).uniq - ["k"]
    names << "k" if list.include?("k:")
    names.delete("5")
    m = -> { pick(["map", "each", "select", "reject", "flat_map", "count", "each_with_index", "find", "any?", "sort_by", "partition", "each_entry", "filter_map", "group_by", "min_by", "sum", "to_h", "reverse_each", "take_while", "each_with_object([])", "inject(0)", "each_slice(2)", "each_cons(2)"]) }
    call = lambda do
      name = m.call
      seen = "[#{names.join(", ")}]"
      body = case name
             when "sum", "inject(0)" then "note(#{seen}); 1"
             when "sort_by", "min_by" then "note(#{seen}); 1"
             when "to_h" then "[#{seen}, 1]"
             else "note(#{seen})"
             end
      "v.#{name} { |#{list}| #{body} }"
    end
    <<~RUBY
      class Pairs
        include Enumerable
        def each
          return to_enum(:each) unless block_given?

          yield 1, 2
          yield 3
          yield [4, 5]
        end
      end
      def kind(i) = [#{Array.new(3) { pick(kinds) }.join(", ")}][i]
      #{times(3) { |i| "v = kind(#{i})\n#{times(2) { "try { r = #{call.call}; r.is_a?(Array) || r.is_a?(Hash) ? r : 0 }" }}" }}
      #{"w = [1, [2, 3]].each\ntry { w.map { |#{list}| note([#{names.join(", ")}]) } }" if chance(0.4)}
    RUBY
  end

  # メンバーの順でない Data と、同じキーが2つある `with`
  def records
    pairs = lambda do |n|
      Array.new(n) { "#{pick(%w[x y y x z w])}: #{chance(0.5) ? "note(#{@rng.rand(9)})" : @rng.rand(9)}" }.join(", ")
    end
    <<~RUBY
      P = Data.define(:x, :y)
      class Q < Data.define(:x, :y)
        def sum = [x, y]
      end
      v = P.new(x: 1, y: 2)
      #{times(3) { "try { P.new(#{pairs.call(@rng.rand(4))}) }" }}
      #{times(2) { "try { Q.new(#{pairs.call(2)}).sum }" }}
      #{times(2) { "try { v.with(#{pairs.call(1 + @rng.rand(3))}) }" }}
    RUBY
  end

  # `*x` と、ほかの引数を混ぜて呼ぶ lambda。印のない `ruby2_keywords`
  def lambdas
    list = pick(["*r", "a, *r", "a, b = 2", "a, b", "*r, z", "a = 1, *r"])
    names = list.scan(/\b[a-z]\b/).uniq
    kind = pick(%w[lambda proc])
    more = pick(["", "", ".ruby2_keywords"])
    more = "" if list.include?("*")
    call = lambda do
      args = [*values(3), "*#{pick(%w[xs [4] [] nil])}", *values(2)]
      args << pick(["**E", "k: 1", "**H"]) if chance(0.2)
      "#{pick(%w[f g hs[0]])}.call(#{args.join(", ")})"
    end
    <<~RUBY
      xs = [1, 2]
      f = #{kind} { |#{list}| [#{names.join(", ")}] }#{more}
      g = #{pick(%w[proc lambda])} { |*q| q }
      hs = [#{pick(%w[f g])}]
      #{times(5) { "try { #{call.call} }" }}
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 250)
SemanticsCompare.run("argument-form-check", opts) { |rng| ArgumentFormCase.new(rng).source }
