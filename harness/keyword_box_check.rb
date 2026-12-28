# frozen_string_literal: true

# 呼び先が文面から決まらないキーワード引数、Data の `K.new(**h)`・`x.with(**h)`、クラスの関数の `&b` の、ランダムな差分テスト
# （docs/decisions/2026-12-24-keyword-box.md）。
#
#   $CRUBY harness/keyword_box_check.rb [--seed N] [--count N] [--jobs N]
#
# 引数の形が違う同じ名前のメソッドと、いろいろな渡し方の呼び出しを組み合わせたプログラムを作り、CRuby と意味論の出力を比べる。
# 引数を数える順・評価の順・例外のメッセージも比べる。

require_relative "semantics_compare"

class KeywordBoxCase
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

  RUBY

  def initialize(rng) = @rng = rng

  def source = HEAD + pick([method(:keywords), method(:keywords), method(:data), method(:blocks), method(:functions)]).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x

  # 引数の並びと、受け取った値を並べた配列
  def parameters(block: true)
    list = Array.new(@rng.rand(3)) { |i| "a#{i}" }
    list += Array.new(@rng.rand(2)) { |i| "o#{i} = note(#{10 + i})" }
    list << "*r" if chance(0.3)
    keys = %w[k l m].select { chance(0.45) }
    list += keys.map { |k| chance(0.5) ? "#{k}:" : "#{k}: note(:#{k})" }
    # CRuby 4.0.4 は、必須の引数とキーワードだけの def を2つの場所から呼ぶと、後の場所で引数の数を調べず、キーワードの値を取り違えることがある
    # （`def go(k: 1, m: 2) = [k, m]` に go(k: 1, m: 4) の後で go(0, k: 1) とすると [0, 2] になる）。この形を作らない
    list << "**o" if chance(0.35) || (keys.any? && list.none? { |x| x.start_with?("o", "*") })
    list << "&b" if block && chance(0.4)
    names = list.map { |x| x[/\w+/] }
    [list.join(", "), "[#{names.map { |n| n == "b" ? "(b ? b.call(1) : nil)" : n }.join(", ")}]"]
  end

  def arguments
    list = Array.new(@rng.rand(4)) { |i| chance(0.15) ? "*[#{i}, #{i + 1}]" : chance(0.3) ? "note(#{i})" : i.to_s }
    list << "{ k: 5 }" if chance(0.1)
    keys = %w[k l m z].select { chance(0.35) }.shuffle(random: @rng)
    list += keys.map { |k| "#{k}: #{chance(0.4) ? "note(:v#{k})" : @rng.rand(9)}" }
    list.insert(chance(0.7) ? -1 : [list.size - keys.size, 0].max, "**#{pick(%w[E H S])}") if chance(0.4)
    list
  end

  # 引数の並び list の、必須のものにちょうど合う引数
  def fitting(list)
    names = list.split(", ")
    names.grep(/\Aa\d/).map { |x| "note(:#{x})" } + names.grep(/:\z/).map { |k| "#{k} #{@rng.rand(9)}" } + (names.include?("**o") && chance(0.5) ? ["**H"] : [])
  end

  def keywords
    a, va = parameters
    b, vb = parameters
    c, vc = parameters
    kid = chance(0.5) ? "def go(#{b}) = [:kid, *#{vb}]" : pick(["def go(...) = [:kid, super(...)]", "def go(*x, **y) = [:kid, super(*x, **y)]", "def go(x = 1, k: 2) = [:kid, super(x, k: k)]"])
    calls = Array.new(3) do
      block = chance(0.2) ? " { |x| [x, :blk] }" : ""
      "[A.new, B.new, C.new#{", 5, nil" if chance(0.2)}].each { |v| try { v.#{pick(%w[go go again])}(#{arguments.join(", ")})#{block} } }"
    end
    <<~RUBY
      E = {}
      H = { k: 7 }
      S = { z: 1, l: 2 }
      class A
        def go(#{a}) = [:a, *#{va}]
        alias again go
      end
      class B < A
        #{kid}
      end
      class C
        def go(#{c}) = [:c, *#{vc}]
        def again(#{pick(["*x", "x = 0, **y", "x = 0, k: 1"])}) = [:again, x]
      end
      #{calls.join("\n")}
    RUBY
  end

  # 組み込みのクラスの関数と同じ名前の def があるときの、受け手がわかる呼び出しと、値で受け取った呼び出し
  def functions
    name = pick(%w[sqrt sin cbrt])
    a, va = parameters
    b, vb = parameters
    <<~RUBY
      E = {}
      H = { k: 7 }
      S = { z: 1, l: 2 }
      class A
        def self.#{name}(#{a}) = [:a, *#{va}]
      end
      class B
        def #{name}(#{b}) = [:b, *#{vb}]
      end
      def by(x, *y, **z) = x.#{name}(*y, **z)
      #{Array.new(4) { "try { #{pick(%w[A B.new Math])}.#{name}(#{pick([arguments.join(", "), "note(1), **E", "0, **E"])}) }" }.join("\n")}
      #{Array.new(2) { "[A, B.new].each { |x| try { by(x, #{pick(%w[**E 1,**E note(1),k:2 1,**H])}) } }" }.join("\n")}
    RUBY
  end

  def data
    key = -> { pick([":x", ":x", ":y", ":y", ":z", "\"x\"", "\"y\"", "\"w\"", "3", "nil"]) }
    hash = -> { "{ #{Array.new(@rng.rand(4)) { "#{key.call} => #{@rng.rand(9)}" }.join(", ")} }" }
    call = lambda do
      list = [*("x: note(1)" if chance(0.3)), "**#{hash.call}", *("y: note(2)" if chance(0.4))]
      list << "**#{hash.call}" if chance(0.2)
      list.unshift("4") if chance(0.05)
      list.join(", ")
    end
    <<~RUBY
      P = Data.define(:x, :y)
      class Q < Data.define(:x)
        def twice = x * 2
      end
      vs = [P.new(x: 1, y: 2), Q.new(x: 3)]
      #{Array.new(3) { "try { #{pick(%w[P P Q])}.new(#{call.call}) }" }.join("\n")}
      #{Array.new(3) { "vs.each { |v| try { v.with(#{call.call}) } }" }.join("\n")}
    RUBY
  end

  def blocks
    a, va = parameters(block: false)
    b, vb = parameters(block: false)
    with = ->(list, value) { ["#{[list, "&b"].reject(&:empty?).join(", ")}", "[#{value}, b ? b.call(2, 3) : :none]"] }
    plain = ->(list, value) { [list, pick([value, "[#{value}, block_given?]", "[#{value}, yield(4, 5)]"])] }
    pa, xa = with.call(a, va)
    pb, xb = pick([with, plain]).call(b, vb)
    given = -> { pick(["", "", " { |x, y| [x, y] }", " { |x| x }", :pass]) }
    call = lambda do |to|
      g = given.call
      args = (chance(0.75) ? fitting(to == "A" ? pa : pb) : arguments) + (g == :pass ? ["&#{pick(%w[f n i])}"] : [])
      "#{to}.go(#{args.join(", ")})#{g unless g == :pass}"
    end
    <<~RUBY
      E = {}
      H = { k: 7 }
      S = { z: 1, l: 2 }
      class A
        def self.go(#{pa}) = [:a, #{xa}]
        def go(x = 1) = [:i, self.class.go(x)#{", self.class.go(x) { |y| y }" if chance(0.5)}]
        def self.via(x) = go(x) { |y| [y, x] }
      end
      class B < A
        #{chance(0.6) ? "def self.go(#{pb}) = [:b, #{xb}]" : "def other = 1"}
      end
      module M
        def self.go(#{pb}) = [:m, #{xb}]
      end
      f = proc { |x, y| [y, x] }
      n = nil
      i = 3
      #{Array.new(4) { "try { #{call.call(pick(%w[A B M]))} }" }.join("\n")}
      [A.new, B.new].each { |v| try { v.go } }
      [A, B].each { |v| try { v.via(1) } }
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("keyword-box-check", opts) { |rng| KeywordBoxCase.new(rng).source }
