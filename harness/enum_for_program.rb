# frozen_string_literal: true

# `to_enum(:m, …)`・`enum_for(:m, …)` を使うランダムなプログラム（harness/generator_check.rb --kind to_enum が使う）。
# m の書き方（yield・`&b`・再帰・ほかのメソッドへの受け渡し）、渡す値の数、引数、受け手（self・式・クラスの関数・トップレベル）、
# 使い方（回す・途中で止める・next）を組み合わせる。
class EnumForProgram
  USES = { 1 => ["to_a", "first", "first(2)", "count", "include?(2)", "map { |v| [v] }", "each { |v| p v }", "select { |v| v }", "with_index(1).to_a", "each_with_index { |v, i| p [i, v] }",
                 "each_slice(2).to_a", "inject { |a, b| [a, b] }", "each_with_object([]) { |v, a| a << v }", "lazy.map { |v| [v, 0] }.first(2)", "find { |v| v }", "each { |v| break v }", "map(&:to_s)",
                 "with_object([]).each { |v, a| a << v }", "sort_by { |v| v.to_s }", "each_entry.to_a", "class", "reject { |v| v }.size", "flat_map { |v| [v, v] }", "each(2) { |v| p v }",
                 "then { |e| [e].map(&:to_a) }", "then { |e| [1, 2].zip(e) }"],
           2 => ["to_a", "first", "map { |a, b| [b, a] }", "each { |a, b| p [a, b] }", "each { |a| p a }", "count", "select { |a, b| b }", "with_index.map { |(a, b), i| [i, b, a] }", "map { |v| [v] }",
                 "each_slice(2).to_a", "to_h { |a, b| [a.to_s, b] }", "each_with_index.to_a", "find { |a, b| b }"],
           3 => ["to_a", "first(1)", "map { |a, b, c| [c, a, b] }", "each { |a, b, c| p [a, b, c] }", "select { |a, b, c| c }", "count"],
           0 => ["to_a", "count", "first", "each_slice(2).to_a"] }.freeze
  NEXT = ["next", "peek", "next", "next", "rewind.class", "take(1)"].freeze
  BUILTIN = [["[3, 1, 2]", %w[each map select reject each_with_index flat_map filter_map reverse_each collect find_all]], ["{ a: 1, b: nil }", %w[each map select each_with_index reject filter_map]],
             ["(1..4)", %w[each map select each_with_index]], ["\"abc\"", %w[each_char]], ["3", %w[times]]].freeze

  def initialize(rng) = @rng = rng

  def source
    return builtin if chance(0.12)

    @arity = pick([1, 1, 1, 1, 2, 2, 3, 0])
    @next = @arity.between?(1, 2) && chance(0.25)
    case pick(%i[instance instance instance instance function top recursive enumerable chain])
    when :instance then instance
    when :function then function
    when :top then top
    when :recursive then recursive
    when :enumerable then enumerable
    else chain
    end
  end

  private

  def chance(x) = @rng.rand < x
  def pick(xs) = xs.sample(random: @rng)
  def tried(call) = "begin; p(#{call}); rescue StandardError => err; puts err.class, err.message; end"
  def maker = pick(%w[to_enum enum_for])

  def uses(e)
    return ["e = #{e}", *Array.new(@rng.rand(2..5)) { tried("e.#{pick(NEXT)}") }].join("\n") if @next

    Array.new(@rng.rand(1..3)) { tried("#{e}.#{pick(USES[@arity])}") }.join("\n")
  end

  # ブロックに渡す値
  def values(xs) = Array.new(@arity) { pick(xs) }.join(", ")

  def give(xs)
    call = @block ? pick(["#{@block}.call(#{values(xs)})", "#{@block}.(#{values(xs)})"]) : "yield#{"(#{values(xs)})" if @arity > 0}"
    chance(0.1) ? "r = #{call}\nputs \"got\" unless r\n" : call
  end

  def statement(xs, depth = 0)
    simple = [-> { give(xs) }] * 3
    simple << -> { "puts \"in\"" } unless @next
    simple << -> { "return :early if #{pick(["@n > 2", "k == 1"])}" } if @member
    return pick(simple).call if depth > 1 || chance(0.4)

    nested = [-> { "[5, nil, 6].each { |v| #{statement(xs + ["v"], depth + 1).tr("\n", ";")} }" }, -> { "if #{pick(["k == 1", "k == 2", "true"])}\n#{statement(xs, depth + 1)}\nelse\n#{statement(xs, depth + 1)}\nend" },
              -> { "i = 0\nwhile i < 2\n#{give(xs + ["i"])}\ni += 1\nend" }]
    nested << -> { "@xs.each { |v| #{give(xs + ["v"])} }" } if @member
    nested << -> { "@xs.each(&#{@block})" } if @member && @block && @arity == 1
    nested << -> { "@xs.each_with_index(&#{@block})" } if @member && @block && @arity == 2
    nested << -> { "begin\n#{statement(xs, depth + 1)}\nensure\nputs \"end\"\nend" } unless @next
    pick(nested).call
  end

  # ブロックの変数を隠すか、書き換える文
  def rebind = pick(["[3].each { |#{@block}| p #{@block} }", "#{@block} &&= nil", "#{@block} = nil if @never", "[4].each { |v; #{@block}| #{@block} = v }"])

  def body(xs)
    text = Array.new(@rng.rand(1..3)) { statement(xs) }.join("\n")
    text = "#{rebind}\n#{text}" if @block && chance(0.06)
    "#{text}\n#{pick(["self", ":done", "nil", "@n"])}" if chance(0.6)
    chance(0.6) ? "#{text}\n#{pick([":done", "nil", *("self.class" if @member)])}" : text
  end

  # def name(k) の全体。guard はブロックがないときに Enumerator を返す文
  def method(name, head: "", xs: %w[1 :s nil k], keyword: false)
    @block = chance(0.35) ? pick(%w[blk b]) : nil
    list = [keyword ? "k: 1" : "k = 1", *("&#{@block}" if @block)].join(", ")
    named = pick([":#{name}", ":#{name}", "\"#{name}\"", "__method__"])
    call = "#{maker}(#{named}, #{keyword ? "k: k" : "k"})"
    test = @block && chance(0.6) ? @block : "block_given?"
    guard = pick(["return #{call} unless #{test}", "return #{call} unless #{test}", "return #{call} if !#{test}"])
    guard = "" if chance(0.15)
    @guarded = !guard.empty?
    "def #{head}#{name}(#{list})\n#{guard}\n#{body(xs)}\nend"
  end

  def argument = pick(["", "(1)", "(2)", "(@n)"].first(3))

  def instance
    @member = true
    text = method("walk", xs: %w[1 :s nil k @n self.n])
    e = @guarded && chance(0.7) ? "h.walk#{argument}" : "h.#{maker}(:walk#{pick(["", ", 1", ", 2"])})"
    <<~RUBY
      class Holder
        attr_reader :n
        def initialize(n, xs) = (@n = n; @xs = xs)
        #{text}
      #{"  def rewind = (puts \"rewind\"; @n += 1)" if chance(0.05)}
      #{"  def walk_all = #{maker}(:walk, 2)" if chance(0.3)}
      end
      h = Holder.new(#{@rng.rand(1..3)}, [7, 8])
      #{uses(e)}
      #{"p h.walk_all.to_a" if text.empty?}
    RUBY
  end

  def function
    text = method("gen", head: "self.")
    "module Gen\n#{text}\nend\n#{uses(@guarded ? "Gen.gen#{argument}" : "[4].each")}"
  end

  def top
    text = method("gen")
    "#{text}\n#{uses(@guarded ? "gen#{argument}" : "to_enum(:gen#{pick(["", ", 2"])})")}"
  end

  # 自分と同じクラスのほかのオブジェクトへ、受け取ったブロックを渡す
  def recursive
    @arity = 1
    call = pick(["k.each(&b)", "k.each { |v| b.call(v) }"])
    <<~RUBY
      class Tree
      #{"  include Enumerable" if chance(0.5)}
        def initialize(v, kids = []) = (@v = v; @kids = kids)
        def each(&b)
          return #{maker}(#{pick([":each", "__method__", nil])}) unless b
          #{pick(["b.call(@v)", "b.(@v)"])}
          @kids.each { |k| #{call} }
          #{pick(["self", "nil", "@v"])}
        end
      end
      t = Tree.new(1, [Tree.new(2, [Tree.new(5)]), Tree.new(#{pick(%w[3 nil :x])})])
      #{uses("t.each")}
    RUBY
  end

  # Enumerable のメソッドと、受け手のクラスが混ざる形
  def enumerable
    @arity = 1
    name, arity = pick([["each", 1], ["map", 1], ["each_slice, 2", 1], ["each_slice, #{pick(%w[0 nil -1])}", 1], ["map, 2", 1], ["each_with_index", 2], ["select", 1], ["reverse_each", 1], ["each_cons, 2", 1]])
    @next = false if name.include?("each_") || name == "reverse_each"
    @arity = arity
    <<~RUBY
      class Bag
        include Enumerable
        def initialize(*xs) = @xs = xs
        def each
          return #{maker}(:each) unless block_given?
          @xs.each { |x| yield x }
        end
      end
      [Bag.new(4, nil, 6), [1, 2], (3..5)].each do |c|
        #{uses("c.#{maker}(:#{name})")}
      end
    RUBY
  end

  # &b を、もう1つのメソッドへ渡す
  def chain
    @arity = 1
    <<~RUBY
      class Relay
        def initialize(xs) = @xs = xs
        def inner(&b)
          #{pick(["return #{maker}(:inner) unless b", ""])}
          @xs.each(&b)
          :inner
        end
        def outer(&b)
          return #{maker}(:outer) unless #{pick(["b", "block_given?"])}
          inner(&b)
          #{pick(["b.call(0)", "yield 0", "inner { |x| yield x }"])}
        end
      end
      r = Relay.new([1, 2])
      #{uses("r.outer")}
      r.outer { |x| p x }
      p r.inner { |x| x }
    RUBY
  end

  def builtin
    recv, names = pick(BUILTIN)
    name = pick(names)
    @arity = name == "each_with_index" ? 2 : 1
    @next = !recv.start_with?("{") && name != "reverse_each" && chance(0.3)
    "xs = #{recv}\n#{uses("xs.#{maker}(:#{name})")}\n#{tried("xs.#{maker}(:#{name})") if chance(0.3)}"
  end
end
