# frozen_string_literal: true

# harness/core_reopen_check.rb が使う、ランダムなプログラムの作り方。
module CoreReopenProgram
  # `Range#each` の定義し直しと undef（harness/source_rewrite_range_walk.rb）
  class RangeEach
    # Range を受け取る使い方。R は受け手
    CALLS = ["R.map { |x| [x] }", "R.to_a", "R.entries", "R.select { |x| x }", "R.reject { |x| x == 9 }", "R.each { |x| p x }", "R.each_with_index { |x, i| p [x, i] }", "R.each_slice(2) { |s| p s }",
             "R.each_cons(2) { |s| p s }", "R.each_slice(2).to_a", "R.each_with_index.to_a", "R.map.to_a", "R.each_with_object([]) { |x, m| m << x }", "R.inject { |a, b| [a, b] }", "R.inject(0) { |a, b| a + 1 }",
             "R.first(2)", "R.first(0)", "R.first", "R.last", "R.last(2)", "R.min", "R.max", "R.min(2)", "R.max(2)", "R.minmax", "R.min_by { |x| x.to_s }", "R.max { |a, b| a.to_s <=> b.to_s }",
             "R.minmax { |a, b| a.to_s <=> b.to_s }", "R.sum", "R.sum(1)", "R.sum(0.5)", "R.sum { |x| 2 }", "R.sum(0.0) { |x| x == 9 ? 0.1 : 3 }", "R.count", "R.count(9)", "R.count { |x| x }", "R.reverse_each { |x| p x }",
             "R.include?(2)", "R.size", "R.any?", "R.any? { |x| x == 9 }", "R.all? { |x| x }", "R.none?", "R.find { |x| x == 9 }", "R.find_index(9)", "R.partition { |x| x == 9 }", "R.group_by { |x| x.class }", "R.sort_by { |x| x.to_s }",
             "R.take(1)", "R.take_while { |x| x == 9 }", "R.drop(1)", "R.drop_while { |x| x == 9 }", "R.tally", "R.uniq", "R.flat_map { |x| [x, 0] }", "R.filter_map { |x| x }", "R.chunk_while { |a, b| a == b }.to_a", "R.each_entry { |x| p x }",
             "R.zip([5, 6])", "R.each { |x| break x }", "R.each_slice(1) { |x| break x }", "R.map(&:to_s)", "R.select(&f)", "R.map(&f)", "R.partition(&none).class", "R.sum(2, &f)", "R.count(&f)", "R.each(&f)", "R.each_with_index(&f)",
             "R.sum(1, 2)", "R.group_by.each { |x| x == 9 }", "R.grep(Integer)", "R.each_entry.to_a", "R.min_by.each { |x| 1 }", "R.each.to_a", "R.each_with_object(3).to_a", "R.sort { |a, b| a.to_s <=> b.to_s }", "R.map { |a, b| [a, b] }", "R.each { |a, b| p [a, b] }"].freeze
    RANGES = ["(1..3)", "(1..3)", "(1...4)", "(3..1)", "r", "r", "Range.new(2, 4)", "(\"a\"..\"c\")", "xs", "(..3)"].freeze
    BODIES = ["yield 9", "yield 9; yield 4", "p :walk; yield 7; :done", "x = 3; yield x; yield x + 1; self", "yield 1.5; yield 2", "yield nil", "i = first; while i < 3; yield i * 2; i += 1; end", "return 5 if exclude_end?; yield 0",
              "yield 9; raise \"late\"", "yield 9\n  rescue ArgumentError\n    p :rescued\n  ensure\n    p :done", "", "[5, 6].each { |v| yield v }", "r = yield(1); p r", "yield 1, 2", "yield 1, 2; yield 3, 4", "yield 1; yield 2, 3",
              "yield a", "a = 5; yield a", "yield first; yield self.end", "b = [self.begin, size]; b.each { |v| yield v }", "p b = exclude_end?; yield b"].freeze

    def initialize(rng) = @rng = rng

    def source
      parts = ["r = 1..3", "xs = [9, 1]", "f = proc { |x| x }", "none = nil"]
      parts << "early = #{pick(["r.map", "(1..2).each_slice(2)", "r.each_with_index", "r.select"])}" if (early = chance(0.4))
      parts << "def go(r)\n#{uses(1).join("\n")}\nend" if (go = chance(0.5))
      parts.concat(uses(1)) if chance(0.4)
      @rng.rand(1..3).times do
        parts << change
        parts.concat(uses(@rng.rand(1..2)))
        parts << "go(r)" if go && chance(0.7)
        parts << tried("early.to_a") if early
      end
      "#{parts.join("\n")}\n"
    end

    private

    def chance(x) = @rng.rand < x
    def pick(xs) = xs.sample(random: @rng)
    def tried(call) = "begin; p(#{call}); rescue StandardError => e; puts e.class; puts e.message; end"
    # `(..3).reverse_each { … }` は終わらない
    def uses(n) = Array.new(n) { (call = pick(CALLS)) && tried(call.sub("R") { pick(call.include?("reverse_each") ? RANGES - ["(..3)"] : RANGES) }) }

    def change
      text = chance(0.2) ? pick(["undef each", "undef_method :each"]) : "def each#{pick(["", "", "", "", "()", "(a = 1)", "(a = 1, *r)", "(*r)", "(a = [3, 4].map { |v| v + 1 }.sum)", "(a)"])}\n    #{pick(BODIES)}\n  end"
      other = chance(0.2) ? "  def twice = map { |x| [x, x] }\n" : ""
      text = pick(["if 1 > 0\n  #{text}\n  end", "if 1 > 2\n  #{text}\n  end", "#{text} unless 1 > 2"]) if other.empty? && chance(0.25)
      "class Range\n#{other}  #{text}\nend#{"\np r.twice" unless other.empty? || text.start_with?("undef")}"
    end
  end
end

module CoreReopenProgram
  # 開いたクラスの @x、Enumerable に届く super、引数の数が合わない呼び出し、同じメソッドの定義し直し、名前を変数で渡す send
  # （harness/source_rewrite_core.rb・_core_ivars.rb・_core_view.rb・_send_names.rb）
  class Members
    VALUES = ["5", "nil", ":s", "[1, 2]", "{ a: 1 }", "\"st\"", "Tag.new(3)", "Tag2.new(4)", "Bare.new", "t", "xs", "(1..3)"].freeze
    ITERATORS = { "map" => "{ |x| [x] }", "select" => "{ |x| x != 1 }", "count" => "{ |x| x == 2 }", "min_by" => "{ |x| x.to_s }", "sort_by" => "{ |x| x.to_s }", "reject" => "{ |x| x == 1 }", "any?" => "{ |x| x == 2 }",
                  "find_index" => "{ |x| x == 2 }", "partition" => "{ |x| x == 2 }", "each_slice" => "{ |s| p s }", "take_while" => "{ |x| x != 2 }", "sum" => "{ |x| 2 }", "inject" => "{ |a, b| [a, b] }" }.freeze

    def initialize(rng) = @rng = rng

    def source
      parts = ["class Tag; def initialize(v) = @v = v; def v = @v; def own = :own; end", "class Tag2 < Tag; def label(a) = [:t2, a]; end", "class Bare; end", "t = Tag.new([0])", "xs = [3, 1, 2]"]
      @rng.rand(2..4).times do
        parts << send(pick(%i[slots tables views labels labels sends inner]))
        parts << use if @used && chance(0.8)
      end
      "#{parts.compact.join("\n")}\n"
    end

    private

    def chance(x) = @rng.rand < x
    def pick(xs) = xs.sample(random: @rng)
    def tried(call) = "begin; p(#{call}); rescue StandardError => e; puts e.class; puts e.message.sub(/0x\\h+/, \"\"); end"
    def use = tried(pick(@used).sub("R") { pick(VALUES) })

    # Object のメソッドの中の @v
    def slots
      return if @table || @slots

      @slots = true
      @used = [*@used, "R.peek", "R.poke(7)", "R.bump"]
      "class Object\n  def peek = @v\n  def poke(x)\n    @v = x\n    [peek, x]\n  end\n  def bump = #{pick(["@v ||= 1", "@v &&= 2", "@w = @v"])}\nend"
    end

    # Array のメソッドの中の @seen と、rescue => @err
    def tables
      return if @slots || @table

      @table = true
      @used = [*@used, "xs.note(1)", "xs.note(2)", "[1].note(3)", "xs.fail_with(:a)", "xs.last_failure"]
      "class Array\n  def note(x) = (@seen ||= []) << x\n  def fail_with(m)\n    raise ArgumentError, \"no \#{m}\"\n  rescue => @err\n    @err.message\n  end\n  def last_failure = @err&.message\nend"
    end

    # Enumerable の同じ名前のメソッドに届く super
    def views
      m = pick(ITERATORS.keys - (@views ||= []))
      @views << m
      k, v = pick([["Array", "xs"], ["Hash", "{ 1 => 2, 2 => 1 }"], ["Range", "(1..3)"]])
      args = m == "each_slice" ? "(2)" : ""
      @used = [*@used, "#{v}.#{m}#{args} #{ITERATORS[m]}"]
      "class #{k}\n  def #{m}#{args.sub("2", "n")} = #{pick(["[:own, super]", "super"])}\nend"
    end

    # 同じ名前の定義し直しと、数の合わない引数
    def labels
      @used = [*@used, "R.label", "R.label(1)", "R.label(1, 2)", "R.label { 3 }", "[4, nil].map { |x| x.label(8) }"]
      ps = pick(["", "(a)", "(a = 1)", "(a, b = 2)", "(*r)"])
      body = { "" => "[:l]", "(a)" => "[a]", "(a = 1)" => "[a]", "(a, b = 2)" => "[a, b]", "(*r)" => "r" }[ps]
      "class #{pick(%w[Object Object Integer Array NilClass])}\n  def label#{ps} = #{body} + [#{@rng.rand(9)}]\nend"
    end

    # 名前がリテラルだけに決まる send
    def sends
      return if @sends

      @sends = true
      @used = [*@used, "Pick.new.run(1)", "Pick.new.run(nil)", "Pick.new.run(:z)"]
      name = pick(["f == 1 ? :one : :two", "f && :one", "f ? (g = 1; :one) : \"two\"", "(f == 1 && :one) || :two", "begin; f + 1; :one; rescue NoMethodError; :two; end", "case f when 1 then :one when nil then :two end"])
      "class Pick\n  def one(x) = [1, x]\n  def two(x) = [2, x]\n  def run(f)\n    m = #{name}\n    #{pick(["send(m, f)", "__send__(m, f) if m", "send m, 5"])}\n  end\nend"
    end

    # self のクラスだけが持つメソッドの、レシーバのない呼び出しと、だれも呼ばないメソッド
    def inner
      return if @inner

      @inner = true
      @used = [*@used, "Tag.new(1).outer", "Tag2.new(2).outer", "\"ab\".shout"]
      "class Object\n  def outer = [own]\n  def shout = upcase()\n  def unused(k) = Class.new(k) { }\nend"
    end
  end

  # 組み込みの initialize を置き換える `prepend M` と def（harness/source_rewrite_core_init.rb）
  class Initializers
    PARAMETERS = {
      "Array" => ["", "n", "n = 2", "n = (p :n; 2), f = :v", "n, f", "*a", "*a, **kw", "n = 2, k: (p :k; 1)", "*a, k: 1", "*", "*a, &b", "n = 3, &b", "a, b, c"],
      "Hash" => ["", "d", "d = (p :d; 3)", "d = 3, capacity: 1", "**kw", "d = nil, **kw", "*a", "*a, **kw", "*a, &b", "capacity: (p :c; 2)", "*"],
      "String" => ["", "s", "s = +\"ab\"", "s = \"x\", encoding: \"UTF-8\"", "*a", "*a, **kw", "s = (p :s; \"q\"), **kw", "*"],
      "Range" => ["a, b", "a = 1, b = (p :b; a + 2)", "a, b = 5", "a, b, e = true"]
    }.freeze
    CALLS = {
      "Array" => ["", "2", "2, 0", "[4, 5]", "(p :arg; 1)", "1, 2, 3", "2, k: 1", "k: 1", "**h", "2, **h", "*l", "*l, 7", "-1", "2, &f"],
      "Hash" => ["", "5", "(p :arg; 5)", "capacity: 2", "5, capacity: (p :cap; 2)", "foo: 1", "5, foo: 1, bar: 2", "**h", "5, **h", "capacity: 1, **h", "1, 2", "*l", "&g"],
      "String" => ["", "\"ab\"", "+\"cd\"", "\"ab\", encoding: \"BINARY\"", "capacity: 10", "\"a\", \"b\"", "foo: 1", "\"z\", **h"],
      "Range" => ["1, 4", "1", "", "2, 6, true", "3, (p :arg; 4)"]
    }.freeze
    BODIES = ["super", "super", "super", "super", "p :before; super; p :after", "nil", "x = super; p :done", "p block_given?; super", "super()", "super if $on"].freeze

    def initialize(rng) = @rng = rng

    def source
      @modules = 0
      k = CALLS.keys.sample(random: @rng)
      parts = ["$on = true", "h = #{["{}", "{ capacity: 3 }", "{ zed: 1 }", "{ encoding: \"BINARY\" }"].sample(random: @rng)}", "l = #{["[]", "[2]", "[2, 0]"].sample(random: @rng)}", "f = proc { |i| i + 1 }", "g = proc { |hh, x| x }"]
      parts << "def made(h, l) = #{shown(k, no_blocks(k))}" if (made = chance(0.5))
      parts << use(k) if chance(0.4)
      @rng.rand(1..3).times do
        parts << change(k)
        @rng.rand(1..2).times { parts << use(k) }
        parts << tried("made(h, l)") if made
      end
      "#{parts.join("\n")}\n"
    end

    private

    def chance(x) = @rng.rand < x
    def pick(xs) = xs.sample(random: @rng)
    def no_blocks(k) = pick(CALLS[k].grep_v(/&/))
    def shown(k, args) = "(x = #{k}.new#{"(#{args})" unless args.empty?}; [x, x.class, #{k == "Hash" ? "x[:none]" : k == "String" ? "x.encoding.to_s" : "x.size"}])"
    def tried(e) = "begin\n  p(#{e})\nrescue ArgumentError, TypeError => e\n  p e.class, e.message\nend"
    def use(k) = tried(shown(k, pick(CALLS[k])))

    def initializer(k)
      ps = pick(PARAMETERS[k])
      body = pick(BODIES)
      body = "super(#{pick(["2", "2, 0", "[7]"])})" if k == "Array" && chance(0.15)
      body = "p :own" if ps == "*"
      body = "super" if k == "Range"
      "def initialize#{"(#{ps})" unless ps.empty?}\n    #{body}\n  end"
    end

    def change(k)
      return "class #{k}\n  #{initializer(k).gsub(/x = super; |\bsuper\b(?!\().*/, "p :own")}\nend" if k != "Range" && chance(0.25)

      m = "M#{@modules += 1}"
      "module #{m}\n  #{initializer(k)}\nend\n#{pick(["#{k}.prepend(#{m})", "class #{k}\n  prepend #{m}\nend"])}"
    end
  end
end
