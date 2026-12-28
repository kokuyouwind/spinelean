# frozen_string_literal: true

# harness/core_reopen_check.rb が使う、ランダムなプログラムの作り方の続き（docs/decisions/2026-12-28-core-reopen-rest.md）。
module CoreReopenProgram
  # prepend・フック・MatchData の `==`・捕まえない例外の message・`instance_variable_get`・定義の前の `==`・`to_enum`・private にした演算子
  class Rest < Forms
    def source = "#{send(pick(%i[prepends hooks equals reports slots early enums privates shown]))}\n"

    private

    def lines(*xs) = xs.flatten.compact.join("\n")

    PREPENDED = { "Array" => [["size", "3 + super"], ["first", "[:f, super()]"], ["push", "super(*a).reverse"], ["join", "\"<\#{super}>\""], ["sum", "7"], ["+", "super(a[0].reverse)"], ["empty?", "!super"]],
                  "String" => [["upcase", "super + \"!\""], ["size", "super * 2"], ["+", "super(a[0].to_s)"], ["reverse", "\"r\""], ["==", "super || a[0] == :s"], ["to_s", "super"]],
                  "Integer" => [["succ", "super + 10"], ["+", "super(*a) - 1"], ["to_s", "\"n\" + super"], ["zero?", "super ? 1 : 2"]], "Hash" => [["size", "super + 1"], ["key?", "!super"], ["fetch", "[super]"]],
                  "Symbol" => [["to_s", "super + \"y\""], ["size", "0"]], "NilClass" => [["to_a", "[super, 1]"], ["to_s", "\"nil\""], ["nil?", "super"]] }.freeze
    BINARY = %w[+ == key? push fetch].freeze
    CALLED = { "Array" => ["[1, 2].M", "xs.M", "[].M", "[xs].flatten.M"], "String" => ["\"ab\".M", "s.M", "(s + \"z\").M"], "Integer" => ["3.M", "xs.size.M", "0.M"], "Hash" => ["{ a: 1 }.M", "{}.M"], "Symbol" => [":q.M", "s.to_sym.M"],
               "NilClass" => ["nil.M", "xs[9].M"] }.freeze
    PASSED = { "+" => { "Array" => "([5, 6])", "String" => "(\"cd\")", "Integer" => "(4)" }, "==" => { "String" => "(\"ab\")" }, "key?" => { "Hash" => "(:a)" }, "push" => { "Array" => "(7)" }, "fetch" => { "Hash" => "(:a)" } }.freeze

    def prepended_def(name, body) = BINARY.include?(name) ? "def #{name}(*a) = #{body.sub(/\bsuper\b(?!\()/, "super(*a)")}" : "def #{name}() = #{body}"

    def called(k, name)
      args = PASSED.dig(name, k).to_s
      tried(name.match?(/\A\W/) ? pick(CALLED[k]).sub(".M", " #{name} #{args}") : pick(CALLED[k]).sub("M", name + args))
    end

    # `prepend M` のいろいろな書き方と、その前後の呼び出し
    def prepends
      k = pick(PREPENDED.keys)
      ms = PREPENDED[k].sample(@rng.rand(1..3), random: @rng)
      defs = ms.map { |n, b| "  #{prepended_def(n, b)}" }
      way = @rng.rand(5)
      mod = "module Loud\n#{defs.join("\n")}\nend"
      put = case way
            when 0, 1 then [mod, "#{k}.prepend(Loud)"]
            when 2 then [mod, "class #{k}\n  prepend Loud\nend"]
            when 3 then ["#{k}.prepend(Module.new do\n#{defs.join("\n")}\nend)"]
            else [mod, "class #{k}\n  prepend Loud\n  def more = #{ms[0][0].match?(/\A[a-z]\w*[?]?\z/) && !BINARY.include?(ms[0][0]) ? ms[0][0] : "7"}\nend"]
            end
      calls = Array.new(@rng.rand(2..4)) { called(k, pick(ms)[0]) }
      own = "class Own\n  def #{ms[0][0]}(*a) = :own\nend\np Own.new.#{ms[0][0]}(1)" if chance(0.3)
      lines("xs = [3, 1]", "s = \"ab\"", (called(k, ms[0][0]) if chance(0.3)), put, own, calls, (called(k, "more") if way == 4))
    end

    # モジュールのフックから、組み込みのクラスを変える
    def hooks
      k = pick(%w[Array String Integer])
      names = %i[one two three].sample(@rng.rand(1..3), random: @rng)
      way = pick(["base.class_eval { NAMES.each { |n| define_method(n) { [n, self] } } }", "base.class_eval do\n      def one = [1, self]\n      def two = [2, size]\n    end",
                  "base.send(:define_method, :one) { [self, 1] }", "base.instance_exec { alias_method :one, :to_s }", "base.class_eval { private :to_s }"])
      way = way.sub("NAMES", names.inspect)
      calls = Array.new(3) { tried("#{pick({ "Array" => ["[1, 2]", "[]"], "String" => ["\"ab\""], "Integer" => ["3", "-1"] }[k])}.#{pick([*names, :to_s, :zero])}") }
      lines("module Hooked\n  def zero = 0\n  def self.included(base)\n    #{way}\n  end\nend", pick(["#{k}.include(Hooked)", "class #{k}\n  include Hooked\nend", "#{k}.send(:include, Hooked)"]), calls)
    end

    EQUALS = ["o == 1", "o.is_a?(MatchData) || o == :s", "(puts \"eq\"; o == \"a\")", "o.nil? ? nil : 5", "false", "size == o"].freeze
    OPERANDS = ["m", "m2", "1", "2", "1.0", ":s", "\"a\"", "nil", "[1]", "[m]", "vs[0]", "vs[1]", "Integer", "MatchData", "f"].freeze

    # MatchData の `==`・`===`・`<=>` と、それを中で呼ぶ `!=`・`===`・case
    def equals
      ds = [pick([%w[==], %w[===], %w[== ===], %w[== <=>]])].flatten.map { |n| "  def #{n}(o) = #{n == "<=>" ? "0" : pick(EQUALS)}" }
      uses = Array.new(@rng.rand(2..5)) do
        a, b, c = some(OPERANDS, 3)
        pick(["p(#{a} == #{b})", "p(#{a} != #{b})", "p(#{a} === #{b})", "p(case #{a} when #{b} then 1 when #{c} then 2 else 3 end)", "x = case #{a}\n    when #{b}, #{c} then :hit\n    end\np x",
              "p([1, m, :s].map { |v| case v when #{a} then 1 else 0 end })", "p((#{a}) === (puts \"arg\"; #{b}))", "p(case (puts \"s\"; #{a}) when #{b} then case #{c} when m then :in else :out end end)", "puts(if #{a} != #{b} then 1 else 2 end)"])
      end
      opened = "class MatchData\n#{ds.join("\n")}\nend"
      late = chance(0.15)
      lines("class Foo; def ==(o) = (puts \"foo\"; o == 1); end", (opened unless late), "m = \"ab\".match(/a/)", "m2 = \"xy\".match(/y/)", "f = Foo.new", "vs = [m, 2]", ([uses.shift, opened] if late), uses)
    end

    MESSAGES = ["\"key=\#{key.inspect}\"", "\"r \#{receiver.inspect} \#{cause.inspect}\"", "\"c=\#{cause.inspect}\"", "\"k \#{self.class}\"", "\"n=\#{name.inspect}\"", "\"plain\"", "(puts \"seen\"; \"m\")", "nil", "begin; \"k\#{key}\"; rescue => e; \"none \#{e.message}\"; end"].freeze
    FAILS = ["{ b: 1 }.fetch(:a)", "[1].fetch(9)", "raise K", "raise K, \"x\"", "raise ArgumentError, \"y\"", "1 / 0", "Integer(\"zz\")", "nil + 1"].freeze

    # 捕まえない例外の表示で呼ばれる message
    def reports
      k = pick(%w[KeyError IndexError ZeroDivisionError ArgumentError StandardError])
      failing = -> { pick(FAILS).sub("K", k) }
      last = chance(0.4) ? "begin\n  #{failing.()}\nrescue => e\n  #{failing.()}\nend" : failing.()
      lines("class #{k}\n  def message = #{pick(MESSAGES)}\nend", (tried(failing.()) if chance(0.5)), "puts \"before\"", last)
    end

    ASKED = ["V.tag", "V.tag = X", "V.tagged?", "V.instance_variables", "V.instance_variable_get(:@tag)", "V.instance_variable_get(:@none)", "V.instance_variable_set(:@tag, X)", "V.instance_variable_defined?(:@tag)", "V.up", "V.both"].freeze

    # 組み込みの値のインスタンス変数と、それを名前で読み書きする呼び出し
    def slots
      ks = %w[Array Hash].sample(@rng.rand(1..2), random: @rng)
      body = "  def tag = @tag\n  def tag=(v)\n    @tag = v\n  end\n  def tagged? = defined?(@tag)\n  def up = (@n ||= 0; @n += 1)\n  def both(a = @tag, b = size) = [a, b]\n"
      ints = "class Integer\n  def tag = @tag\nend\np 3.tag" if chance(0.3)
      vs = ["a", "h", "o", "a.dup", "a.reverse"]
      lines(ks.map { |k| "class #{k}\n#{body}end" }, ints, "class Own; attr_accessor :tag; def initialize = @z = 1; end", "a = [1, 2]", "h = { k: 1 }", "o = Own.new",
            Array.new(@rng.rand(3..6)) { tried(pick(ASKED).sub("V", pick(vs)).sub("X", pick(["nil", "5", ":q", "[a.size]"]))) })
    end

    # 定義より前と後の `==`・`&x`・`===`
    def early
      if chance(0.5)
        k = pick(%w[Object NilClass Symbol])
        a, b = some(["nil", "x", ":s", "3", "v"], 2)
        lines("class V; def ==(o) = o.nil?; end", "v = V.new", "x = nil", "p(#{a} == #{b})", ("p([1, 2].map { |i| i == 2 })" if chance(0.4)), "class #{k}\n  def ==(o) = :eq\nend", "p(#{b} == #{a})", ("p(x.nil?)" if chance(0.5)), ("p [#{a}].include?(#{b})" if chance(0.3)))
      else
        k = pick(["module Kernel", "class Array", "class V"])
        v = pick(["V.new", "[2]", "nil", ":to_s"])
        lines("class V; end", tried("[2].map(&#{v})"), "#{k}\n  def to_proc = proc { |x| [x, 8] }\nend", tried("[2].map(&#{pick([v, "V.new", "[1]"])})"))
      end
    end

    WALKS = { "Array" => ["each { |x| yield x }", "yield first\n    yield last", "each { |x| yield x if x.odd? }", "select { |x| yield x }"], "Range" => ["each { |x| yield x * 2 }", "yield first\n    yield last\n    self"], "Integer" => ["times { |i| yield i }", "yield self\n    yield succ"],
              "Symbol" => ["to_s.each_char { |c| yield c }"], "NilClass" => ["yield 1"] }.freeze
    WALKED = { "Array" => "[3, 4, 5]", "Range" => "(1..3)", "Integer" => "3", "Symbol" => ":ab", "NilClass" => "nil" }.freeze

    # 開き直したクラスの中の `to_enum`
    def enums
      k = pick(WALKS.keys)
      v = WALKED[k]
      lines("class #{k}\n  def walk\n    return #{pick(%w[to_enum enum_for])}(:walk) unless block_given?\n    #{pick(WALKS[k])}\n  end\nend", "p #{v}.walk.to_a", (tried("#{v}.walk { |x| p x }") if chance(0.5)),
            some(["e = V.walk\np e.next, e.next", "p V.walk.map { |x| [x] }", "p V.walk.with_index.to_a", "p V.walk.class", "V.walk.each { |x| p x }", "p V.walk.first(1)", "p V.walk.include?(1)"], 2).map { _1.sub("V", v) })
    end

    # private にした組み込みの演算子とメソッド
    def privates
      k, n, use = pick([["String", "*", "\"ab\" * 2"], ["Array", "+", "[1] + [2]"], ["Integer", "-", "3 - 1"], ["String", "upcase", "\"ab\".upcase"], ["Array", "first", "[1].first"], ["Hash", "size", "{ a: 1 }.size"], ["Array", "==", "[1] == [1]"]])
      lines("class #{k}\n  private :#{n}\nend", "def go\n  \"r:\#{#{use}}\"\nrescue NoMethodError => e\n  #{pick(["e.name", "e.message", "[e.class, e.name]"])}\nend", "p go", tried(use), tried(pick(["\"q\" + \"r\"", "[2, 3].last", "4 + 4"])))
    end

    # 文字列でない値を返す inspect と、`==`・`<=>` を持つ真偽値
    def shown
      if chance(0.5)
        k, body = pick([["Array", "size"], ["NilClass", "[1, nil.to_a]"], ["Array", ":sym"], ["Symbol", "nil"], ["Hash", "keys"], ["Integer", "\"i\""]])
        lines("class #{k}\n  def inspect = #{body}\nend", some(["p [1, nil]", "p nil", "p :a", "p({ a: [1] })", "p 5", "p [[], {}]", "puts [1].inspect.class", "puts \"\#{[1]}\""], 3))
      else
        k = pick(%w[TrueClass FalseClass NilClass])
        v = { "TrueClass" => "true", "FalseClass" => "false", "NilClass" => "nil" }[k]
        lines("class #{k}\n  def <=>(o) = 42\n  def ==(o) = :eq\n  def to_s = \"yes\"\nend", "def flag(n) = n > 1", some(["p(#{v} <=> #{v})", "p(#{v} == 1)", "p(flag(2) == flag(3))", "puts #{v}.to_s", "p(#{v} != 1)", "puts \"\#{#{v}}\"", "p(1 == #{v})", "p([#{v}] == [1])", "p(flag(0) <=> 3)"], 4))
      end
    end
  end
end
