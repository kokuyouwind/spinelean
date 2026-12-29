# frozen_string_literal: true

# クラスの本体とメソッドの定義の残りの形（Struct・Data のクラスの別名・main の `def self.f`・1つのオブジェクトの `def o.f` と写し・super を使う
# メソッドの別名・クラスの関数の可視性・見えない変換のメソッド・モジュールの本体で動く文）の、ランダムな差分テスト
# （docs/decisions/2026-12-29-definition-rest.md）。
#
#   $CRUBY harness/definition_rest_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class DefinitionRestCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, FrozenError => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY

  def initialize(rng) = @rng = rng

  def source
    HEAD + pick([method(:records), method(:records), method(:mains), method(:mains), method(:objects), method(:objects), method(:aliases), method(:singles), method(:singles), method(:conversions), method(:bodies), method(:sends)]).call
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &)
  def some(xs, n) = times(n) { pick(xs) }
  def lines(xs) = xs.join("\n")

  # --- Struct・Data のクラスの別名 ---

  def records
    data = chance(0.35)
    make = data ? "Data.define(:x, :y)" : pick(["Struct.new(:x, :y)", "Struct.new(:x, :y)", "Struct.new(:x, :y, keyword_init: true)", "Struct.new(:x, :y) { def sum = x }"])
    head = pick(["Row = #{make}\n", "Row = #{make}\n", "class Row < #{make}\nend\n"])
    inside = some(["alias saved []", "alias saved []", "alias made new", "alias_method :kept, :[]", "def [](*a) = saved(*a)", "def build(v) = new(v, v)", "private :[]", "public :saved", "def one = self[1, 2]", "alias again saved"], 1 + @rng.rand(3)).uniq
    uses = ["Row.saved(1, 2)", "Row.saved(1)", "Row.made(3, 4)", "Row.kept(5, 6)", "Row[7, 8]", "Row.new(1, 2)", "Row.build(9)", "Row.one", "Row.again(1, 2)", "Row.saved(1, 2, 3)", "Row.new(x: 1, y: 2)", "Row.saved(1, 2).x", "Row[1, 2].inspect", "Row.saved(1, 2).y",
            "Row.saved(1, 2).to_a", "\"\#{Row.saved(1, 2)}\"", "Row.saved(1, 2).class", "Row.new([1], nil)", "Row.saved(1, 2).x + 1"]
    rare = ["Row.saved(*[1, 2])", "[Row][0].saved(1, 2)", "Row.saved(1, 2).then { |r| r.x = 5; r }", "Row.respond_to?(:saved)", "Row.name", "Row[1, 2] == Row.saved(1, 2)", "Row.saved(1, 2, 3)"]
    uses -= ["Row.saved(1, 2, 3)"]
    uses.reject! { |u| u.include?("x: 1") } unless make.include?("keyword_init")
    uses.reject! { |u| u.match?(/\((?:1|9)\)/) } if data
    names = inside.join(" ") + " [] new"
    uses.select! { |u| !(m = u[/Row\.(\w+)/, 1]) || names.include?(m) }
    <<~RUBY
      #{head}class << Row
        #{inside.join("\n  ")}
      end
      #{lines(times(5) { "try { #{pick(chance(0.03) ? rare : uses)} }" })}
      #{"class << Row\n  alias late #{pick(%w[[] new saved])}\nend\ntry { Row.late(1, 2) }" if chance(0.2)}
      #{again(names) if chance(0.5)}
    RUBY
  end

  # もう1度開いて、可視性を変えるか、同じ別名を付け直す（同じ中身の別名なら、CRuby は可視性も変えない）
  def again(names)
    m = names[/saved|kept|made/] || "saved"
    steps = times(2) { some(["private :#{m}", "public :#{m}", "protected :#{m}", "alias #{m} []", "alias_method :#{m}, :[]", "alias #{m} new", "private :[]", "public :[]"], 2).join("\n  ") }
    steps << "alias new []" if chance(0.1)
    steps.map { |x| "class << Row\n  #{x}\nend\ntry { Row.#{m}(1, 2) }\ntry { Row.send(:#{m}, 3, 4) }" }.join("\n")
  end

  # --- main の def self.f ---

  def mains
    n = 0
    defs = ["def k = :obj#{n += 1}", "def self.k = :main#{n += 1}", "def self.k(x = 3) = [:arg, x]", "def self.go = k", "def self.w(x = k) = [x, self.k]", "def j(n = 0) = [:j, n]", "def self.j(n) = n <= 0 ? 0 : 1 + j(n - 1)", "class << self\n  def k = :sc\nend", "def self.y1 = yield(k)"]
    uses = ["p k", "p self.k", "try { go }", "try { w }", "try { w(5) }", "p A.new.run", "[1].each { p k }", "try { j(2) }", "try { y1 { |v| [v, k] } }", "p A.new.again(k)", "f = -> { k }\np f.call", "p k if k", "p [k, *[k]]", "x = k\np x", "while k do p k; break end"]
    body = ["def k = :first"] + times(8) { chance(0.4) ? pick(defs) : pick(uses) }
    body << "def seen = k\ntry { seen }" if chance(0.1)
    body << "def hold = self\ntry { hold.k }" if chance(0.05)
    <<~RUBY
      class A
        def run = k
        def again(v) = [v, k]
      end
      #{lines(body)}
    RUBY
  end

  # --- 1つのオブジェクトのメソッド ---

  def objects
    state = chance(0.4)
    pre = chance(0.3)
    uses = ["o.tag", "q.tag", "o.other(1)", "o.extra", "q.extra", "o.class", "q.class", "[o, q].map { |v| v.tag }", "o.is_a?(K)", "o.call_tag", "q.call_tag", "K.new.class", "[o, q, 1].map(&:class)", "o.respond_to?(:extra)", "q.respond_to?(:extra)", "o.equal?(q)", "o.class == q.class", "v0(o)", "v0(1)"]
    copy = pick(["q = o.dup", "q = o.clone", "q = K.new", "q = o", "q = o.dup"])
    adds = ["def o.tag = \"single\"", "def o.extra = [:extra, tag]", "def (o).other(x) = [x, x]", "def o.tag = super() + \"!\"", "def o.call_tag = tag * 2"]
    seq = [copy, *some(adds, 2)].shuffle(random: @rng)
    <<~RUBY
      #{"module Pre\n  def tag = \"pre-\" + super\nend\n" if pre}class Up
        def tag = "up"
        def other(x) = x
      end
      class K < Up
        #{"prepend Pre" if pre}
        #{"def initialize = @n = 1\n  def n = @n" if state}
        def tag = "k"
        def call_tag = tag
      end
      def v0(x) = #{pick(["x.is_a?(K) ? x.tag : 0", "x.class", "x.to_s.size > 0"])}
      #{"p K.new.class\n" if chance(0.4)}o = K.new
      #{lines(seq)}
      #{lines(times(5) { "try { #{pick(uses)} }" })}
    RUBY
  end

  # --- super を使うメソッドの別名 ---

  def aliases
    body = pick(["\"P \#{x} / \#{super}\"", "super(x + 1)", "super.upcase", "[super, __method__]", "(@n = (@n || 0) + 1; \"\#{@n} \#{super}\")", "block_given? ? yield(super) : super"])
    <<~RUBY
      class Base
        def add(x) = "base \#{x}"
        def push(x) = "base push \#{x}"
      end
      #{"module Mix\n  def add(x) = \"mix \" + super\nend\n" if (mix = chance(0.3))}class Par < Base
        #{"include Mix" if mix}
        def add(x) = #{body}
        #{pick(["alias push add", "alias_method :push, :add", "alias more add\n  alias push more"])}
        #{"def add(x) = \"again \#{x}\"" if chance(0.5)}
      end
      class Kid < Par
        #{pick(["def add(x) = \"kid \#{x}\"", "def push(x) = [super]", "def add(x) = super + \"?\"", ""])}
      end
      #{lines(times(5) { "try { #{pick(%w[Par Kid Kid Base])}.new.#{pick(%w[push add])}(#{@rng.rand(4)})#{" { |v| [v] }" if chance(0.2)} }" })}
    RUBY
  end

  # --- クラスの関数の可視性と K.send(:f) ---

  def singles
    marks = ["private_class_method :f", "public_class_method :f", "class << self\n    protected :f\n  end", "class << self\n    private :g\n  end", "class << self\n    protected\n    def h = [:h, name]\n  end", "class << self\n    private def h = :ph\n  end", "send(:private_class_method, :g)", "private_class_method :f, :g", "class << self\n  end"]
    uses = ["K.f", "K.g(1)", "K.h", "K.mine", "Sub.f", "Sub.mine", "K.send(:f)", "K.send(:g, 2)", "Sub.send(:h)", "[K, Other].map { |k| k.f }", "K.other(Sub)", "K.other(Other)", "Sub.sub_calls", "K.new.look", "Other.f", "K.public_send(:f)", *(["K.respond_to?(:f)", "K.respond_to?(:f, true)"] if chance(0.1)), "[K, Sub].each { |k| k.g(3) }"]
    <<~RUBY
      #{"def private_class_method(*n) = :top\n" if chance(0.08)}class K
        def self.f = :f
        def self.g(x) = [:g, x]
        #{lines(some(marks, 1 + @rng.rand(2)).uniq)}
        def self.mine = [f, #{pick(["self.f", "send(:f)", "g(0)", "send(:g, 1)"])}]
        def self.other(k) = k.f
        def look = self.class.f
      end
      class Sub < K
        #{pick(["def self.sub_calls = f", "def self.sub_calls = K.f", "def self.f = :sub", "public_class_method :f"])}
      end
      class Other
        def self.f = :other
        def f = 1
      end
      #{"K.private_class_method(:g)\n" if chance(0.3)}#{lines(times(6) { "try { #{pick(uses)} }" })}
    RUBY
  end

  # --- 見えない変換のメソッドと、モジュールの private ---

  def conversions
    hide = pick(["private", "protected", "private"])
    uses = ["\"a\" + a", "[0] + a", "(x, y = a; [x, y])", "opt(**a)", "[1, 2, 3][a]", "[1, 2].map(&a)", "String.try_convert(a)", "a.to_str", "a.to_ary", "[1, 2] == a", "\"s\" == a", "{} == a", "[[a]].flatten.size", "a.respond_to?(:to_str)", "Array(a)", "a.open_str", "[a].include?([1, 2])", "\"b\".start_with?(a)", "1 + a.send(:to_int)"]
    <<~RUBY
      def opt(**o) = o
      class A
        #{hide} def to_str = "a"
        #{"#{hide} def to_ary = [1, 2]" if chance(0.6)}
        #{"#{hide} def to_hash = { k: 1 }" if chance(0.5)}
        #{"#{hide} def to_int = 1" if chance(0.5)}
        #{"#{hide} def to_proc = ->(x) { x + 1 }" if chance(0.4)}
        #{"def ==(o) = :own_eq" if chance(0.15)}
        def open_str = to_str
      end
      a = A.new
      #{lines(times(5) { "try { #{pick(uses)} }" })}
    RUBY
  end

  # --- モジュールの本体 ---

  def bodies
    steps = ["@a = :a", "@b = [1]", *(["@a = make", "puts make"] if chance(0.2)), "private\n  def hid = :hid", "C = 3", "def self.late = [@a, @b]", "D = const_defined?(:C)", "def self.c? = const_defined?(:C)", "public\n  def pub = [hid, 1]", "def hid = :shown"]
    fun = chance(0.5)
    errno = chance(0.3)
    uses = %w[Tool.a Tool.late Use.new.f Use.new.hid Use.new.pub Tool.make2 Tool.c? Tool::C Tool::D]
    uses += ["Fun.two(4)", "Use.new.m", "Use.new.m"] if fun
    uses += ["Errno::OWN", "Errno::OWN"] if errno
    inside = some(steps, 3).uniq
    text = inside.join(" ")
    uses.reject! { |u| u.match?(/late|c\?|::C|::D|hid|pub|\.f\z/) && !text.include?(u[/\w+\??\z/] == "f" ? "pub" : u[/\w+\??\z/]) }
    <<~RUBY
      module Tool
        def self.make = :made
        #{lines(inside)}
        def self.a = @a
        def self.make2 = make
      end
      #{"module Fun\n  module_function\n  def two(x) = x * 2\nend" if fun}
      class Use
        include Tool
        #{"include Fun\n  def m = method(:_own).call(3)\n  def _own(x) = two(x)" if fun}
        #{"def f = pub" if text.include?("pub")}
      end
      #{"module Errno\n  OWN = 5\nend" if errno}
      #{lines(times(5) { "try { #{pick(uses)} }" })}
      #{"p Errno::ENOENT" if errno && chance(0.4)}
    RUBY
  end

  # --- トップレベルの同じ名前の def と、クラスの中での呼び出し ---

  def sends
    name = pick(%w[constants constants private_class_method public_class_method const_get name instance_methods])
    <<~RUBY
      def #{name}(*a) = [:top, *a]
      class S
        def self.f = 1
        def self.g = #{name}#{pick(["", "(:f)"])}
        def h = #{name}(2)
        X = 1
        #{pick(["private_class_method :f", "public_class_method :f", ""])}
      end
      #{lines(times(4) { "try { #{pick(["S.f", "S.g", "S.new.h", "#{name}(3)", "S.g.class"])} }" })}
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("definition-rest-check", opts, least: 6) { |rng| DefinitionRestCase.new(rng).source }
