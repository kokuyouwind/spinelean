# frozen_string_literal: true

# 組み込みのクラスの開き直しと継承、変換・演算子で、書き換えがやめる条件を狭めたところの、ランダムな差分テスト
# （docs/decisions/2026-12-30-core-and-conversion-stops.md）。
#
#   $CRUBY harness/core_stop_check.rb [--seed N] [--count N] [--jobs N] [--kind NAME]

require_relative "semantics_compare"

class CoreStopCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, FrozenError, RuntimeError => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY
  YES = ["ARGV.empty?", "ARGV.size < 100"].freeze
  NO = ["ARGV.any?", "ARGV.size > 100"].freeze
  KINDS = %i[lists own_each arities splats equalities class_functions variables begins opened_in_method operator_writes number_operators unused_coerce comparing
             computed_send numeric_bases initializers block_conversions own_makers].freeze

  def initialize(rng, kind = nil) = (@rng = rng; @kind = kind)

  def source = HEAD + send(@kind || pick(KINDS))

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def some(xs, n) = xs.shuffle(random: @rng).take(n)
  def lines(xs) = xs.compact.join("\n")
  def indent(text, by = 2) = text.lines.map { " " * by + _1 }.join
  def tries(xs, n) = lines(some(xs, n).map { |x| "try { #{x} }" })
  def condition = pick(YES + NO)
  def body(name, xs, up = nil) = "class #{name}#{" < #{up}" if up}\n#{indent(lines(xs))}\nend"

  # --- メソッドの一覧 ---

  # 条件の中の def・メソッドの中の define_method・class_eval のブロックが、ほかのクラスの一覧を変えないか
  def lists
    changed = pick(["class Other\n  def late = 1 if #{condition}\nend", "class Other\n  def add = self.class.send(:define_method, :late) { 2 }\nend\nOther.new.add", "class Other; end\nOther.class_eval do\n  def late = 3\nend",
                    "class A\n  def late = 4 if #{condition}\nend", "module Mix\n  def late = 5 if #{condition}\nend\nclass Other; include Mix; end"])
    asks = ["method_defined?(:one)", "method_defined?(:late)", "instance_methods(false).sort", "private_method_defined?(:two)", "public_method_defined?(:two)"]
    before = chance(0.6)
    lines(["class Other; end", (changed if before),
           body("A", ["def one = 1", ("private" if chance(0.3)), "def two = 2", ("p #{pick(asks)}" if chance(0.6)), ("def three = 3 unless method_defined?(:#{pick(%w[one late nope])})" if chance(0.4))]),
           (changed unless before), "class B < A; end", tries([*asks.map { "A.#{_1}" }, "B.method_defined?(:one)", "A.new.one", "Other.method_defined?(:late)", "A.new.three"], 3)])
  end

  # ブロックを呼ばない・呼ぶ Array#each の定義し直しと、その中の定義
  def own_each
    each = pick(["def each = self", "def each; yield 1; self; end", "def each(&b) = b", "def each; end"])
    lines(["class Array\n  #{each}\nend", "class K\n  [:a, :b].each { |n| #{pick(["define_method(n) { n }", "attr_reader n", "p n"])} }\n  #{"p method_defined?(:a)" if chance(0.6)}\nend",
           tries(["[3].each { |x| p x }.class", "K.method_defined?(:a)", "K.new.a", "K.instance_methods(false)", "[1, 2].map { |x| x + 1 }", "[5].each { 6 }"], 3)])
  end

  # --- 組み込みに足したメソッドの引数 ---

  def arities
    k, v = pick([%w[String "ab"], %w[Integer 5], %w[Array [1,2]], %w[MatchData "a".match(/a/)]])
    op = pick(%w[& | << >> ^ % <= > ==])
    lines(["class #{k}\n  def #{op}(#{ps = pick(["o", "o, x = 1", "*r", "a, b", ""])}) = #{pick([":own", "[self.class, #{ps[/\A[a-z]/] || 1}]"])}\nend", tries(["#{v} #{op} 1", "#{v}.#{op}(2)", "#{v}.#{op}(1, 2)", "#{v}.#{op}()", "#{v}.#{op}(*[1])", "x = #{v}; x #{op} nil", "3.5.#{op}(1)"], 3)])
  end

  def splats
    k, v, sub = pick([%w[Array [1,2] L.new([3])], %w[String "ab" S.new("cd")]])
    name = pick(%w[pair to_a tail])
    lines(["class L < Array; end", "class S < String; end", "class #{k}\n  def #{name}(#{ps = pick(["*r", "a = 0, *r", "a, *r", "a, b", "a, k: 1"])}) = [#{ps[/\ba\b/] || "0"}, #{ps[/\br\b/] || "[]"}]\nend", "xs = #{pick(["[]", "[1]", "[1, 2]", "[1, {k: 2}]"])}",
           (body("Array", ["def go(*r) = #{name}(*r)", "def own = #{name}(1, *[2])"]) if chance(0.4)),
           tries(["#{v}.#{name}(*xs)", "#{v}.#{name}(1, *xs)", "#{sub}.#{name}(1, 2)", "#{sub}.#{name}(*xs)", "[7].go(1, 2)", "[8].own", "#{v}.#{name}(1)", "#{sub}.class", "#{v}.#{name}"], 4)])
  end

  # 組み込みの `==` を super で呼ぶ
  def equalities
    k, v, w = pick([%w[Integer 1 2], %w[String "a" "b"]])
    lines(["class #{k}\n  def ==(o) = #{pick(["o.is_a?(Symbol) ? true : super", "super(o)", "(puts \"eq\"; super)", "o == :z || super", "super || o.nil?"])}\nend", ("class #{k}; def <=>(o) = 0; end" if chance(0.15)), "x = #{pick([v, w])}",
           tries(["#{v} == #{v}", "#{v} == #{w}", "x == #{v}", "#{v} == :s", "#{v} == nil", "[#{v}, #{w}].include?(#{w})", "[#{v}].include?(:q)", "#{v} != #{w}", "#{v} == 1.0", "[#{v}] == [#{w}]", "x == \"1\"", "#{v}.eql?(#{v})", "[#{w}].index(x)"], 5)])
  end

  # --- クラスの関数 ---

  def class_functions
    k = pick(%w[String Array Hash Integer])
    op = pick(%w[=~ + << [] make make])
    call = op == "make" ? "#{k}.make(2)" : op == "[]" ? "#{k}[2]" : "#{k} #{op} 2"
    lines(["module Extra\n  def extra = [:extra, self.class]\nend", body(k, [("include Extra" if chance(0.5)), "def self.#{op}(x) = [:own, x]", ("def own = self.class.#{op == "make" ? "make(1)" : "name"}" if chance(0.4))]), "names = #{pick(["%i[a b]", "[:make]", "[\"+\"]", "{a: :make}"])}",
           tries([call, "names", "[1].extra", "\"s\".extra", "{a: 1}.extra", "3.extra", "names.size", "\"ab\" =~ /b/", "1 + 2", "[1] + [2]", "\"x\".own", "[1] << 2", "names.first.to_s"], 5)])
  end

  # 継承したクラスもあるときの、開いたクラスの @x
  def variables
    k, v = pick([%w[Array [1]], %w[String +"s"], %w[Hash {a:1}]])
    lines(["class Sub < #{k}\n  #{pick(["def mine = @tag", "attr_reader :other", "def set(x) = (@own = x; [@own, @tag])", ""])}\nend",
           "class #{k}\n  def tag=(x)\n    @tag = x\n  end\n  def tag = @tag\n  def bump = (@n ||= 0; @n += 1)\nend", "a = #{v}", "b = Sub.new", "c = #{pick(["a", "b", v, "Sub.new", "b.dup", "a.dup"])}", "c.tag = #{pick([5, ":t"])}",
           tries(["a.tag", "b.tag", "c.tag", "a.bump; a.bump", "b.bump", "b.set(1)", "b.mine", "[a, b, c].map(&:tag)", "c.class", "(a == b)", "b.tag = 9; b.tag", "a.freeze; a.tag = 1"], 6)])
  end

  # --- 本体の書き方 ---

  def begins
    tail = pick(["ensure\n  nil", "ensure\n  3", "ensure", "", "ensure\n  p :late", "rescue\n  1"])
    inner = "begin\n  def one = 1\n  def two = [one, self.class]\n#{tail}\nend"
    open = pick(["class Integer\n#{indent(inner)}\nend", "Integer.class_eval do\n#{indent(inner)}\nend", "class K\n#{indent(inner)}\nend", "class K; end\nK.class_eval do\n  p self\n#{indent(inner)}\nend"])
    lines([("class K; end" if chance(0.3)), open, (["p Integer.class_eval { 3 }", "x = String.class_eval { :v }; p x", "Hash.class_eval { nil }", "p Array.class_eval { [1] }", "p Hash.class_eval { self }"].then { |xs| pick(xs) } if chance(0.4)),
           tries([*(open.include?("Integer") ? ["3.one", "3.two", "2.3.one", "4.respond_to?(:one)"] : ["K.new.two", "K.new.one", "K.new.respond_to?(:two)", "K.new.three"]), "1 + 1"], 4)])
  end

  # `def m; Integer.class_eval do def twice…` は、m を呼ぶまで足さない
  def opened_in_method
    k, v = pick([%w[Integer 4], %w[String "ab"], %w[Array [1,2]]])
    own = pick(%w[twice size to_s])
    lines(["def open_it\n  #{k}.class_eval do\n    def #{own} = #{pick(["[self, :x]", ":own", "self * 2"])}\n  end\nend", (tries(["#{v}.twice", "#{v}.size"], 1) if chance(0.5)), ("open_it" if chance(0.8)),
           tries(["#{v}.twice", "#{v}.size", "#{v}.#{own}", "#{v}.respond_to?(:twice)", "open_it", "3.5.twice", "\"\#{#{v}}\""], 4)])
  end

  # --- 演算子 ---

  def operator_writes
    k, v, w = pick([%w[Integer 7 2], %w[Float 1.5 2.5], %w[String "a" "b"], %w[Array [1] [2]]])
    op = pick(k == "String" ? %w[+ * %] : k == "Array" ? %w[+ - & |] : %w[+ - * / ** %])
    lines(["class #{k}\n  def #{op}(o) = #{pick([":own", "[self, o]", "o", "self"])}\nend", "class Pt\n  attr_accessor :x\n  def initialize = @x = #{v}\n  def step = (@x #{op}= #{w}; @x)\n  def own = (self.x #{op}= #{w})\nend", "def key = (puts \"key\"; 0)", "def arr(a) = (puts \"arr\"; a)",
           "a = #{v}", "xs = [#{v}, #{w}]", "h = {k: #{v}}", "pt = Pt.new",
           some(["a #{op}= #{w}; p a", "p(a #{op}= #{w})", "arr(xs)[key] #{op}= #{w}; p xs", "h[:k] #{op}= #{w}; p h", "pt.x #{op}= #{w}; p pt.x", "p pt.own", "p Pt.new.step", "$g = #{v}; $g #{op}= #{w}; p $g", "try { a #{op}= (a = #{w}); a }", "b = nil; b &&= 1; p b", "b = #{v}; 2.times { b #{op}= #{w} }; p b",
                 "try { c = nil; c #{op}= #{w} }", "d = 9; d #{op}= 4; p d", "pt&.x #{op}= #{w}; p pt.x"], 6).join("\n")])
  end

  # 定義し直した数の演算子を、組み込みが中で呼ぶ形と、呼ばない形
  def number_operators
    k = pick(%w[Integer Float])
    op = pick(%w[+ - *])
    lines(["class #{k}\n  def #{op}(o) = #{pick(["42", ":own", "o"])}\nend", "class St\n  def step = :st\n  def initialize(x = 1) = @x = x\n#{"  def self.new = [5]\n" if chance(0.1)}end", "a = #{pick(%w[7 1.5])}", ("a = 6" if chance(0.4)), "r = [4, 5, 6]",
           tries(["a % 3", "7 % 2", "a #{op} 1", "2.5 #{op} 1", "St.new.step", "St.new(2).class", "r[1]", "r[a]", "r[0..1]", "Array.new(2)", "r.first(2)", "5[1, 2]", "\"abc\"[1]", "{a: 1}[:a]", *(["[1, 2].sum", "1.step(4, 2).to_a", "(1..6) % 2", "\"%d\" % 3"] if chance(0.2))], 5)])
  end

  # 値を捨てる new でしか使わないクラスの coerce
  def unused_coerce
    use = pick(["Idle.new", "Idle.new", "Idle.new", "x = Idle.new", "Idle", "p Idle.new.coerce(1)", ""])
    lines(["class Idle\n  def coerce(n) = [self, self]\n  def +(o) = #{pick([":own", "eval(\"1\")", "o"])}\n#{"  def initialize = p(1.0 + 1)\n" if chance(0.1)}end", use,
           tries(["[1, 2].sum", "[1, 2].sum(0.0)", "(1..3).sum { |x| x }", "3 + 4", "[3, 1].sort", *(["2 + x"] if use.start_with?("x")), "1.step(5, 2).to_a", "Idle.name", "4.divmod(3)"], 4)])
  end

  # --- 変換と比較 ---

  # to_str を持つ値と、`===`・Comparable の `==`
  def comparing
    lines([body("K", [("include Comparable" if chance(0.5)), "def to_str = \"a\"", ("def ===(o) = o == 3" if chance(0.7)), ("def <=>(o) = #{pick(%w[0 1 nil])}" if chance(0.6)), ("def ==(o) = true" if chance(0.1)), ("def to_int = 1" if chance(0.4))]), "k = K.new",
           ("class K\n  undef_method :to_str\nend" if chance(0.1)),
           tries(["\"xa\" + k", "[4, 5][k]", "k === 3", "\"a\" == k", "k == \"a\"", "[\"b\"].include?(k)", "case 3 when k then 1 else 2 end", "case k when K then 1 else 2 end", "k == k", "k < K.new", "k.clamp(k, k).equal?(k)", "\"ab\".start_with?(k)", "case k when \"a\" then 1 else 2 end", "[k].index(k)"], pick([2, 3]))])
  end

  # 自作の send と、計算した名前の send、クラスの `===`
  def computed_send
    lines([body("Ws", ["def send(data#{", *r" if chance(0.4)}) = [:sent, data]"]), body("Conf", ["attr_accessor :col", "def both(a, b = 0) = [a, b]"]), body("Any", ["def self.===(o) = #{pick(%w[false true])}", ("def send(x) = x" if chance(0.5))]),
           "def set(o, k, v) = o.send(\"\#{k}=\", v)", "objs = [Ws.new, Conf.new, Any.new]", "c = objs[ARGV.size + 1]", "m = ARGV[0] || #{pick(["\"col\"", ":col", "\"nope\"", "\"both\""])}",
           tries(["set(c, :col, 7)", "c.col", "objs[ARGV.size].send(m)", "c.send(m)", "objs[2].send(m)", "c.send(m, 1)", "case 1 when Any then :any else :no end", "Any === 3", "objs.map { |o| Any === o }", "objs[0].send(m, 1)", "c&.send(m)", "objs.map { |o| o.class.to_s }"], 6)])
  end

  # Numeric を継承したクラス
  def numeric_bases
    up = pick(%w[Numeric Numeric Object])
    lines(["module M\n  class Num < #{up}\n    def to_f = 2.0\n  end\nend", "class D < Numeric\n  def to_f = 4.0\n  def +(o) = [:plus, o]\nend",
           tries(["M::Num.superclass", "D.superclass", "D.ancestors.include?(Numeric)", "M::Num.ancestors.include?(Numeric)", "M::Num.new.is_a?(Numeric)", "D < Numeric", "Numeric === D.new", "Math.sqrt(D.new)", "Math.sqrt(M::Num.new)", "D.new + 1", "Numeric.name", *(["D.ancestors.include?(Comparable)", "Numeric"] if chance(0.2))], 4)])
  end

  # 開いた組み込みのクラスの initialize
  def initializers
    k = pick(%w[Array String Hash])
    lines([(k == "String" || chance(0.6) ? "class #{k}\n  def initialize(#{pick(["*", "*r", "a = 1", ""])})#{pick(["; end", " = nil", "; super(); end"])}\nend" : "module Def\n  def initialize(n = 2) = super\nend\n#{k}.prepend(Def)"),
           "class Sp\n  def to_a = [#{pick(["", "1", "1, 2", "\"x\""])}]\nend", "xs = [#{pick(["", "3", "\"q\"", "1, 2"])}]", "a = nil",
           tries(["#{k}.new", "#{k}.new(*xs)", "#{k}.new(*Sp.new)", "#{k}.new(2)", "a&.size", "a = #{k}.new; a&.size", "#{k}.new(*nil)", "(#{k}.new rescue nil)", "#{k}.new(*xs, *Sp.new)", "#{k}.new.size"], 4)])
  end

  def block_conversions
    conv = "def to_proc#{pick(["(*)", "(*r)", ""])}\n    #{pick(["p :converted", "xs = 1", "raise \"conv\"", "$list << 9"])}\n    proc { |x| [:called, x] }\n  end"
    lines(["$list = [2]", "class Conv\n  #{conv}\nend", "def many = (p :many; [1, 2, 3])", "def take(*xs, &b) = [xs, b&.call(5)]", "v = Conv.new",
           tries(["take(*many, &v)", "take(1, &v)", "take(*$list, &v)", "take(&Conv.new)", "[1, 2].map(&v)", "Array.new(*[1], &v)", "Array.new(*many, &v)", "take(*nil, &v)", "take(**{a: 1}, &v)"], 4)])
  end

  # Enumerator などの new の置き換え
  def own_makers
    k = pick(%w[Enumerator Enumerator Array Hash])
    lines(["class #{k}\n  def self.new#{pick(["", "(*r)"])}\n    a = [:mine]\n    yield a if block_given?\n    a\n  end\nend",
           tries(["#{k}.new { |y| y << 1 }", "#{k}.new { |y| y.<<(k: 1) }", "#{k}.new { |y| y.push(1, 2) }", "#{k}.new", "[1, 2].each_with_index.to_a", "[3, 4].each_slice(1).to_a", "Array.new(2)", "Hash.new(0)[1]", "[1].each.next"], 4)])
  end
end

kind = (i = ARGV.index("--kind")) && ARGV.slice!(i, 2)[1].to_sym
opts = SemanticsCompare.options(ARGV, seed: 1, count: 400)
SemanticsCompare.run("core-stop-check", opts, least: 6) { |rng| CoreStopCase.new(rng, kind).source }
