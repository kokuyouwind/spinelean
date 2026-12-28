# frozen_string_literal: true

# 定義の書き方の書き換えの、ランダムな差分テスト（docs/decisions/2026-12-24-dynamic-definitions.md）。
#
#   $CRUBY harness/definition_check.rb [--kind KIND] [--seed N] [--count N]
#
# dynamic: 条件・繰り返し・式・メソッドの中の def と class（source_rewrite_dynamic_defs.rb）、
# names: 組み込みのメソッドと同じ名前のトップレベルの def、前に開いた本体や上のクラスのメソッドの alias（source_rewrite_top_names.rb）、
#        グローバル変数の alias（source_rewrite_global_alias.rb）、クラスの外からの `def C.f`・`class << C`（source_rewrite_forms.rb）、
# records: Struct・Data で作ったクラスの `def self.f`（source_rewrite_record_class.rb）、
# objects: `def o.f`（source_rewrite_forms.rb）、トップレベルの self（source_rewrite_main_self.rb）、`undef ==` など（source_rewrite_method_table.rb）。
# forms: 代入のメソッドの `o.x += 1`（source_rewrite.rb の OperandPass）、大文字の名前の def（source_rewrite_capital_names.rb）、
#        クラス自身の new（source_rewrite_own_new.rb）、組み込みと同じ名前のトップレベルの def と、演算子（docs/decisions/2026-12-27-definition-forms.md）。
# aliases: `alias << add` と、名前を計算して演算子を送る形（source_rewrite_operators.rb）、`alias new build` と `allocate`（source_rewrite_alias_copies.rb・
#        source_rewrite_own_new.rb）、`public :f`（source_rewrite_plain_forms.rb）、条件の中の respond_to_missing? など（docs/decisions/2026-12-28-definition-names.md）。
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { kind: "dynamic", seed: 1, count: 300 }
OptionParser.new do |o|
  o.on("--kind KIND", %w[dynamic names records objects forms aliases]) { opts[:kind] = _1 }
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class RandomDefinitions
  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p
  def guard(body) = "begin\n#{body}\nrescue NoMethodError, NameError, ArgumentError => e\np e.class, e.message\nend"
end

class DynamicProgram < RandomDefinitions
  CONDITIONS = ["$n > 1", "$n.even?", "[1, 2].sum == 3", "$n == 0", "ARGV.empty?", "ARGV.size > 3"].freeze
  PARAMS = [["", ""], ["", ""], ["(a)", "a"], ["(a)", "a"], ["(b)", "b"], ["(a, b = 2)", "[a, b]"], ["(*a)", "a"]].freeze

  def source
    @count = 0
    # 名前ごとに、引数の数はだいたいそろえる
    @params = Hash.new { |h, k| h[k] = pick(PARAMS) }
    @classes = ["A"]
    @defined = []
    out = ["$n = 1"]
    out << "class A\n#{Array.new(@rng.rand(0..2)) { method }.join("\n")}\nend"
    if chance(0.6)
      @classes << "B"
      out << "class B < A\n#{Array.new(@rng.rand(0..2)) { chance(0.4) ? wrapped(method) : method }.join("\n")}\nend"
    end
    Array.new(@rng.rand(3..7)) { out << statement }
    "#{out.join("\n")}\n"
  end

  private

  def statement
    case @rng.rand(10)
    when 0..2 then use
    when 3 then "$n += 1"
    when 4, 5 then wrapped(chance(0.5) ? top : "class #{pick(@classes)}\n#{method}\nend")
    when 6 then "class #{pick(@classes)}\n#{chance(0.6) ? wrapped(method) : method}\nend"
    when 7
      n = @count += 1
      "def set#{n}\n#{top}\nend\n#{"set#{n}\n" if chance(0.7)}#{use}"
    when 8
      n = @count += 1
      "z#{n} = #{[-> { "[1, (#{one_class}; 0)]" }, -> { "(#{top}) if #{pick(CONDITIONS)}" }, -> { "-> { #{top} }.call" }][@rng.rand(3)].call}\np z#{n}"
    else fresh
    end
  end

  # 前に定義のない、条件の中のクラス
  def fresh
    name = "C#{@count += 1}"
    "if #{pick(CONDITIONS)}\nclass #{name}\ndef m = #{value}\n#{"def self.s = #{value}\n" if chance(0.3)}end\nend\n#{guard("p #{name}.new.m")}#{"\nclass #{name}\ndef m = #{value}\nend\np #{name}.new.m" if chance(0.4)}"
  end

  def one_class = "class #{pick(@classes)}; #{method}; end"

  def wrapped(body)
    c = pick(CONDITIONS)
    case @rng.rand(8)
    when 0, 1 then "if #{c}\n#{body}\nend"
    when 2 then "unless #{c}\n#{body}\nend"
    when 3 then body.include?("\n") ? "if #{c}\n#{body}\nelse\n$n += 1\nend" : "(#{body}) if #{c}"
    when 4 then "[1, 2].each { |i| #{body.gsub("\n", "; ")} if i == $n }"
    when 5 then "begin\n#{body}\nensure\n$n += 1\nend"
    when 6 then "case $n\nwhen 1 then #{body.gsub("\n", "; ")}\nelse 0\nend"
    else "begin\nraise \"x\" if #{c}\n#{body}\nrescue\n$n += 2\nend"
    end
  end

  def value = pick(["#{@count += 1}", ":v#{@count += 1}", "\"s#{@count += 1}\"", "[$n, #{@count += 1}]"])

  def definition(name, over: false)
    ps, v = @params[name]
    ps, v = pick(PARAMS) if chance(0.15)
    v = "nil" if v.empty?
    body = pick([value, "[#{v}, #{value}]", "(y = #{value}; [y, #{v}])"])
    body = "[super, #{value}]" if over
    @defined |= [name]
    "def #{name}#{ps} = #{body}"
  end

  def method = definition(pick(%w[m m k self.s]), over: chance(0.1))

  def top = definition(pick(%w[f f g]))

  def call(name) = "#{name}#{pick(["", "(1)", "(1)", "(1, 5)"])}"

  # 定義がどこかにある名前だけを呼ぶ（呼ぶところより後のことも、動かないこともある）
  def use
    return "p $n" if @defined.empty?

    name = pick(@defined)
    guard(case name
          when "f", "g" then "p #{call(name)}"
          when "self.s" then "p #{pick(@classes)}.#{call("s")}"
          else "p #{pick(@classes)}.new.#{call(name)}"
          end)
  end
end

class NamesProgram < RandomDefinitions
  NAMES = { "size" => "size(3)", "call" => "call(:a, 1)", "integer?" => "integer?(2)", "fail" => "fail(\"m\")", "puts" => "puts(4)", "loop" => "loop(5)", "succ" => "succ(6)", "open" => "open(\"f\")",
            "throw" => "throw(:t, 8)", "format" => "format(9)" }.freeze

  def source
    @count = 0
    tops = NAMES.keys.sample(@rng.rand(1..3), random: @rng)
    out = ["$a = 1", "$list = []"]
    out << "module M\ndef mix(a = 1) = [:mix, a]\n#{"def base = :module" if chance(0.4)}\nend"
    out << "class A\nLIMIT = 3\nattr_accessor :v\ndef initialize(v = 0) = @v = v\ndef base(a = 2, *r) = [:base, a, r, @v]\n#{"include M" if chance(0.5)}\nend"
    out << "class B < A\n#{"def base(a = 5) = [:sub, a]" if chance(0.4)}\nend"
    tops.each { |t| out << "def #{t}(*a) = [:#{%w[own mine top][@rng.rand(3)]}, a]" }
    out << "def through(x) = #{pick(tops.map { NAMES[_1] })}"
    Array.new(@rng.rand(3..7)) { out << statement(tops) }
    out << "p $a, $list"
    "#{out.join("\n")}\n"
  end

  private

  def statement(tops)
    n = @count += 1
    c = pick(%w[A B])
    case @rng.rand(9)
    when 0, 1 then "p(#{NAMES[pick(tops)]})"
    when 2 then "p through(1)"
    when 3 then "class #{c}\n#{pick(["alias al#{n} base", "alias_method :al#{n}, :base", "alias_method \"al#{n}\", \"v\"", "alias al#{n} v"])}\nend\np #{pick([c, "B"])}.new(7).al#{n}"
    when 4 then "class #{c}\ndef base(a = 0, b = 1) = [:again, a, b, v]\nend\np #{c}.new.base"
    when 5 then "$b#{n} = 5\nalias $c#{n} $b#{n}\n$c#{n} += #{n}\n$list << $b#{n} << \"\#{$c#{n}}\"\n$b#{n} = nil\np $c#{n}"
    when 6 then "def #{c}.f#{n}(a = #{n}) = [name, a, #{pick(["new.v", ":z"])}]\np #{pick([c, "B"])}.f#{n}"
    when 7 then "class << #{c}\ndef g#{n} = [self, #{n}]\n#{"alias h#{n} g#{n}\n" if chance(0.5)}end\np #{pick([c, "B"])}.g#{n}"
    else "o#{n} = #{c}.new(#{n})\ndef o#{n}.only(a) = [a, v]\np o#{n}.only(2), o#{n}.base"
    end
  end
end

class RecordsProgram < RandomDefinitions
  OPENS = ["P = Struct.new(:x, :y) do\nBODY\nend", "P = Data.define(:x, :y) do\nBODY\nend", "class P < Struct.new(:x, :y)\nBODY\nend", "P = Struct.new(:x, :y)\nclass P\nBODY\nend"].freeze

  def source
    @count = 0
    @names = %w[make pair both].first(@rng.rand(1..3))
    defs = @names.map { |m| single(m) }
    # 1つは外に書く
    outer = chance(0.4) ? defs.pop.sub("self.", "P.") : nil
    defs = ["class << self\n#{defs.join("\n").gsub("self.", "")}\nend"] if chance(0.2) && defs.none? { _1[/\A.*\n?/].count(".") > 1 || _1.scan("self").size > 1 }
    out = ["def helper(a) = [:helper, a]", "class Q\ndef make(a = 0, b = 0) = [:q, a, b]\ndef self.pair(a = 0, b = 0) = [:qs, a, b]\nend"]
    out << pick(OPENS).sub("BODY") { [*defs, "def twice = #{pick(["self.class.#{pick(@names)}(x, y)", "[x, x]", "P.#{pick(@names)}(y, x)"])}"].join("\n") }
    out << outer if outer
    out << "ks = [#{["P", *("Q" if chance(0.5))].join(", ")}]"
    Array.new(@rng.rand(3..6)) { out << guard(use) }
    "#{out.join("\n")}\n"
  end

  private

  def single(m)
    before = @names.take_while { _1 != m }
    body = pick(["new(a, b)", "self.new(b, a)", "[self, a]", "[name, b]", "helper(a)", "members", "[new(a, a), new(b, b)].map { |v| v.x }", "(t = new(a, b); t.x == a ? t : nil)", *before.map { "#{_1}(b, a)" }, *before.map { "self.#{_1}(a)" }])
    chance(0.3) ? "def self.#{m}(a = 1, b = 2)\n  # c\n  r = #{body}\n  r\nend" : "def self.#{m}(a = 1, b = 2) = #{body}"
  end

  def use
    m = pick(@names)
    as = pick(["", "(3)", "(3, 4)", "(5, 6, 7)"])
    n = @count += 1
    case @rng.rand(7)
    when 0, 1 then "p P.#{m}#{as}"
    when 2 then "k#{n} = #{pick(["P", "ks[0]", "P.new(1, 2).class"])}\np k#{n}.#{m}#{as}"
    when 3 then "ks.each { |k| p k.#{m}#{as} }"
    when 4 then "p P.new(#{n}, 9).twice"
    when 5 then "p Q.new.make(#{n}), Q.pair"
    else "p P.#{m}(1, 2) == P.#{m}(1, 2)"
    end
  end
end

class ObjectsProgram < RandomDefinitions
  def source
    @count = 0
    out = ["class A\nattr_accessor :v\ndef initialize(v = 0) = @v = v\ndef f(a = 1) = [:f, a, @v]\ndef kind = self.class\nend"]
    out << "class B < A\n#{pick(["", "undef f", "undef ==", "undef_method :to_s", "undef_method :<=>, :inspect", "def f(a = 2) = [:b, super]"])}\nend"
    out << "def me = self\ndef shown = \"<\#{self}>\""
    @objects = []
    Array.new(@rng.rand(5..9)) { out << statement }
    "#{out.join("\n")}\n"
  end

  private

  # `def o.f` のあるオブジェクトの NoMethodError は、メッセージに番地が出る
  def guard(body) = super.sub("p e.class, e.message", "p e.class\np e.message if e.is_a?(ArgumentError)")

  def statement
    return object if @objects.empty? || chance(0.2)

    o = pick(@objects)
    guard(case @rng.rand(12)
          when 0 then "p #{o}.f(3)#{", #{o}.only" if chance(0.3)}"
          when 1 then "p #{o}.only(4)"
          when 2 then "p #{o}.class, #{o}.kind"
          when 3 then "p #{o}.only(3, 4)"
          when 4 then "p #{o}.is_a?(A), A === #{o}, #{o}.class == A"
          when 5 then "p self, me.inspect, shown"
          when 6 then "p self.class, me.class, self == me, [self].size"
          when 7 then "p B.new(1) == B.new(1), [B.new] == [1]"
          when 8 then "p B.new(1) <=> 1"
          when 9 then "[#{o}, A.new(5), 1].each { |x| p x.class }"
          when 10 then "b = B.new(2)\np(b.respond_to?(:f), b.f)"
          else "case #{o}\nwhen B then p :b\nwhen A then p :a\nelse p 0\nend"
          end)
  end

  def object
    o = pick(["o#{@count += 1}", "O#{@count += 1}"])
    @objects << o
    k = pick(["A.new(#{@count})", "B.new", "Object.new"])
    "#{o} = #{k}\ndef #{o}.only(a) = #{pick(["[a, :only]", "[a, self.class]", "a + 1", "[self.nil?, a]"])}\n#{"def #{o}.f(a = 0) = #{pick(["[:own, a]", "[:own, super]"])}\n" if chance(0.4)}p #{o}.only(1)#{".class" if chance(0.5)}".sub(/^p .*only\(1\)$/, "\\0.nil?")
  end
end

# 代入のメソッドの `o.x += 1`、大文字の名前の def、クラス自身の new、組み込みと同じ名前のトップレベルの def、演算子と並べ替え
class FormsProgram < RandomDefinitions
  NAMES = %w[Make Integer Float B_c Two].freeze
  TOPS = %w[size call succ hash coerce fail].freeze

  def source
    @name = pick(NAMES)
    @top = pick(TOPS)
    @low = chance(0.5)
    @rescued = pick(["ArgumentError", "TypeError, ZeroDivisionError", "Boom", *("StandardError" if chance(0.3))])
    out = ["class Boom < StandardError; end", first, second]
    out << "def #{@top}(v = 1) = [:top, v]" if chance(0.7)
    out << "WORDS = [:#{@top}, :#{@name}, \"#{@top}\", :+]" if chance(0.4)
    out << "o = A.new(2)\nq = #{pick(["B", "A"])}.new(5)\nks = [A, B]\nxs = [o, q, 7]"
    Array.new(@rng.rand(4..7)) { out << statement }
    "#{out.join("\n")}\n"
  end

  private

  def first
    lines = ["def initialize(x = 0) = @x = x", "def x = @x", pick(["def x=(v)\n  @x = v\n  :ignored\nend", "def x=(v)\n  @x = v * 2\nend", "private def x=(v)\n  @x = v\nend", "attr_writer :x"])]
    lines << "def bump(n) = self.x #{pick(%w[+= -= *=])} n"
    lines << "def #{@name}(a = 1) = [:own, a, @x]"
    lines << "def go = #{pick([@name, "self.#{@name}", "[1, 2].map { |i| #{@name}(i) }.first"])}#{"(\"3\")" if chance(0.8)}".sub(/#{@name}\z/, "#{@name}()")
    lines << "def +(o) = A.new(@x + o.x)" if chance(0.4)
    lines << "def >(o) = @x > o.x" if chance(0.4)
    lines << "def <=>(o) = #{pick(["@x <=> o.x", "o.x.__send__(:<=>, @x)", "(o.is_a?(A) ? @x <=> o.x : nil)"])}" if chance(0.6)
    lines << "def self.new(x = 4) = #{pick(["super(x + 1)", "[:made, x]", "(t = super(x); t.bump(1); t)"])}" if @own = chance(0.3)
    "class A\n#{lines.join("\n")}\nend"
  end

  def second
    @single = chance(0.4)
    @conv = pick([@name, "Integer", "Float"])
    body = [*("def self.#{@name}(a = 0) = [:single, a]\ndef self.conv = #{@name}(\"4\")" if @single), "def conv = #{@conv}(\"3\")", *("def low = go" if @low)]
    "class B < A\n#{body.join("\n")}\nend"
  end

  def statement
    r = pick(%w[o q xs[0] A.new(3) o])
    guard(case @rng.rand(13)
          when 0, 1 then "p((#{r}.x #{pick(%w[+= *= -=])} #{pick(["2", "(o.x = 1)", "[3, 4].sum", "\"a\"", "(raise Boom)"])}))\np o.x, q.x"
          when 2 then "#{r}&.x += 1\np o.x"
          when 3 then "p #{r}.bump(#{@rng.rand(5)}), o.x"
          when 4 then "p #{r}.#{@name}(#{pick(["", "1", "\"9\""])}), #{r}.go"
          when 5 then "p B.new(1).conv"
          when 6 then @single ? "p B.conv, B.#{@name}(2)" : "p Float(\"3\")"
          when 7 then "p Integer(\"12\"), Float(\"1.5\")"
          when 8 then "p #{@top}(3), #{pick(["3.succ", "[1, 2].size", "\"ab\".size", "o.succ", "->(z) { z }.call(1)"])}"
          when 9 then "p #{pick(["[o, q].max.x", "[o, q].sort.map(&:x)", "[3, 1, 2].sort { |a, b| b <=> a }", "[o, q].max_by { |v| v.x }.x", "[o, q].sum(A.new(0)).x", "(o > q)", "(o + q).x"])}"
          when 10 then "p ks.map { |k| k.new(1).#{pick(%w[x class first])} }"
          when 11 then "p B.superclass, B.superclass.new(2).x"
          else "WORDS.each { |w| p w }"
          end)
  end

  def guard(body) = "begin\n#{body}\nrescue #{@rescued} => e\n  p e.class, e.message\nend"
end

class AliasesProgram < RandomDefinitions
  OPS = %w[<< + - * [] []= < > <=>].freeze

  # 1つのプログラムで試す形は1つか2つ。重ねるほど読めなくなる
  def source
    @kinds = %i[operators new names public].sample(chance(0.2) ? 2 : 1, random: @rng)
    @ops = on?(:operators) ? OPS.sample(2, random: @rng) : []
    @table = on?(:operators) && chance(0.6)
    out = ["$n = 1", first, second]
    out << top if on?(:public)
    out << "o = A.new(2)\nq = B.new(5)\nxs = [o, q#{", 7, \"s\", [1, 2]" if on?(:operators) && chance(0.4)}]"
    out << "names = #{pick(["%w[#{@ops.join(" ")}]", "[:#{@ops[0]}, :#{@ops[1]}]", "[\"#{@ops[0]}\", :x]"])}" if @table
    Array.new(@rng.rand(4..7)) { out << statement }
    "#{out.join("\n")}\n"
  end

  private

  def on?(kind) = @kinds.include?(kind)
  def parameters(op) = { "[]" => "(i)", "[]=" => "(i, v)" }.fetch(op, "(o)")
  def names(op) = { "[]" => "i", "[]=" => "[i, v]" }.fetch(op, "o")

  def top
    body = pick(["[:top, self.class]", "[:top, $n]", "(defined?(@x) ? @x : :none)"])
    pick(["def top(a = 1) = #{body}\npublic :top", "def top#{pick(["", "(*a)"])}\n#{body}\nend\n#{"p top\n" if chance(0.3)}public :top", "public\ndef top = #{body}", "public def top = #{body}", "def top = #{body}\npublic \"top\""])
  end

  # 演算子を、def か alias で定義する
  def operator(op, label)
    body = pick(["[:#{label}, @x, #{names(op)}]", "(@x += 1; [:#{label}, #{names(op)}])", *("super" if label == :b)])
    unless chance(0.6)
      return op == "[]=" ? "def #{op}#{parameters(op)}\n#{body}\nend" : "def #{op}#{parameters(op)} = #{body}"
    end

    m = "#{label}_#{%w[add put get cmp][OPS.index(op) % 4]}"
    more = "\ndef #{m}#{parameters(op)} = :later" if chance(0.2)
    "def #{m}#{parameters(op)} = #{body}\n#{pick(["alias #{op} #{m}", "alias_method :#{op}, :#{m}", "alias_method \"#{op}\", \"#{m}\""])}#{more}"
  end

  def first
    lines = ["def initialize(x = 0) = @x = x", "attr_accessor :x", "def inspect = \"\#{self.class}(\#{@x})\"", *@ops.map { |op| operator(op, :a) }]
    if on?(:new)
      body = pick(["o = allocate\no.send(:initialize, x + 1)\no", "[:built, x]", "t = allocate\nt.__send__(:initialize, *[x])\nt.x += 1\nt", "t = allocate\nt.send(:initialize)\n$n += 1\nt",
                   "o = allocate\no.send(:initialize, x + 1)\no\n#{pick(["rescue TypeError\n[:bad, o.class]", "ensure\np o.class"])}"])
      lines[0] = "def initialize(x = 0) = @x = x + 0" if chance(0.5)
      lines << "class << self\ndef build(x = 3)\n#{body}\nend\n#{pick(["alias new build", "alias_method :new, :build", "", ""])}\nend"
    end
    lines << conditional if on?(:names)
    "class A\n#{lines.join("\n")}\nend"
  end

  def conditional
    c = pick(["$n == 1", "$n > 1", "true"])
    pick(["if #{c}\ndef respond_to_missing?(m, p = false) = m == :zed\nend", "if #{c}\ndef extra = :one\nelse\ndef extra = :two\nend",
          "if #{c}\ndef initialize(x = 7) = @x = [x]\nend", "V = (def late = :late)", "def maker\ndef made = [:made, @x]\nend",
          "private(def hidden = 1)", "def extra = 1\nalias late extra\nif #{c}\ndef extra = 2\nend"])
  end

  def second
    lines = []
    lines << operator(pick(@ops), :b) if @ops.any? && chance(0.5)
    lines << "def self.new(*a) = #{pick(["super", "super(9)"])}" if on?(:new) && chance(0.3)
    lines << "def initialize(x = 1) = super(x * 2)" if chance(0.3)
    lines << pick(["alias late x", "def extra = [:b, @x]", "def extra = [:b, super]", "alias extra inspect"]) if on?(:names) && chance(0.5)
    "class B < A\n#{lines.join("\n")}\nend"
  end

  def use(r, op)
    v = pick(["1", "q", "nil", "(o.x += 1)", "\"a\""])
    case op
    when "[]" then "#{r}[#{v}]"
    when "[]=" then "(#{r}[#{v}] = 4)"
    else "(#{r} #{op} #{v})"
    end
  end

  def statement
    r = pick(%w[o q xs[0] xs[1] A.new(3) B.new(4)])
    case pick(@kinds)
    when :operators
      op = pick(@ops)
      args = op == "[]=" ? "0, 1" : "1"
      return "class A\n#{operator(op, :c)}\nend\np #{use(r, op)}" if chance(0.05)

      by_name = ["p #{r}.#{pick(%w[send __send__ public_send])}(names[#{@rng.rand(2)}], #{args})", "xs.each { |v| p((v.#{pick(%w[send public_send])}(names[0], #{args}) rescue $!.class)) }"] if @table
      guard(pick(["p(#{use(r, op)}, o.x)", "p(#{use(r, op)}, #{use("o", op)})", "p #{r}.__send__(:#{op}, #{args}), #{r}.public_send(\"#{op}\", #{args})", *by_name]))
    when :new then guard(pick(["p A.new(1), B.new(2)", "p [A, B].map { |k| k.new(6) }", "p A.build(2), B.build", "p A.new.class, $n", "p A.build.x, B.build(5).class", "p A.build(nil), B.build(:a).class"]))
    when :names then guard(pick(["p #{r}.respond_to?(:#{pick(%w[zed extra late made hidden])})", "p #{r}.#{pick(%w[extra late maker made hidden])}", "p xs.map { |v| v.#{pick(%w[extra late x])} }", "p(def later#{@rng.rand(3)} = 1)", "p B.new, A.new"]))
    else guard(pick(["p top", "p xs.map { |v| v.top }", "p nil.top, 3.top", "p A.top", "p #{r}.top", "p o.respond_to?(:top)", "p [1, \"s\", :a].map(&:top)"]))
    end
  end
end

make = { "aliases" => AliasesProgram, "dynamic" => DynamicProgram, "names" => NamesProgram, "records" => RecordsProgram, "objects" => ObjectsProgram, "forms" => FormsProgram }.fetch(opts[:kind])
rng = Random.new(opts[:seed])
compare_rewrites("definition-check（#{opts[:kind]}）", Array.new(opts[:count]) { make.new(rng).source }, "種 #{opts[:seed]}")
