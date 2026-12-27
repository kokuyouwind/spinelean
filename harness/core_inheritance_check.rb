# frozen_string_literal: true

# 組み込みのクラスの継承の書き換えのランダムな差分テスト（docs/decisions/2026-12-27-core-inheritance.md）。
#
#   $CRUBY harness/core_inheritance_check.rb [--seed N] [--count N] [--kind makers|rescues|classes]
#
# makers: 本体のある例外クラスの作り方と文面（source_rewrite_error_makers.rb・source_rewrite_error_shown.rb）、
# rescues: rescue に書いた値・どこにもない定数・モジュール（source_rewrite_rescue_values.rb・source_rewrite_errors.rb）、
# classes: Array・Hash・String を継承したクラスの super・send・instance_eval（source_rewrite_core*.rb・source_rewrite_literal_sends.rb）。
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

class InheritanceProgram
  def initialize(rng) = @rng = rng

  private

  def chance(x) = @rng.rand < x
  def pick(xs) = xs.sample(random: @rng)
  def some(xs, n) = Array.new(n) { pick(xs) }
  def tried(call) = "begin; p((#{call})); rescue StandardError => e; puts e.class; puts e.message.sub(/0x\\h+/, \"\"); end"
end

class MakersProgram < InheritanceProgram
  BASES = %w[StandardError ArgumentError RuntimeError].freeze
  INITS = ["", "  def initialize(m = \"d\", n = 1) = (super(m); @n = n)\n", "  def initialize(*a)\n    @n = a.size\n    super(a.join(\"/\"))\n  end\n", "  def initialize(m = nil) = (@n = m; super)\n"].freeze
  NEWS = ["", "", "  def self.new(*a) = super(*a)\n", "  def self.new(m = \"q\") = super(\"\#{m}!\")\n", "  def self.exception(*a) = new(*a)\n", "  def self.exception(m = \"x\") = super(\"[\#{m}]\")\n", "  def self.new(m = 0)\n    p [:made, m]\n    super\n  end\n"].freeze
  SHOWN = ["", "", "  def message = \"m:\#{@n.inspect}\"\n", "  def to_s = \"s:\#{super}\"\n", "  def message = super + \"+\"\n", "  def to_s = \"t\"\n", "  def detail = [message, @n]\n"].freeze
  MADE = ["K.new(\"a\")", "K.new", "K.exception(\"b\")", "K.exception", "[K, L][0].new(\"c\")", "[L, K][1].exception(\"d\")", "pickup(1).new(\"e\")"].freeze
  RAISED = ["raise K, \"a\"", "raise K", "raise K.new(\"b\")", "raise [K, L][1], \"c\"", "raise pickup(0)", "raise pickup(1), \"d\"", "k = L; raise k, \"e\"", "fail K, \"f\"", "x = K.new(\"g\"); raise x", "x = K.new(\"g\"); raise x, \"h\"", "raise K.new(\"i\").exception(\"j\")", "raise K.new(\"k\"), \"l\"", "Integer(\"zz\")"].freeze
  USES = ["e.message", "e.to_s", "\"\#{e}\"", "e.inspect", "e.class", "e.class.name", "e.dup.message", "e.exception.message", "e.exception(\"y\").message", "e.exception(\"y\").class", "e.is_a?(K)", "K === e", "e.frozen?", "e.freeze.message", "[e].map(&:message)", "e.message.size", "[e.message, e.message]", "e.class.superclass"].freeze

  def source
    # 写しを作る形と cause・respond_to? は、一緒には読まない
    @uses = chance(0.2) ? USES.grep_v(/dup|exception|freeze/) + ["e.cause.class", "e.respond_to?(:detail)"] : USES
    out = [klass("K", pick(BASES)), klass("L", chance(0.5) ? "K" : pick(BASES)), *("module Space\n  class M < StandardError; end\nend" if space = chance(0.3)), "def pickup(i) = [K, L][i]"]
    @raised = space ? RAISED + ["raise(Space::M, \"n\")", "raise [Space::M][0]"] : RAISED
    @rng.rand(2..4).times { out << (chance(0.4) ? tried("e = #{pick(MADE)}; [#{some(@uses, 2).join(", ")}]") : caught) }
    out << "raise K, \"last\"" if chance(0.1)
    "#{out.join("\n")}\n"
  end

  private

  def klass(name, up) = "class #{name} < #{up}\n#{pick(INITS)}#{pick(NEWS)}#{pick(SHOWN)}  attr_reader :n\nend"
  def caught = "begin\n  #{pick(@raised)}\nrescue #{pick(["K", "L, K", "StandardError", "[K, L][1]", "*[L, K]"])} => e\n  p(#{some(@uses, 3).join(", ")})\nrescue => e\n  p e.class, e.message\nend"
end

class RescuesProgram < InheritanceProgram
  RAISES = ["raise A, \"a\"", "raise B, \"b\"", "raise C, \"c\"", "raise ArgumentError, \"r\"", "raise \"plain\"", "Integer(\"z\")", "[].fetch(3)", "nil.nope", "throw :none", "7", "Missing", "raise D"].freeze
  CLAUSES = ["A", "B", "*LIST", "*list", "k", "k, B", "[A, B][1]", "named(0)", "named(1), IndexError", "Mark", "Nowhere", "Nowhere, A", "", "StandardError", "*[]", "@held", "Kernel.const_get(:B)", "5", "Exception"].freeze

  def source
    out = ["module Mark; end", "class A < StandardError; end", "class B < A; include Mark; end", "class C < ArgumentError\n  #{pick(["include Mark", "def message = \"M\"", "def extra = 1"])}\nend", "class D < StandardError\n  include Mark\n  def initialize(m = \"d\") = super\nend",
           "LIST = [#{some(%w[A C IndexError B], 2).join(", ")}]", "def named(i) = (p [:named, i]; [A, C][i])", "def boom(n)\n  case n\n#{some(RAISES, 5).each_with_index.map { |r, i| "  when #{i} then #{r}\n" }.join}  end\nend"]
    out << "@held = #{pick(%w[A D])}" << "k = #{pick(%w[A B C KeyError])}" << "list = [#{some(%w[A D KeyError C], 2).join(", ")}]"
    @rng.rand(2..3).times { out << guard(@rng.rand(5), 0) }
    "#{out.join("\n")}\n"
  end

  private

  def guard(n, depth)
    clauses = Array.new(@rng.rand(1..3)) do
      c = pick(CLAUSES)
      ref = chance(0.6)
      "rescue#{" #{c}" unless c.empty?}#{" => e" if ref}\n  #{pick(["puts :in", ref ? "p e.message" : "p $!.class", ref ? "puts e.class" : "p :x", depth.zero? ? guard(@rng.rand(5), 1) : "p 0", "raise", "boom(#{@rng.rand(5)})"])}\n"
    end
    inner = "begin\n  p boom(#{n})\n#{clauses.join}#{"else\n  p :else\n" if chance(0.2)}#{"ensure\n  p :ensure\n" if chance(0.3)}end"
    depth.zero? ? "begin\n#{inner}\nrescue Exception => e2\n  p e2.class, e2.message\nend" : inner
  end
end

class ClassesProgram < InheritanceProgram
  KINDS = {
    "Array" => [["[3, 1, 2]", "[]", "[[1], 2]"], ["def [](*a) = super(*a)", "def [](i) = (p i; super)", "def push(*a, b) = super(*a, b)", "def push(*, b) = super", "def first(n = 1) = super(n)", "def second = self[1]", "def to_ary = self", "def zero? = empty?", "def index((a, b), c = nil) = [a, b, c]"],
                ["x[0]", "x[0, 2]", "x[0..1]", "x.push(7)", "x.push(7, 8)", "x.first", "x.first(2)", "x.second", "x.size", "x.sort", "x.zero?", "x.to_a", "x.index([1, 2])", "x + [1]", "[0] + x", "a, b = x; [a, b]"]],
    "Hash" => [["{ a: 1 }", "{}", "{ 1 => 2, 3 => [4] }"], ["def [](k) = super(k) || :none", "def [](*k) = super(*k)", "def fetch(k, d = 0) = super(k, d)", "def second = values[1]", "def to_hash = self", "def store(k, v) = super(k, [v])"],
               ["x[:a]", "x[:z]", "x.fetch(:q)", "x.fetch(:a, 5)", "x.second", "x.size", "x.keys", "x.store(:n, 1)", "x.to_h", "x.merge({ b: 2 })", "x.length"]],
    "String" => [["\"abc\"", "\"\"", "+\"xyz\""], ["def [](*a) = super(*a)", "def [](i) = (p i; super)", "def shout = upcase + \"!\"", "def to_str = self", "def +(o) = super(o.to_s)", "def center(w, pad = \"*\") = super(w, pad)", "def size = super + 1"],
                 ["x[0]", "x[0, 2]", "x[0..1]", "x[-2..]", "x.shout", "x + 1", "x.center(7)", "x.size", "x.length", "x.upcase", "\"<\" + x", "x.to_s", "\"\#{x}\"", "x == \"abc\""]],
  }.freeze

  def source
    base = pick(KINDS.keys)
    values, defs, uses = KINDS[base]
    out = ["class Own < #{base}\n#{defs.sample(@rng.rand(1..3), random: @rng).uniq { _1[/def (\S+?)[ (]/, 1] }.map { "  #{_1}\n" }.join}end", *("class Sub < Own#{"\n  def second = :sub" if chance(0.5)}\nend" if sub = chance(0.3))]
    out << "x = #{sub && chance(0.6) ? "Sub" : "Own"}.new(#{pick(values)})"
    out << "y = x.dup" if chance(0.2)
    @rng.rand(3..6).times { out << tried(form(pick(uses))) }
    "#{out.join("\n")}\n"
  end

  private

  # 呼び出しをそのまま書くか、send・instance_eval・instance_exec にする
  def form(use)
    m, as = use.match(/\Ax\.(\w+\??)(?:\((.*)\))?\z/)&.captures
    return use unless m

    pick([use, use, "x.send(#{[":#{m}", as].compact.join(", ")})", "x.public_send(#{["\"#{m}\"", as].compact.join(", ")})", "x.instance_eval { #{m}#{"(#{as})" if as} }", "x.instance_eval { [self.#{m}#{"(#{as})" if as}, size] }", "x.instance_exec(1) { |n| [n, #{m}#{"(#{as})" if as}] }"])
  end
end

KINDS = { "makers" => MakersProgram, "rescues" => RescuesProgram, "classes" => ClassesProgram }.freeze

opts = { seed: 1, count: 300, kind: "makers" }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--kind KIND", KINDS.keys) { opts[:kind] = _1 }
end.parse!

rng = Random.new(opts[:seed])
sources = Array.new(opts[:count]) { KINDS.fetch(opts[:kind]).new(rng).source }.select { Prism.parse(_1).success? }
compare_rewrites("core-inheritance-check（#{opts[:kind]}）", sources, "--seed #{opts[:seed]}")
