# frozen_string_literal: true

# 組み込みのクラスの継承の書き換えのランダムな差分テスト（docs/decisions/2026-12-27-core-inheritance.md）。
#
#   $CRUBY harness/core_inheritance_check.rb [--seed N] [--count N] [--kind makers|shown|rescues|classes|evals]
#
# makers: 本体のある例外クラスの作り方と文面（source_rewrite_error_makers.rb・source_rewrite_error_shown.rb）、
# shown: 例外を作る場所（`class << self`・ブロック・無名クラス）と、文面を読む・書き換える場所の組み合わせ、
# rescues: rescue に書いた値・どこにもない定数・モジュール（source_rewrite_rescue_values.rb・source_rewrite_errors.rb）、
# classes: Array・Hash・String を継承したクラスの super・send・instance_eval（source_rewrite_core*.rb・source_rewrite_literal_sends.rb）、
# evals: instance_eval・instance_exec のブロックの中の名前・手続き・既定値と、継承したクラスの値でない受け手（source_rewrite_core_evals.rb）。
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
  CLAUSES = ["A", "B", "*LIST", "*list", "k", "k, B", "[A, B][1]", "named(0)", "named(1), IndexError", "Mark", "Nowhere", "Nowhere, A", "", "StandardError", "*[]", "@held", "Kernel.const_get(:B)", "5", "Exception", "[A,\n    B][1]"].freeze
  # 改行を消すと違う式になるもの
  LINES = ["(p \"x\ny\"; A)", "(p %w[a\n b]; k)", "(p 1\n   B)", "[A, # last\n   B][1]"].freeze

  def source
    out = ["module Mark; end", "class A < StandardError; end", "class B < A; include Mark; end", "class C < ArgumentError\n  #{pick(["include Mark", "def message = \"M\"", "def extra = 1"])}\nend", "class D < StandardError\n  include Mark\n  def initialize(m = \"d\") = super\n#{pick([*[""] * 9, "  def class = 5\n"])}end",
           "LIST = [#{some(%w[A C IndexError B], 2).join(", ")}]", "def named(i) = (p [:named, i]; [A, C][i])", "def boom(n)\n  case n\n#{some(RAISES, 5).each_with_index.map { |r, i| "  when #{i} then #{r}\n" }.join}  end\nend"]
    out << "@held = #{pick(%w[A D])}" << "k = #{pick(%w[A B C KeyError])}" << "list = [#{some(%w[A D KeyError C], 2).join(", ")}]"
    @rng.rand(2..3).times { out << guard(@rng.rand(5), 0) }
    "#{out.join("\n")}\n"
  end

  private

  def guard(n, depth)
    clauses = Array.new(@rng.rand(1..3)) do
      c = pick(chance(0.05) ? LINES : CLAUSES)
      ref = chance(0.6)
      "rescue#{" #{c}" unless c.empty?}#{" => e" if ref}\n  #{pick(["puts :in", ref ? "p e.message" : "p $!.class", ref ? "puts e.class" : "p :x", depth.zero? ? guard(@rng.rand(5), 1) : "p 0", "raise", "boom(#{@rng.rand(5)})"])}\n"
    end
    inner = "begin\n  p boom(#{n})\n#{clauses.join}#{"else\n  p :else\n" if chance(0.2)}#{"ensure\n  p :ensure\n" if chance(0.3)}end"
    depth.zero? ? "begin\n#{inner}\nrescue Exception => e2\n  p e2.class, e2.message\nend" : inner
  end
end

class ClassesProgram < InheritanceProgram
  KINDS = {
    "Array" => [["[3, 1, 2]", "[]", "[[1], 2]"], ["def [](*a) = super(*a)", "def [](i) = (p i; super)", "def push(*a, b) = super(*a, b)", "def push(*, b) = super", "def first(n = 1) = super(n)", "def second = self[1]", "def to_ary = self", "def to_a = [7]", "def initialize(x) = super(*x)", "def self.make = :made", "def zero? = empty?", "def index((a, b), c = nil) = [a, b, c]"],
                ["x[0]", "x[0, 2]", "x[0..1]", "x.push(7)", "x.push(7, 8)", "x.first", "x.first(2)", "x.second", "x.size", "x.sort", "x.zero?", "x.to_a", "x.index([1, 2])", "x + [1]", "[0] + x", "a, b = x; [a, b]"]],
    "Hash" => [["{ a: 1 }", "{}", "{ 1 => 2, 3 => [4] }"], ["def [](k) = super(k) || :none", "def [](*k) = super(*k)", "def fetch(k, d = 0) = super(k, d)", "def second = values[1]", "def to_hash = self", "def store(k, v) = super(k, [v])"],
               ["x[:a]", "x[:z]", "x.fetch(:q)", "x.fetch(:a, 5)", "x.second", "x.size", "x.keys", "x.store(:n, 1)", "x.to_h", "x.merge({ b: 2 })", "x.length"]],
    "String" => [["\"abc\"", "\"\"", "+\"xyz\""], ["def [](*a) = super(*a)", "def [](i) = (p i; super)", "def shout = upcase + \"!\"", "def to_str = self", "def to_ary = [1, 2]", "def initialize(x) = super(*x)", "def +(o) = super(o.to_s)", "def center(w, pad = \"*\") = super(w, pad)", "def size = super + 1"],
                 ["x[0]", "x[0, 2]", "x[0..1]", "x[-2..]", "x.shout", "x + 1", "x.center(7)", "x.size", "x.length", "x.upcase", "\"<\" + x", "x.to_s", "\"\#{x}\"", "x == \"abc\""]],
  }.freeze

  def source
    base = pick(KINDS.keys)
    values, defs, uses = KINDS[base]
    out = ["class Own < #{base}\n#{defs.sample(@rng.rand(1..3), random: @rng).uniq { _1[/def (\S+?)[ (]/, 1] }.map { "  #{_1}\n" }.join}end", *("class Sub < Own#{"\n  def second = :sub" if chance(0.5)}\nend" if sub = chance(0.3))]
    out << "x = #{sub && chance(0.6) ? "Sub" : "Own"}.new(#{pick(values)})"
    out << "y = x.dup" if chance(0.2)
    @rng.rand(3..6).times { out << tried(form(pick(uses))) }
    out << tried(pick(EXTRA)) if chance(0.4)
    "#{out.join("\n")}\n"
  end

  private

  EXTRA = ["[*x]", "[0, *x]", "[[1, x]].flatten.size", "[[1, x]].join(\"-\")", "(puts x; 0)", "Own.new(nil).size", "Own.new(1..2).size", "Own.send(:make)", "Own.send(:size)"].freeze

  # 呼び出しをそのまま書くか、send・instance_eval・instance_exec にする
  def form(use)
    m, as = use.match(/\Ax\.(\w+\??)(?:\((.*)\))?\z/)&.captures
    return use unless m

    pick([use, use, "x.send(#{[":#{m}", as].compact.join(", ")})", "x.public_send(#{["\"#{m}\"", as].compact.join(", ")})", "x.instance_eval { #{m}#{"(#{as})" if as} }", "x.instance_eval { [self.#{m}#{"(#{as})" if as}, size] }", "x.instance_exec(1) { |n| [n, #{m}#{"(#{as})" if as}] }"])
  end
end

# 例外クラスの本体と使い方を、MakersProgram より広い形から選ぶ
class ShownProgram < InheritanceProgram
  INITS = ["", "", "  def initialize(m = \"d\") = super\n", "  def initialize(m = \"d\", l = [1]) = (super(m); @l = l)\n", "  def initialize(m = nil) = (@l = m; super)\n", "  def initialize(m = \"d\") = super(block_given? ? yield(m) : m)\n", "  def initialize(m = \"d\", &b) = super(b ? b.call(m) : m)\n", "  def initialize(m = LOG) = super\n", "  def initialize(m = \"d\") = (super(m); LOG << m)\n"].freeze
  MEMBERS = ["  def self.new(m = \"n\") = super\n", "  def self.new(m = \"n\") = super(m)\n", "  def self.exception(m = \"x\") = super\n", "  class << self\n    def build(m) = new(m)\n  end\n",
             "  class << self\n    def build(m) = [name, message_of(m)]\n    def message_of(m) = m\n  end\n", "  class << self\n    def message = \"class message\"\n    def to_s = \"shown\"\n  end\n",
             "  private_class_method :new\n  def self.build(m) = new(m)\n", "  private_class_method :exception\n", "  def to_s = \"s:\#{@l}\"\n", "  def to_s = \"s:\#{super}\"\n", "  def to_s = \"a\\nb\"\n", "  def to_s(n = 0) = \"t\#{n}\"\n", "  def to_s = l.to_s\n",
             "  def message = \"m:\#{super}\"\n", "  def freeze = super\n", "  def self.name = \"KK\"\n", "  def self.wrap\n    yield\n  rescue ArgumentError\n    raise new(\"w\")\n  end\n", "  def go = raise(self)\n", "  def add(x) = @l << x\n", "  def frozen? = true\n", "  def set(v) = (@l = v; self)\n", "  include Touch\n", "  def shown = self.inspect\n"].freeze
  MADE = ["K.new(\"a\")", "K.new(\"a\\nb\")", "K.new", "K.new(s)", "K.new(M.new)", "K.new([s][0])", "K.new([s] + [1])", "K.new(+s)", "K.new(box.first)", "made(s)", "K.exception(\"b\")", "K.build(\"c\")", "[K][0].exception(\"d\")", "[K][0].new(\"e\")", "K.new(\"f\") { |x| x + \"!\" }", "K.new(\"g\").freeze", "J.new(\"h\")"].freeze
  USES = ["puts e", "puts e.message", "p e", "p e.inspect", "puts [e]", "$stdout.puts e", "STDOUT.puts e, 1", "$stdout.print e, \"\\n\"", "puts \"\#{e}\"", "puts e.to_s(3)", "puts e.to_s", "self.p e", "e.set(9)", "e.touch",
          "e.freeze", "p e.freeze.class", "p [e].map(&:frozen?)", "p [e].map(&:dup).map(&:message)", "p [e].map(&:message)", "p [e].map(&:exception).map(&:class)", "p e.frozen?", "p e.dup.message", "p e.exception.equal?(e)", "p e.message, e.message", "p e.message == e.to_s", "p K.name, K.to_s", "p K.message", "puts count(e)", "puts E.inspect", "E.touch", "puts E.message", "p [e].each", "p sprintf(\"%s\", e)", "e => Integer", "throw e", "p \"abc\".sub(\"b\") { e }", "p \"abc\".gsub(/b/, \"b\" => e)", "[e].freeze << 1", "p e.shown", "p({ e => 1 }.fetch(2) { |x| x })"].freeze
  # 渡した値を後で書き換えるもの
  CHANGES = ["s << \"c\"", "grow(s)", "s.send(:<<, \"d\")", "box.each { |x| x << \"z\" }", "s[0] += \"y\"", "s.append_as_bytes(\"b\")", "LOG << \"l\"", "e.add(3)", "e.l << 2", "e.instance_variable_set(:@l, 5)"].freeze
  RAISES = ["raise K", "raise K, \"r\"", "raise e", "raise e, \"again\"", "raise J, \"j\"", "raise [K][0], \"v\"", "raise K.build(\"w\")", "raise K, M.new", "K.wrap { raise ArgumentError, \"in\" }", "e.go"].freeze

  # いつも読まないか、対象外で止まる形。半分のプログラムでは使わない
  HARD = /&:(?:frozen|dup|exception)|equal\?|self\.p|freeze|frozen|K\.(?:name|to_s|message)|M\.new|made|box|\(s\)|\[s\]|\+s|self\.name|private_class_method|def message\b|def to_s = "shown|def to_s\(|Touch|def add/

  def source
    @hard = chance(0.5)
    out = ["module Touch\n  def touch = (@l = [:touched]; self)\nend", "class M\n  def to_s = #{pick([*["\"n\""] * 9, "\"n\#{$n += 1}\""])}\nend",
           "class K < StandardError\n#{pick(INITS)}#{allowed(MEMBERS).sample(pick([0, 1, 1, 2]), random: @rng).join}  attr_reader :l\nend", "J = #{pick(["Class.new(K)", "K", "K.new.class"])}"]
    out << "class J < Object\nend" if chance(0.05)
    out << "$n = 0" << "s = +\"ab\"" << "e = nil" << tried("e = #{pick(allowed(MADE))}; 0")
    @rng.rand(2..4).times { out << (chance(0.7) ? tried("(#{pick(@hard && chance(0.2) ? CHANGES : allowed(USES))}); 0") : raised) }
    text = out.join("\n")
    # 使うものだけを足す。書き換えるメソッドが1つでもあると、読まない
    out.insert(out.index("s = +\"ab\"") + 1, "box = [s]") if text.include?("box")
    out.insert(out.index("e = nil") + 2, "E = e || K.new(\"E\")") if text.match?(/\bE\./)
    out.insert(0, "LOG = +\"log\"") if text.include?("LOG")
    { "grow(" => "def grow(x) = x << \"g\"", "made(" => "def made(m) = K.new(m)", "count(" => "def count(x) = x" }.each { |use, d| out.insert(0, d) if text.include?(use) }
    "#{out.join("\n")}\n"
  end

  private

  def allowed(forms) = @hard ? forms : forms.grep_v(HARD)

  def raised
    inner = chance(0.4) ? "begin\n  raise \"first\"\nrescue\n  #{pick(allowed(RAISES))}\nend" : pick(allowed(RAISES))
    "begin\n#{inner}\nrescue => x\n  p x.class, x.message#{", x.cause.class" if chance(0.4)}\nend"
  end
end

# 自作の to_s を持つ例外を、いろいろな置き場所から、文字列にする操作へ渡す。1本に1つ
class TextsProgram < InheritanceProgram
  PLACES = { "K.new(\"x\")" => "", "E" => "E = K.new(\"x\")", "F" => "F, G = K.new(\"x\"), 1", "M::E" => "module M; E = K.new(\"x\"); end", "$g" => "$g = K.new(\"x\")", "count(K.new(\"x\"))" => "def count(v) = v",
             "b.name" => "class B\n  attr_accessor :name\nend\nb = B.new\nb.name = K.new(\"x\")", "s.size" => "S = Struct.new(:size)\ns = S.new(K.new(\"x\"))", "v" => "v = K.new(\"x\").itself", "[K.new(\"x\")]" => "", "{ 1 => K.new(\"x\") }" => "" }.freeze
  USES = ["puts V", "p V", "print V", "$stdout.puts(V)", "puts \"\#{V}\"", "puts V.to_s", "puts V.inspect", "puts V.message", "puts [V, 1].join(\"-\")", "puts [V].map(&:to_s)", "puts [V].map(&:inspect)", "puts \"%s\" % [V]", "puts \"%p\" % [V]",
          "puts format(\"%-5s\", V)", "puts sprintf(\"%s\", V)", "printf(\"%s\\n\", V)", "puts String(V)", "puts V.full_message(highlight: false)", "V => Integer", "case V; in 5 then 1; end", "throw V", "{ a: 1 }.fetch(V)", "[V].freeze << 1", "Integer(V)", "V + 1", "1 + V", "\"a\" + V",
          "[1, V].sort", "[1, V].max", "raise V", "(V..V).to_a", "p V == V", "a, b = [V, 2]\nputs a", "puts proc { |z| z.to_s }.call(V)", "puts [V].inspect", "puts Hash.new(V)[1]", "V.foo", "puts \"abc\".sub(\"b\", V.to_s)", "puts \"abc\".sub(\"b\") { V }", "puts \"abc\".gsub(/b/, \"b\" => V)",
          "puts [V].flat_map { _1.to_s }", "puts V.send(:to_s)", "p V.code", "V.code = 4\np V.code", "puts [[V]].map(&:join)", "puts [V].public_send(:join)", "puts \"abc\".public_send(:gsub, \"b\") { V }", "h = Hash.new { |_, k| V }\nputs \"abc\".gsub(/b/, h)",
          "puts 1, V", "print 1, V, \"\\n\"", "x = V\nputs x, $n, x, $n", "a = [1]\nputs a.join((a << V; \",\"))", "begin; raise \"first\"; rescue; raise V; end\nrescue => z\n  p z.cause.class"].freeze
  TEXTS = ["def to_s = \"own\"", "def to_s = \"own\#{@code}\"", "def to_s = \"own\" + super", "def show = self.inspect\n  def to_s = \"own\"", "def to_s = \"own\#{$n += 1}\"", "def to_s = raise(ArgumentError, \"no\")", ""].freeze

  def source
    v = pick(PLACES.keys)
    "$n = 0\nclass K < StandardError\n  attr_accessor :code\n  #{pick(TEXTS)}\nend\n#{PLACES[v]}\nbegin\n  #{pick(USES).gsub("V") { v }}\nrescue => z\n  puts z.class, z.message\nend\n"
  end
end

class EvalsProgram < InheritanceProgram
  BASES = { "Array" => ["[1, 2]", "[0] * i"], "Hash" => [""], "String" => ["\"ab\"", "\"x\" * i"] }.freeze
  TOPS = ["def sum = 100", "def first(n = 0) = [:top, n]", "def size = :top", "def select = :top", "def helper(n = 1) = [:helper, n]", "def who = self.class", "def test = 5"].freeze
  NAMES = ["size", "sum", "first(1)", "first", "length", "select", "own", "own(2)", "helper", "helper(3)", "who", "test", "nope", "self.size", "self.class", "[size, own]", "to_s.size", "empty?"].freeze
  OTHERS = %w[nil 5 Plain.new :sym].freeze

  def source
    base = pick(BASES.keys)
    out = ["class L < #{base}#{"\n  def own(n = 0) = [n, size]" if chance(0.7)}\nend", "class Plain; #{"def size = :plain; " if chance(0.4)}end"]
    out << pick(TOPS) if chance(0.4)
    made = chance(0.75) ? "L.new(#{pick(BASES[base])})" : pick(OTHERS)
    out << "kept = []" << "i = 0" << "while i < 2\n  x = #{made}\n  #{tried(form)}\n  i += 1\nend" << tried("kept.map(&:call)")
    "#{out.join("\n")}\n"
  end

  private

  def form
    a, b = some(NAMES, 2)
    pick([*["x.instance_eval { #{a} }", "x.instance_eval { [#{a}, #{b}] }", "x.instance_exec(i) { |n| [n, #{a}] }"] * 3, "x.instance_exec(i += 0) { #{a} }", "x.instance_exec((p :given)) { #{a} }", "kept << x.instance_eval { [1, 2].lazy.map { |n| [n, #{a}] } }.method(:first); 0", "x.instance_exec { |n = #{a}| n }", "x.instance_exec(7) { |m, n: #{a}| [m, n] }", "x.instance_exec { |n = self| n.class }",
          "kept << x.instance_eval { -> { #{a} } }; 0", "kept << x.instance_eval { proc { #{a} } }; 0", "kept << x.instance_eval { v = 1; -> { [v, #{a}] } }; 0", "x.instance_eval { [1, 2].map { |n| [n, #{a}] } }", "x.instance_eval { v = #{a}; [v, #{b}] }"])
  end
end

KINDS = { "makers" => MakersProgram, "shown" => ShownProgram, "texts" => TextsProgram, "evals" => EvalsProgram, "rescues" => RescuesProgram, "classes" => ClassesProgram }.freeze

opts = { seed: 1, count: 300, kind: "makers" }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--kind KIND", KINDS.keys) { opts[:kind] = _1 }
end.parse!

rng = Random.new(opts[:seed])
sources = Array.new(opts[:count]) { KINDS.fetch(opts[:kind]).new(rng).source }.select { Prism.parse(_1).success? }
compare_rewrites("core-inheritance-check（#{opts[:kind]}）", sources, "--seed #{opts[:seed]}")
