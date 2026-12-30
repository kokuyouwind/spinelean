# frozen_string_literal: true

# クラス・モジュールの本体、可視性、自作の new、フックで、書き換えがやめる条件を狭めたところの、ランダムな差分テスト
# （docs/decisions/2026-12-30-class-body-stops.md）。
#
#   $CRUBY harness/class_stop_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class ClassStopCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, FrozenError => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY
  YES = ["ARGV.empty?", "ARGV.size < 100", "!ARGV.any?"].freeze
  NO = ["ARGV.any?", "ARGV.size > 100"].freeze
  KINDS = %i[case_equality mixed_names copied_init walks built_names own_new late_new errors struct_new struct_variables conversions hooks module_values
             constants extend_self begins late_defs forwards made_only hidden_errors].freeze

  def initialize(rng) = @rng = rng

  def source = HEAD + send(pick(KINDS))

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def some(xs, n) = xs.shuffle(random: @rng).take(n)
  def lines(xs) = xs.compact.join("\n")
  def indent(text, by = 2) = text.lines.map { " " * by + _1 }.join
  def tries(xs, n) = lines(some(xs, n).map { |x| "try { #{x} }" })
  def condition = chance(0.7) ? pick(YES) : pick(NO)
  def body(name, xs, up = nil) = "class #{name}#{" < #{up}" if up}\n#{indent(lines(xs))}\nend"

  # --- 可視性 ---

  # case・grep が呼ぶ private の `===` と、private の step
  def case_equality
    m = pick(%w[=== step])
    vis = pick(%w[private protected public])
    lines([body("Even", ["#{vis} def #{m}(o#{" = 1" if m == "step"}) = o.is_a?(Integer) && o.even?", ("def go(o) = #{m == "step" ? "step(o)" : "o"}" if chance(0.6)), ("def ==(o) = true" if chance(0.2))]),
           "class Two < Even#{"; def step(o = 2) = [o]" if chance(0.3)}; end", "e = [Even.new, Two.new][ARGV.size + #{@rng.rand(2)}]",
           tries(["case 4 when e then :yes else :no end", "case 3 when Two.new then :yes else :no end", "[1, 2, 4].grep(e)", "e.step", "e.step(2)", "Two.new.step(3)", "e.go(4)", "1.step(5, 2).to_a", "(1..7).step(3).to_a", "[1, 2].any?(e)"], 6)])
  end

  # Enumerable・Comparable に足した名前と、クラスの private の名前が同じ
  def mixed_names
    mod = pick(%w[Enumerable Comparable])
    needs = mod == "Enumerable" ? "def each; yield 1; yield 2; end" : "def <=>(o) = 0"
    lines(["module #{mod}\n  def tally_up = [:mod, self.class]\n  def other = 1\nend",
           body("Bag", [("include #{mod}" if chance(0.6)), needs, ("private" if chance(0.8)), "def tally_up = :bag", ("public" if chance(0.3)), "def other = 2"]),
           ("class Sub < Bag; #{pick(["public :tally_up", "def ask = tally_up", "include #{mod}", "def tally_up = super"])}; end" if chance(0.6)),
           "x = Bag.new", tries(["x.tally_up", "x.other", *("x.send(:tally_up)" if chance(0.2)), "[3].tally_up", "\"s\".tally_up", "4.tally_up", "x.respond_to?(:tally_up)", "x.public_send(:tally_up)"], 6)])
  end

  def copied_init
    lines([body("Box", ["attr_reader :v", "def initialize(v = #{@rng.rand(5)}, *r) = @v = [v, *r]", pick(["alias reset initialize", "alias_method :reset, :initialize"]), pick(["public :reset", "public", nil, "def again(x) = (reset(x); self)"]),
                        ("def initialize(v = 9) = @v = -v" if chance(0.3))]),
           ("class Lid < Box; #{pick(["def initialize = super(7)", "public :reset", "def wipe = reset(0)"])}; end" if chance(0.5)),
           "b = Box.new(1)", tries(["b.reset(2); b.v", "b.reset; b.v", "b.send(:reset, 3, 4); b.v", "b.respond_to?(:reset)", "Box.new.v", "b.again(5).v", "b.public_send(:reset, 1)", "b.initialize(3)"], 5)])
  end

  # `xs.map(&:hidden)`
  def walks
    vis = pick(%w[private protected])
    m = pick(%w[map collect sort_by group_by partition min_by max_by sum find select each])
    defs = ["def initialize(n) = @n = n", "def open = @n", vis, "def hidden = @n * 2"]
    lines([body("Item", defs), ("class Item; public; def hidden = @n * 3; end" if chance(0.2)), ("class Kid < Item; public :hidden; end" if chance(0.4)),
           "class Own; def hidden = 5; end", "xs = [Item.new(2), Item.new(1)]", "ys = [Own.new, #{pick(["Own.new", "Item.new(3)", "Item.allocate"])}]",
           tries(["xs.#{m}(&:hidden); :done", "ys.#{m}(&:hidden); :done", "xs.#{m}(&:open); :done", "ys.sum(&:hidden)", "[Own.new].map(&:hidden)", "xs.map(&:hidden).size", "[].map(&:hidden)", "xs.find(&:hidden).nil?"], 6)])
  end

  # `public_send("hid" + "den")`
  def built_names
    names = ["\"hid\" + \"den\"", "(\"hid\" + \"den\").to_sym", "\"hid\#{\"den\"}\"", ":hidden", "\"op\" + \"en\"", ":\"o\#{\"pen\"}\"", "\"no\" + \"ne\"", "(\"new\" + \"\")", "\"si\" + \"ze\""]
    lines([body("Door", ["def open(*a) = [:open, *a]", ("def self.new(*a) = [:made, super]" if chance(0.3)), pick(%w[private protected]), "def hidden(*a) = [:hidden, *a]"]),
           "d = Door.allocate", tries(names.flat_map { |n| ["d.public_send(#{n})", "d.send(#{n}, 1)", "Door.send(#{n}).class", "[1].public_send(#{n})"] }, 8)])
  end

  # --- 自作の new ---

  def own_new
    made = pick(["super", "super(*a)", "(x = allocate; x.set(3); x)", "[:made, *a]", "a.empty? ? super : a"])
    lines([body("Thing", ["attr_reader :v", ("def initialize(*a) = @v = a" if chance(0.6)), "def set(v) = (@v = v; self)", "def self.new(*a) = #{made}"]), "class Part < Thing; #{"def self.new(*a) = [super, :part]" if chance(0.4)}; end",
           "k = [Thing, Part][ARGV.size + #{@rng.rand(2)}]", "def show(x) = x.is_a?(Array) ? x.map { |y| show(y) } : x.respond_to?(:v) ? [x.class, x.v] : x",
           tries(["show(k.new)", "show(Thing.new(1))", "show(Part.new(1, 2))", *(["show(k.send(:new, 5))", "show(k.public_send(:new))"] if chance(0.2)), "show([Thing, Part].map { |c| c.new(0) })", *("k.respond_to?(:new)" if chance(0.2)), "show(Thing.allocate)", *("show([k, Array][0].new)" if chance(0.2))], 4)])
  end

  # 条件の中や、後で動く文の中の `def self.new`
  def late_new
    lines([body("Base", ["attr_reader :v", "def initialize(#{pick(["v = 0", "*v", "v = 0, w = 1"])}) = @v = v"]), "class Kid < Base; end",
           "def show(x) = x.is_a?(Base) ? [x.class, x.v] : x", tries(["show(Base.new)", "show(Kid.new(1))"], 2),
           pick(["class Base; def self.new(*a) = [:own, *a] if #{condition}; end", "def go\n  def Base.new(*a) = [:own, a.size]\nend\ngo", "class Kid; def self.new(*a) = super.then { |x| [x.v] } if #{condition}; end"]),
           tries(["show(Base.new)", "show(Kid.new)", "show(Base.new(4))", "show(Kid.new(5))", "show(Base.new(1, 2))", *("show(Kid.new { 1 })" if chance(0.1))], 5)])
  end

  def errors
    lines([body("Oops", [pick(["def self.new(*a) = super(\"made\")", "def self.allocate = raise(\"no\")", "def self.new(m = \"d\") = (x = super; x.tag = 1; x)"]), "attr_accessor :tag"], pick(%w[StandardError ArgumentError RuntimeError])), "class Sub < Oops; end",
           "def got\n  yield\nrescue Oops => e\n  [e.class, e.message, e.tag]\nend",
           tries(["got { raise Oops.new }", "got { raise Sub.new(\"x\") }", "got { raise Oops, \"y\" }", "got { raise Sub }", "Oops.new.message", "got { raise Oops.new(\"z\"), \"w\" }"], 4)])
  end

  # --- Struct ---

  def struct_new
    lines(["Pt = Struct.new(:x, :y#{", keyword_init: true" if chance(0.15)})", "class Pt\n  def self.new(*a)\n    #{pick(["o = allocate; o.x = a.size; o", "allocate", "o = allocate; o.y = a; o", "[allocate, a]", "a.empty? ? allocate : :given", "[:own, a]", "super"])}\n  end\n#{"  def initialize(a = 1) = super(a, 2)\n" if chance(0.2)}end",
           ("class Pt3 < Pt; end" if chance(0.2)),
           tries(["Pt.new", "Pt.new(1, 2)", "Pt.new.to_a", "Pt.new(1).is_a?(Pt)", "Pt.members", *(["Pt[3, 4]", "[Pt, 1][0].new", "Pt.allocate"] if chance(0.2))], 4)])
  end

  def struct_variables
    lines([body("Row", ["def initialize(*) = (super; @seen = #{pick(["1", "nil", "[]"])})", "def mark = (@a = 5; self)", ("def self.make = new(0, 0)" if chance(0.3)), pick(["def to_s = \"row \#{a}\"", "undef b", "def inspect = \"R\"", nil])], "Struct.new(:a, :b)"),
           "class Plain; def initialize = @p = 1; undef #{pick(%w[to_s inspect])}; end", "r = Row.new(1, #{pick(["2", "\"s\"", "nil"])})",
           tries(["r.instance_variables", "r.mark.instance_variables", "r.mark; [r.a, r.to_a]", "r.b", "r.display; puts; 1", "Plain.new.instance_variables", "r.instance_variable_get(:@a)", "\"\#{r}\"", "r"], 6)])
  end

  # 変換のメソッドを消す・取り消す
  def conversions
    m, use = pick([["to_str", "\"a\" + x"], ["to_ary", "a, b = x; [a.class, b]"], ["to_s", "\"\#{x}\".class"], ["to_proc", "[1].map(&x)"], ["to_a", "[*x].size"], ["to_int", "[5, 6][x]"], ["to_hash", "def kw(**o) = o; kw(**x)"]])
    value = { "to_str" => "\"up\"", "to_ary" => "[1, 2]", "to_s" => "\"s\"", "to_proc" => "proc { |v| v + 1 }", "to_a" => "[1, 2]", "to_int" => "1", "to_hash" => "{ z: 1 }" }[m]
    gone = pick(["remove_method :#{m}", "undef #{m}", "undef_method :#{m}"])
    lines([("class Up; def #{m} = #{value}; end" if (up = chance(0.7))), body("Low", ["def #{m} = #{value.sub("1", "0")}", "def plain = 1"], ("Up" if up)), "class Far; def go = plain; def plain = 3; end", "x = Low.new",
           tries([use, "x.plain", "Far.new.go"], 3), "class Low; #{gone}; end", (chance(0.7) ? tries([use, "x.plain", "x.#{m}.class", "x.respond_to?(:#{m})"], 3) : "puts :end")])
  end

  # --- フック・モジュール ---

  def hooks
    acts = ["def self.each\n  yield 3\n  yield 1\nend", "define_method(:kind) { return :shaped }", "define_method(:pair) { |x = 1| next [x] if x > 1; [x, x] }", "def early(x)\n  return :big if x > 2\n  :small\nend", "extend Enumerable"]
    outs = ["check = ->(x) { return x * 2 }\nputs check.call(4)", "f = lambda { |x| return x }\np f.call(1)", "puts base.name", ("return if base.name == \"B\"" if chance(0.3)), ("[1].each { |x| return if x > 1 }" if chance(0.3))].compact
    body = some(["base.class_eval do\n#{indent(lines(some(acts, 1 + @rng.rand(4))))}\nend", *some(outs, @rng.rand(3))], 3)
    lines(["module Mix\n  def self.included(base)\n#{indent(lines(body), 4)}\n  end\nend", "class A; include Mix; end", "class B#{" < A" if chance(0.3)}; #{"include Mix" if chance(0.6)}; end",
           tries(["A.to_a", "A.max", "B.sort", "A.new.kind", "A.new.pair", "A.new.pair(3)", "B.new.early(3)", "A.new.early(1)", "A.each { |x| p x }", "B.new.kind"], 6)])
  end

  def module_values
    asks = ["ks[0].new.hi", "ks[1].f", "ks[2].new.hi", "ks[ARGV.size].new.class", "ks.map(&:class)", "ks[1].nope", "ks[0].nope", "Adz.nope", "ks[1].new", "Tool.nope", "opt.method_defined?(:x)", "ks[0] == Tool", "[Tool, Shape].map(&:name)", "ks[1].name", "Tool == ks[1]",
            "Shape < Object", "Array.include?(Enumerable)", "Shape <=> 3", "opt.new"]
    lines(["module Tool; def self.f = :tool; #{"class In; end" if chance(0.4)}; end", "class Shape; def hi = :hi; end", "class #{pick(%w[Adz ToolBox])}; end",
           "class Opt; def method_defined?(n) = [:mine, n]; end", "ks = [Shape, Tool, String]", "opt = #{pick(["Opt.new", "Comparable", "Shape", "Tool"])}", tries(asks, 7).gsub("Adz", "Shape")])
  end

  def constants
    lines(["class K; NM = 7; #{"LATE = 1" if chance(0.4)}; end", "class L#{" < K" if chance(0.4)}; end", "module M; end", ("Top = 3" if chance(0.3)), "def read(k) = k::#{name = pick(%w[NM Nope LATE Top MAX])}", "def pass = yield",
           tries(["read(K)", "read(L)", "read(String)", "read(Integer)", "read(M)", "read(3)", "read(nil)", "read(\"s\")", "(pass { K })::Nope", "\"v=\#{read(L)}\"", "K::#{name}", "[1, 2].map { |x| x > 1 ? read(L) : x }"], 7)])
  end

  def extend_self
    defs = some(["def up(s) = s.upcase", "def both(s) = [up(s), size_of(s)]", "def size_of(s) = s.size", "def self.only = :only", "def glue(xs, sep = \", \") = xs.join(sep)"], 4)
    defs << "def up(s) = s.upcase" << "def size_of(s) = s.size"
    defs = defs.uniq
    defs.insert(@rng.rand(defs.size + 1), "extend self")
    defs.insert(@rng.rand(defs.size + 1), "private") if chance(0.2)
    lines(["module Text\n#{indent(lines(defs))}\nend", "class User\n  include Text\n  def show(s) = up(s)\n#{"  def up(s) = [super]\n" if chance(0.3)}end", "u = User.new",
           tries(["Text.up(\"ab\")", "Text.both(\"cd\")", "Text.only", "u.show(\"x\")", "u.up(\"y\")", "u.both(\"zz\")", "User.up(\"n\")", "Text.glue([1, 2])", "u.glue([1], \"-\")", "u.only", *(["u.respond_to?(:up)", "Text.respond_to?(:up)"] if chance(0.2))], 7)])
  end

  def begins
    c, made = pick([%w[Comparable 1], %w[Enumerable [2]], %w[Kernel 1], %w[Own Own.new], %w[String "s"]])
    word = %w[Own String].include?(c) ? "class" : "module"
    defs = ["def one = :one", "def two = [one, self.class]", "def three(x) = x", "attr_reader :four"]
    inner = "begin\n#{indent(lines(some(defs, 1 + @rng.rand(3))))}\nend"
    inner += pick([""] * 6 + [" while false", " if #{condition}"])
    inner = "begin def one = \"1\" end" if chance(0.2)
    lines(["#{word} #{c}\n  #{"private" if chance(0.2)}\n#{indent(inner)}\n#{"  def five = 5" if chance(0.5)}\nend", tries(["#{made}.one", "#{made}.two", "#{made}.three(2)", "#{made}.four", "#{made}.five"], 4)])
  end

  # --- まだ動いていないかもしれない def ---

  def late_defs
    single = chance(0.6) ? "self." : ""
    arg = pick(["", "(x)", "(*xs)"])
    at = single.empty? ? "A.new" : "A"
    kid = single.empty? ? "B.new" : "B"
    lines(["class A\n  def #{single}reg#{arg} = (@reg ||= []) if #{condition}\n  def #{single}use = reg#{arg.empty? ? "" : "(1)"}\nend", "class B < A\n  #{pick(["reg << 1", "def #{single}more = reg", "@reg = [2]", ""])}\nend",
           tries(["#{at}.reg", "#{kid}.reg", "#{at}.reg(1)", "#{kid}.use", "#{at}.use", "#{kid}.reg << 3; #{kid}.reg", "#{at}.reg()"], 5)])
  end

  def forwards
    lines(["def outer(*args)\n  def helper(...) = target(...)\n  def target(#{pick(["a, b", "*a", "a, b = 0", "a, k: 1"])}) = #{pick(["p(a)", "[a]", "block_given?"])}\n  [1].each { args = args.map { |x| x + 1 } }\n  args\nend",
           (tries(["helper(1)", "target(1, 2)", "helper"], 2) if chance(0.5)), "try { outer(#{pick(["1, 2", "", "3"])}) }", tries(["helper(3, 4)", "helper(5)", "helper(1, k: 2)", *("helper" if chance(0.1)), "helper(1, 2) { 3 }", *("target(1, 2, 3)" if chance(0.2))], 4)])
  end

  # クラスの値を、作るだけに使う lambda に渡す
  def made_only
    lines([pick(["S = Struct.new(:v)", "S = Struct.new(:v) do\n  def initialize(v = 4) = (super(v); @w = 1)\nend"]), "K = Struct.new(:v, keyword_init: true)", "D = Data.define(:v)", "class C; attr_reader :v; def initialize(v) = @v = v; end",
           "mk = ->(k) { #{pick(["k.new(2)", "k.new(v: 2)", "k.new", "[k.new(1), 1][0]", "k"])} }", tries(["mk.call(S).v", "mk.call(K).v", "mk.call(D).v", "mk.call(C).v", "mk.(S).to_a", "mk.call(K).class", "mk.call(S)", "mk[S].v"], 5)])
  end

  # 足したクラス（main・Random）の名前を、例外を受け取る変数と同じ名前の変数がある中で隠す
  def hidden_errors
    lines(["def walk(xs)\n  e = 0\n  s = 0\n  while e < xs.size\n    s += xs[e]\n    e += 1\n  end\n  s\nend", "class Empty; end", "def noisy = (puts \"ran\"; Empty.new)",
           "x = #{pick(["self", "Random.new(1)", "[2, 1].shuffle!(random: Random.new(1))", "Empty.new(self)", "Empty.new"]).sub("Empty.new(self)", "[self]")}",
           "begin\n  noisy.nope\nrescue NoMethodError => e\n  p e.receiver.class, e.message, e.class\nend",
           some(["p((noisy.gone rescue $!.class))", "p((x.gone rescue $!.class))", "p((Empty.new(1) rescue $!.message))", "p((nothing rescue $!.message))", "try { walk([1, 2]) }", "try { walk([1, nil]) }", "try { x.class }", "try { x.gone }"], 5).join("\n")])
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 400)
SemanticsCompare.run("class-stop-check", opts, least: 6) { |rng| ClassStopCase.new(rng).source }
