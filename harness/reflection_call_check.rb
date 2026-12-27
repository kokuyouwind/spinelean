# frozen_string_literal: true

# 名前やクラスを実行時に決める呼び出しの書き換えのランダムな差分テスト（docs/decisions/2026-12-27-reflection-calls.md）。
#
#   $CRUBY harness/reflection_call_check.rb [--seed N] [--count N] [--kind kinds|ivars|defineds|texts|lists|ids]
#
# kinds: 変数で渡すクラスの is_a?・instance_of?（source_rewrite_kinds.rb）、ivars: 名前や受け手が決まらない instance_variable_get など
# （source_rewrite_reflection.rb・source_rewrite_ivar_lists.rb）、defineds: `defined?`（source_rewrite_defined.rb）、
# texts: クラス自身の name・to_s・inspect（source_rewrite_class_texts.rb）、lists: 値にしたクラスへの method_defined? など
# （source_rewrite_lists.rb・source_rewrite_list_values.rb）、ids: object_id の比較（source_rewrite_object_ids.rb）。
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

class ReflectionProgram
  def initialize(rng) = @rng = rng

  def source = "#{lines.flatten.compact.join("\n")}\n"

  private

  def chance(x) = @rng.rand < x
  def pick(xs) = xs.sample(random: @rng)
  def some(xs, n) = Array.new(n) { pick(xs) }
  def few(xs, n) = xs.sample(n, random: @rng)
  def tried(call) = "begin; p((#{call})); rescue StandardError => e; puts e.class; puts e.message.gsub(/0x\\h+/, \"\"); end"
  def many(range) = Array.new(@rng.rand(range)) { yield }
end

class KindsProgram < ReflectionProgram
  VALUES = ["A.new", "B.new", "C.new", "S.new(1)", "1", "2.5", "2**70", "nil", "true", "\"s\"", ":y", "[1]", "{ a: 1 }", "(1..2)", "A", "M", "String", "/x/", "->(x) { x }", "Comparable", "ArgumentError.new(\"m\")", "Class", "Module", "3r", "\"ab\".match(/a/)"].freeze
  KINDS = ["A", "B", "C", "M", "N", "S", "Integer", "Float", "Numeric", "String", "Symbol", "Array", "Hash", "Range", "NilClass", "TrueClass", "Object", "Comparable", "Enumerable", "Kernel", "Class", "Module", "Regexp", "MatchData", "Proc", "StandardError", "Exception", "Struct", "BasicObject", "Rational"].freeze
  ODD = ["1", "nil", "\"A\"", ":A", "A.new", "[A]"].freeze
  EXTRA = ["class A; def to_s = \"a\"; end", "class C; def ==(o) = true; end", "class B; def is_a?(k) = :own; end", "class C; def class = A; end", "module N; def kind_of?(k) = 7; end", "class A; undef is_a?; end", "class B; undef_method :instance_of?; end", "class C; send(:undef_method, :is_a?); end"].freeze

  def lines
    ks = few(chance(0.7) ? KINDS - %w[Class Module Kernel Comparable Enumerable] : KINDS, @rng.rand(3..7)) + (chance(0.3) ? [pick(ODD)] : [])
    ["module M; end", "module N; end", "class A; #{pick(["", "include M", "include Comparable", "def ask(k) = is_a?(k)", "def ask(k) = instance_of?(k)"])}; end", "class B < A; #{pick(["", "include N"])}; end", "class C; include N; end", "S = Struct.new(:v)", (pick(EXTRA) if chance(0.15)),
     "def ask(x, k) = #{pick(["x.is_a?(k)", "x.kind_of?(k)", "x.instance_of?(k)", "k === x", "x.is_a?(k) || x.instance_of?(k)", "!x.is_a?(k)"])}",
     "vs = [#{few(chance(0.7) ? VALUES - %w[Class Module M Comparable] : VALUES, 6).join(", ")}]", (["#{pick(["class Mk < Module; end", "Mk = Class.new(Module)"])}", "vs[0] = Mk.new", "ks_made = vs[0]", tried("ask(1, ks_made)")] if chance(0.08)), "ks = [#{ks.join(", ")}]",
     "vs.each { |v| ks.each { |k| #{tried(pick(["ask(v, k)", "v.is_a?(k)", "v.instance_of?(k)", "[k].any? { |q| v.kind_of?(q) }", "v.is_a?(ks[0]) ? 1 : 2"]))} } }",
     many(1..3) { tried(pick(["vs[0].is_a?(#{pick(%w[Class Module Regexp MatchData Comparable A M])})", "vs[1].instance_of?(#{pick(%w[Class Module A M Comparable])})", "vs.select { |v| v.is_a?(ks[0]) }.size", "B.new.ask(ks[1])", "vs[3].class.is_a?(ks[2])"])) }]
  end
end

class IvarsProgram < ReflectionProgram
  NAMES = [":@a", ":@b", ":@zz", "\"@a\"", "\"@b\"", ":a", "\"\"", "\"@\"", "\"@1\"", "\"@a!\"", ":@@a", "nil", "3", "\"@\#{:b}\"", "\"@é\"", "\"@a\\n\""].freeze
  OBJECTS = ["A.new", "B.new(2)", "1", "nil", "\"s\"", "[1]", ":y", "2.5", "(1..2)", "A", "Object.new"].freeze

  def lines
    ["class A", "  #{pick(["", "attr_accessor :a"])}", "  def initialize(a = 1) = (@a = a#{"; @b = nil" if chance(0.4)})", "  def put(n, v) = instance_variable_set(n, v)", "  def take(n) = instance_variable_get(n)", "  def has(n) = #{pick(["instance_variable_defined?(n)", "self.instance_variable_defined?(n)"])}", "  def all = instance_variables", ("  def frozen? = (puts \"asked\"; false)" if chance(0.1)), ("  def respond_to?(*) = (puts \"asked\"; true)" if chance(0.04)), "end",
     "class B < A; def late = (@late = 1); end",
     "xs = [#{few(OBJECTS, 4).join(", ")}]", "ns = [#{few(NAMES, 4).join(", ")}]",
     # 組み込みの値に変数を入れる
     (pick(["xs.each { |x| begin; x.instance_eval { @a = 5 }; rescue FrozenError; puts :frozen; end }", "t = +\"t\"; def t.put = @b = 6; t.put; xs[0] = t", "module Put; def put_b = @b = 6; end; t = [1]; t.extend(Put); t.put_b; xs[0] = t"]) if chance(0.06)),
     "xs.each { |x| ns.each { |n| #{tried(pick(["x.instance_variable_get(n)", "x.instance_variable_defined?(n)", "[n].map { |m| x.instance_variable_get(m) }"]))} } }",
     "o = #{pick(%w[A.new B.new])}",
     many(3..6) { tried(pick(["o.put(ns[0], 5)", "o.put(:@c, [1])", "o.take(ns[1])", "o.has(ns[2])", "o.has(:@c)", "o.all.sort", "o.instance_variables.size", "o.instance_variable_set(ns[3], 6)", "o.instance_variable_set(\"@d\", o.take(:@a))", "xs[1].instance_variables", "xs[0].instance_variable_set(:@a, 9)", "o.freeze.put(:@a, 1)", "o.instance_variables.include?(:@c)", "[o.take(:@a), o.has(:@late)]"])) }]
  end
end

class DefinedsProgram < ReflectionProgram
  ASKED = ["@a", "@zz", "x", "x = 1", "puts", "nope", "nope(1)", "String", "Nope", "A", "A::K", "A::Z", "self", "nil", "true", "1 + 1", "x + 1", "x.nope", "x.size", "[1, x]", "[Nope]", "{ a: x }", "yield", "super", "$g", "$zz", "@@v", "@@w", "a.b", "f", "f(1)", "f(Nope)", "A.new", "A.new.f", "A.new.g", "A.make", "\"\#{x}\"", "/\#{x}/", "$~", "$1", "$&", "x && y", "not x", "(x; 1)", "__FILE__", "->(q) { q }", "g(k: 1)", "g(k: Nope)", "x.push(*[1])", "@a = 2", "o.instance_variable_get(:@a)", "Nope::X", "String.new", "private", "attr_reader", "::A", "::Nope", "ArgumentError", "x&.size", "x[0]", "x[Nope]"].freeze

  # `defined?` で尋ねる式。1つでも読めないと全体が読めないので、多くのプログラムでは、いつも読める形に絞る
  def asked(n) = some(@asked ||= chance(0.7) ? ASKED - ["{ a: x }", "x.push(*[1])", "x&.size", "super", "attr_reader", "yield"] : ASKED, n)

  def lines
    ["$g = 1" * (chance(0.5) ? 1 : 0), "class Up; #{pick(["def f = 0", "def g = 0", "def self.make = 0", ""])}; end",
     "class A < Up", "  K = 1", "  @@v = 1" * (chance(0.3) ? 1 : 0), "  @a = 1" * (chance(0.4) ? 1 : 0), "  def initialize = (#{pick(["@a = 1", "nil", "@b = 1"])})", many(0..2) { "  def #{pick(%w[f g h])}(x = [], o = self) = [#{asked(2).map { "defined?(#{_1})" }.join(", ")}]" },
     "  def self.once; return @memo if defined?(@memo); puts :calc; @memo = #{pick(["nil", "false", "3"])}; end", "  def self.held = [defined?(@memo), defined?(@a), defined?(@never)]", "  def self.up = (@n #{pick(["||= 1", "= 1", "&&= 1"])}; defined?(@n))", "  private def hid = 1" * (chance(0.3) ? 1 : 0), "end",
     "def f(x = 1) = [#{asked(2).map { "defined?(#{_1})" }.join(", ")}]", "x = #{pick(["[1]", "1", "nil", "\"abc\""])}", "o = A.new", "x =~ /b/" * (chance(0.3) ? 1 : 0),
     many(3..6) { tried("defined?(#{asked(1)[0]})") }, some(["A.held", "A.once", "A.once", "A.held", "A.up", "f", "o.f", "o.g", "o.h"], 5).map { tried(_1) }]
  end
end

class TextsProgram < ReflectionProgram
  TEXTS = ["\"t\"", "\"<\#{name}>\"", "\"[\#{self.to_s}]\"", "5", "nil", ":sym", "+\"mut\"", "\"é\"", "@label.to_s", "(puts :called; \"c\")", "inspect.size.to_s", "\"\"", "__method__.to_s"].freeze

  # 定義した後で、見え方・取り消し・定数の値・表示のしかたを変えるもの
  CHANGED = ["A.private_class_method :name, :to_s", "class A; class << self; private; def inspect = \"hidden\"; end; end", "class A; class << self; undef to_s; end; end", "A.singleton_class.send(:undef_method, :name)", "C = String", "A = Integer",
             "class Own < Array; def inspect = \"own\"; def to_s = \"text\"; end; p Own.new, [Own.new]; puts \"\#{Own.new}\"", "module Say; def inspect = \"say\"; end; class Own < Hash; include Say; end; p Own.new",
             "module Outer; class Inner; end; end; p A.new.class.name, Outer::Inner"].freeze

  # 例外の文面を見るファイルは、クラスの name・inspect を呼びうるので読まない
  def tried(call) = chance(0.03) ? super : "begin; p((#{call})); rescue StandardError => e; puts e.class; end"

  def lines
    ks = %w[A B C M]
    ["class A#{own}\nend", "class B#{" < A" if chance(0.6)}#{own if chance(0.5)}\nend", "class C; end", "class Tag; def name = +\"tag\"; end", "module M#{own if chance(0.5)}\nend", "class Err < StandardError#{own if chance(0.05)}\nend",
     ("class A; def self.label = [name, to_s, inspect, self]; end" if chance(0.4)),
     (pick(CHANGED) if chance(0.1)),
     "ks = [#{few(ks + ["Integer", "String", "nil", "1", "\"s\"", ":y", "[A]", "{ B => 1 }", "Err", "Comparable"], 5).join(", ")}]",
     many(3..7) { tried(use) }, "ks.each { |k| #{pick(["puts k", "p k", "puts \"\#{k}\"", "print k, \"|\"", "p k.to_s", "puts k.inspect", "p [k, k]", "p({ k => k })", "puts [k, [k]]", "p k.name", "p [k].join(\"-\")", "p k.to_s.size", "puts k, k"])} }"]
  end

  private

  # to_s が文字列を返さないと、番地の入った文字列になり、動かすたびに変わる
  def text_of(m) = pick(m == "to_s" ? TEXTS - ["5", "nil", ":sym"] : TEXTS)

  def own
    defs = few(%w[name to_s inspect], @rng.rand(1..2)).map { |m| chance(0.8) ? "def self.#{m} = #{text_of(m)}" : "class << self; def #{m} = #{text_of(m)}; end" }
    "\n  @label = 7\n  #{defs.join("\n  ")}"
  end

  def use = pick(["A.name", "B.to_s", "C.inspect", "M.name", "\"\#{A}\#{B}\"", "[A, B, C, M]", "[[A], { a: B, \"k\" => M, C => A }]", "ks.map(&:to_s)", "ks.map(&:inspect)", "[A, B, C].map(&:name)", "A.new.class", "B.new.class.name", "[B, A].join(\", \")", "A == ks[0]", "ks.inspect", "ks.to_s", "ks[0].name", "Err.new(\"m\")", "Err.new(\"m\").class.name", "A.new.is_a?(ks[0])", "A.to_s + \"!\"", "A.name.frozen?", "C.name.size", "a = [A]; a << a; a", "[A, B].sort_by(&:name)", "[A, B].map { |k| k.name }", "[A].join(1)", "Tag.new.name.frozen?", "[Tag.new, A][0].name.frozen?"])
end

class ListsProgram < ReflectionProgram
  NAMES = %w[f g h w w= nope to_s initialize puts class late].freeze
  ASKS = %w[method_defined? public_method_defined? private_method_defined? protected_method_defined? instance_methods public_instance_methods private_instance_methods protected_instance_methods].freeze

  def lines
    late = chance(0.4)
    ["module M; def g = 1; def m2 = 2; end", "class A\n#{body}end", "class B#{" < A" if chance(0.6)}\n#{"  include M\n" if chance(0.4)}#{body}end",
     "def ask(k, n) = #{pick(["k.method_defined?(n)", "k.private_method_defined?(n)", "k.instance_methods(false).include?(n)", "k.public_method_defined?(n, false)", "k&.method_defined?(n)"])}", "def names(k) = k.#{pick(%w[instance_methods public_instance_methods])}(false)",
     many(0..2) { tried(use) }, ("class Shown; def initialize = p(A.method_defined?(:late)); def to_s = B.method_defined?(:late).to_s; end; puts Shown.new" if chance(0.1)), ("class #{pick(%w[A B])}; def late = 1; end" if late), "ks = [#{few(["A", "B", "nil", "1", "\"s\"", "String"] + (chance(0.3) ? ["M"] : []), 3).join(", ")}]", many(3..6) { tried(use) },
     (tried("#{pick(["method(\"names\")", "method(:names)"])}.call(#{pick(%w[A B])})#{pick([".first", ".sort"])}") if chance(0.08)),
     "ks.each { |k| #{tried(on("k"))} }", "ks = [A, B]" * (chance(0.5) ? 1 : 0), "ks.each { |k| #{tried(on("k"))} }"]
  end

  private

  def body = "#{few(["  def f = 1\n", "  def g(x) = x\n", "  attr_accessor :w\n", "  private def h = 1\n", "  protected\n  def h = 3\n", "  def initialize = @w = 1\n", "  private\n  def f = 2\n", "  def self.f = 1\n", "  def e = 1\n  alias h e\n", "  def late? = 1\n", *("  def method_missing(m, *) = m\n" if chance(0.1))], @rng.rand(1..3)).join}"

  def on(k)
    m = pick(ASKS)
    return "#{k}.#{m}(#{pick([":#{pick(NAMES)}", "\"#{pick(NAMES)}\"", "[:f, :zz][0]", "%w[g h].last"])}#{pick(["", "", ", false", ", true"])})" if m.end_with?("?")

    own = m.start_with?("private") || chance(0.75)
    # 途中で抜けると、並びの順が見える。継いだものも入る一覧の順は、クラスの開き直しを1つにまとめると変わるので、自分のものだけで試す
    "#{k}.#{m}(#{"false" if own})#{pick([".sort", ".size", ".sort.first(3)", ".include?(:f)", ".map(&:to_s).sort", ".empty?", ".sort.map { |x| x.to_s }", *(".map { |x| break [x] }.size" if own)])}"
  end

  def use = pick([on(pick(%w[A B M])), on("[A, B][#{@rng.rand(2)}]"), "ask(A, :#{pick(NAMES - ["w="])})", "ask([B, A][0], \"#{pick(NAMES)}\")", "names(A).sort", "names(B).size", "A.respond_to?(:#{pick(%w[f new zz name])})", "B.new.respond_to?(:#{pick(%w[f h late])})", "(ms = A.instance_methods(false); 1)"])
end

class IdsProgram < ReflectionProgram
  MADE = ["+\"s\"", "\"s\".dup", "[1]", "A.new", "A.new", "nil", "1", ":y", "true", "2**70", "{ a: 1 }", "1.5", "\"lit\"", "x", "y", "[x, 2]", "o.v"].freeze

  def lines
    ["class A; def initialize(v = nil) = @v = v; attr_accessor :v; def me = self; def same?(o) = object_id == o.object_id; end" .sub(chance(0.8) ? / def same\?.*?;(?= end)/ : /\z/, ""),
     "o = A.new", "x = #{pick(MADE.first(12))}", "y = #{pick(MADE.first(14))}", "z = #{pick(MADE)}", "id = #{pick(%w[x y z])}.object_id", "def other(k) = (if k; id = true.object_id; 0; end; id == nil.object_id)", "def same(a, b) = a.object_id == b.object_id",
     "o.v = x" * (chance(0.6) ? 1 : 0), ("begin; x.#{pick(["define_singleton_method(:object_id) { 1 }", "define_singleton_method(:equal?) { |_| true }"])}; rescue TypeError; end" if chance(0.08)), many(4..8) { tried(use) }]
  end

  private

  def use = pick(["x.object_id == y.object_id", "y.object_id != z.object_id", "x.object_id == id", "id == z.object_id", "z&.object_id == x.object_id", "x.object_id == nil&.object_id", "z&.object_id == y&.object_id", "same(x, x)", "same(y, z)", "same(o.me, o)", "o.v.object_id == x.object_id", "[x, y].first.object_id == x.object_id", "[x, y, x].map(&:object_id).uniq.size", "x.object_id.equal?(x.object_id)", "x.object_id.eql?(y.object_id)", "x.object_id == nil.object_id", "x.dup.object_id == x.object_id", "x.object_id.is_a?(Integer)", "(x << 1; x.object_id == id)", "!(x.object_id == z.object_id)", "[z].include?(x) && z.object_id == id", "o.object_id == o.me.object_id", "other(false)", "other(true)"])
end

KINDS = { "kinds" => KindsProgram, "ivars" => IvarsProgram, "defineds" => DefinedsProgram, "texts" => TextsProgram, "lists" => ListsProgram, "ids" => IdsProgram }.freeze

opts = { seed: 1, count: 300, kind: "kinds" }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--kind KIND", KINDS.keys) { opts[:kind] = _1 }
end.parse!

rng = Random.new(opts[:seed])
sources = Array.new(opts[:count]) { KINDS.fetch(opts[:kind]).new(rng).source }.select { Prism.parse(_1).success? }
compare_rewrites("reflection-call-check（#{opts[:kind]}）", sources, "--seed #{opts[:seed]}")
