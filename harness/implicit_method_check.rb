# frozen_string_literal: true

# Ruby が中で呼ぶメソッドを定義したクラスの書き換えの、ランダムな差分テスト
# （docs/decisions/2026-12-24-implicit-conversions.md）。
#
#   $CRUBY harness/implicit_method_check.rb [--kind KIND] [--seed N] [--count N]
#
# errors: 本体のある例外クラス（source_rewrite_errors.rb）、to_ary: to_ary を定義したクラス（source_rewrite_to_ary.rb）、
# equal: 組み込みのクラスの `==` の定義し直し（source_rewrite_implicit.rb・source_rewrite_core.rb）。
# coerce・compare・to_proc・inspect（docs/decisions/2026-12-24-implicit-conversions-2.md）: 数の演算子が呼ぶ coerce（source_rewrite_coerce.rb）、
# 組み込みのクラスとモジュールの `<=>`、`&x` が呼ぶ to_proc（source_rewrite_to_proc.rb）、モジュールの inspect（source_rewrite_mixin_inspect.rb）。
# answer: `==` を定義し、`respond_to?` などで to_ary・to_str・to_hash に答えるクラス（docs/decisions/2026-12-27-answered-equality.md）。
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { kind: "errors", seed: 1, count: 300 }
OptionParser.new do |o|
  o.on("--kind KIND", %w[errors to_ary equal answer coerce compare to_proc inspect]) { opts[:kind] = _1 }
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class RandomProgram
  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p
  def some(list, p) = list.select { chance(p) }
end

class ErrorProgram < RandomProgram
  VALUES = ["1", ":s", "nil", "\"m\"", "[1, 2]", "\"a\#{1 + 1}\"", "2.5"].freeze
  BASES = %w[StandardError StandardError ArgumentError RuntimeError KeyError Exception].freeze

  def source
    # cause を読むファイルでは、例外を起こすたびに `$!` を持たせる
    @cause = chance(0.4)
    @classes = {}
    text = Array.new(@rng.rand(1..4)) { |i| klass("E#{i}") }
    uses = Array.new(@rng.rand(3..8)) { use }
    uses << "puts :last\nraise #{made}" if chance(0.2)
    "#{(text + uses).join("\n")}\n"
  end

  private

  def value = pick(VALUES)

  def klass(name)
    up = @classes.empty? || chance(0.5) ? pick(BASES) : pick(@classes.keys)
    params, supers = pick([["", ["", "()", "(\"fixed\")", "(#{value})"]], ["a", ["", "()", "(a)", "(\"<\#{a.inspect}>\")"]], ["a = 7", ["", "()", "(a)", "(\"d\#{a}\")"]],
                           ["a, b = 2", ["()", "(a)", "(\"\#{a}-\#{b}\")"]], ["a, k: 5", ["(a)", "(\"\#{a}/\#{k}\")"]]])
    init = chance(0.6)
    vars = init ? params.scan(/\b[abk]\b/).uniq : []
    args = init ? params : @classes.dig(up, :params) || "m = nil"
    @classes[name] = { params: args, methods: [*(@classes.dig(up, :methods) || [])] }
    body = []
    if init
      sets = vars.map { "@#{_1} = #{_1}" }
      body << "attr_reader #{vars.map { ":#{_1}" }.join(", ")}" unless vars.empty?
      body << "def initialize(#{params})\n#{[*sets, "super#{pick(supers)}"].shuffle(random: @rng).join("\n")}\nend"
      @classes[name][:methods].concat(vars)
    end
    body << "def message = #{pick(["\"own\"", "\"[\#{super}]\"", "\"c:\#{self.class}\"", "super"])}" if chance(0.25)
    body << "def to_s = #{pick(["\"text\"", "\"(\#{super})\"", "super"])}" if chance(0.15)
    if chance(0.4)
      body << "def mark = #{pick(["message.size", ":t", "[self.class, message]", "is_a?(StandardError)", "\"\#{message}!\""])}"
      @classes[name][:methods] << "mark"
    end
    if chance(0.15)
      body << "def me = self"
      @classes[name][:methods] << "me.message"
    end
    if chance(0.15)
      body << "def add(x)\n@list = (@list || []) + [x]\nend"
      @classes[name][:methods] << "add(1)" << "add(2).size"
    end
    body << "def self.make(x) = new(#{args.include?("a,") || args.start_with?("a") || args.start_with?("m") ? "x" : ""})" if chance(0.2)
    @classes[name][:make] = true if body.last&.start_with?("def self")
    return "class #{name} < #{up}; end" if body.empty?

    "class #{name} < #{up}\n#{body.join("\n")}\nend"
  end

  def arguments(name)
    ps = @classes[name][:params]
    list = ps.split(", ").filter_map { |x| x.include?("=") || x.include?(":") ? (chance(0.5) ? (x.include?(":") ? "k: #{value}" : value) : nil) : value }
    # 既定値のある引数を飛ばしてキーワードを渡しても、並びは変わらない
    list.empty? && chance(0.1) ? value : list.join(", ")
  end

  def made
    c = pick(@classes.keys)
    return "#{c}.make(#{value})" if @classes[c][:make] && chance(0.5)

    pick([c, "#{c}, #{value}", *["#{c}.new#{(a = arguments(c)).empty? ? "" : "(#{a})"}"] * 4])
  end

  def look(e)
    names = @classes.values.flat_map { _1[:methods] }.uniq
    list = ["#{e}.message", e, "#{e}.class", "#{e}.is_a?(#{pick(@classes.keys)})", "\"\#{#{e}.message}\"", *names.map { "#{e}.#{_1}" } * 2]
    list += ["#{e}.cause", "#{e}.cause.nil?", "#{e}.cause&.message"] * 2 if @cause
    pick(list)
  end

  def guard(body) = "begin\n#{body}\nrescue NoMethodError, ArgumentError, TypeError => x\np x.class\nend"

  def use
    raised = "raise #{made}#{", cause: nil" if @cause && chance(0.1)}"
    raised = "raise #{made}" if raised.include?("make") || raised.match?(/raise E\d, cause/)
    raised = "begin\nraise #{made}\nrescue Exception => o\n#{pick([raised, "raise", "raise o", raised])}\nend" if chance(0.4)
    kind = chance(0.7) ? "Exception" : pick(@classes.keys)
    shown = Array.new(@rng.rand(1..3)) { guard("p(#{look("e")})") }.join("\n")
    case @rng.rand(5)
    when 0 then guard("e = #{made.then { |m| m.include?(".") ? m : "#{m[/\AE\d/]}.new" }}\n#{shown}")
    when 1 then "begin\n[1, 2].each { |i| #{raised.include?("\n") ? "puts i" : "#{raised} if i > 1"} }\nrescue #{kind} => e\n#{shown}\nend"
    else "begin\nbegin\n#{raised}\nrescue #{kind} => e\n#{shown}\nend\nrescue Exception => z\np z.class\nend"
    end
  end
end

class ToAryProgram < RandomProgram
  RESULTS = ["[1, 2]", "[]", "[[3, 4], 5]", "nil", "@v", "[@v]", "7", "[9, 1, 8]"].freeze
  USES = ["[1, 9] + X", "[1, 9] - X", "[1, 9] | X", "[1, 9] & X", "([1, 2] <=> X)", "[0].concat(X)", "[0].concat(X, [5])", "[0].concat([5], X)", "[0].replace(X)", "[1, 9].union(X)",
          "[1, 9].difference(X)", "[1, 9].intersection(X)", "[1, 9].intersect?(X)", "[1].product(X)", "[1, 2].zip(X)", "[1].zip(X, [3])", "Array(X)", "[X, 4].flatten", "[4, [X]].flatten",
          "[X, [6, [7]]].flatten(1)", "[[1, 2], X].transpose", "(a, b = X; [a, b])", "(a, b, c = X; [c, b])", "(a = [1, 2, 3]; a[1, 1] = X; a)", "(a = [1, 2, 3]; a[0..1] = X; a)",
          "(a = [1, 2, 3]; a[1] = X; a.size)", "(a = [1]; a += X; a)", "(a = [1]; a |= X; a)", "[1].freeze.concat(X)", "X.to_ary", "([5] + X).size", "[X].size", "X.class", "add([1], X)",
          "(puts X)", "(puts X, 3)", "(puts [X, [2, X]])", "[2, X].join(\"-\")", "([X] * \",\")", "([2, 3] * 2)", "(p((a, b = X).class))", "(5 + 1)", "(\"a\" + \"b\")"].freeze

  def source
    log = chance(0.4)
    classes = Array.new(@rng.rand(1..3)) do |i|
      up = i.positive? && chance(0.3) ? " < K#{@rng.rand(i)}" : ""
      body = ["def initialize(v) = @v = v"]
      body << "def to_ary\n#{"$log << #{i}\n" if log}#{pick(RESULTS)}\nend" if i.zero? || chance(0.6)
      body << "def show = to_ary" if chance(0.2)
      "class K#{i}#{up}\n#{body.join("\n")}\nend"
    end
    uses = Array.new(@rng.rand(4..9)) do
      # to_s を定義していないオブジェクトの文面には番地が入る
      x = pick([*["K#{@rng.rand(classes.size)}.new(#{pick(%w[1 [6] nil :a [4,5]])})"] * 5, "[8, 9]", "$k"])
      "t { #{pick(USES).gsub("X") { x }} }"
    end
    ["$log = []", *classes, "$k = K0.new(3)", "def add(r, x) = r + x",
     "def show(v) = v.is_a?(Array) ? v.map { |x| show(x) } : (v.is_a?(K0)#{(1...classes.size).map { " || v.is_a?(K#{_1})" }.join} ? :obj : v)",
     "def t\np show(yield)\nrescue TypeError, FrozenError, IndexError, NoMethodError => e\nputs \"\#{e.class}: \#{e.message.size}\"\nend", *uses, "p $log"].join("\n") << "\n"
  end
end

class EqualProgram < RandomProgram
  BODIES = ["true", "false", ":eq", "o.is_a?(Integer)", "o.nil?", "(log(self.class); false)", "(log(:c); o.is_a?(String) ? 1 : nil)", "equal?(o)"].freeze
  VALUES = %w[1 2 2.5 nil :a :b true false "s" "t" u v w].freeze

  def source
    classes = %w[Integer Float NilClass TrueClass FalseClass Symbol String].shuffle(random: @rng).first(@rng.rand(1..3))
    text = classes.map { |c| "class #{c}\ndef ==(o) = #{pick(BODIES)}\n#{"def twice = self == self\n" if chance(0.3)}end" }
    uses = Array.new(@rng.rand(5..12)) do
      a, b = pick(VALUES), pick(VALUES)
      e = pick(["#{a} == #{b}", "#{a} != #{b}", "(#{a} == #{b}) == #{pick(VALUES)}", "!(#{a} == #{b})", "(#{a} == #{b} ? :y : :n)", "same(#{a}, #{b})", "(#{a} if #{a} == #{b})"])
      chance(0.15) ? "[#{a}, #{b}].each { |x| p(x == #{pick(VALUES)}) }" : "p(#{e})"
    end
    "def log(x) = puts(\"log \#{x}\")\n#{text.join("\n")}\ndef same(a, b) = a == b\nu, v, w = [3, :a, nil].map { |x| x }\n#{uses.join("\n")}\n"
  end
end

# `==` を定義して、`respond_to?` か `respond_to_missing?` で変換の名前に答えるクラス。組み込みの値の `==` が、答えによって自作の `==` を呼ぶ
class AnswerProgram < RandomProgram
  NAMES = %w[:to_ary :to_str :to_hash :size].freeze
  ANSWERS = ["false", "false", "nil", "true", "n == NAME", "n == NAME || super", "n == NAME ? true : super", "[NAME, NAME].include?(n)", "n.to_s.start_with?(\"si\")", "super"].freeze
  VALUES = ["[1]", "[]", "\"a\"", "{ 1 => 2 }", "1", "nil", ":a", "K0.new", "K1.new", "[K0.new]", "[[1]]", "{ 1 => K1.new }", "xs"].freeze

  def source
    classes = %w[K0 K1].each_with_index.map do |c, i|
      name = pick(%w[respond_to? respond_to_missing? respond_to_missing?])
      body = []
      body << "def #{name}(n, all = false) = #{pick(ANSWERS).gsub("NAME") { pick(NAMES) }}" if chance(0.7)
      body << "def ==(o)\nputs \"#{c}#==\"\n#{pick(["true", "false", "o.is_a?(Array)", "nil"])}\nend" if chance(0.8)
      "class #{c}#{" < K0" if i == 1 && chance(0.4)}\n#{body.join("\n")}\nend"
    end
    uses = Array.new(@rng.rand(3..7)) do
      a, b = pick(VALUES), pick(VALUES)
      pick(["p(#{a} == #{b})", "p(#{a} == #{b})", "p(#{a} != #{b})", "p([#{a}].include?(#{b}))", "p([#{a}, 3].index(#{b}))", "p(#{pick(%w[K0 K1])}.new.respond_to?(#{pick(NAMES)}))"])
    end
    "#{classes.join("\n")}\nxs = [1]\n#{uses.join("\n")}\n"
  end
end

class CoerceProgram < RandomProgram
  OPS = %w[+ - * / % ** & | ^ < <= > >= <=>].freeze
  PAIRS = ["[K0.new(o), self]", "[o, @v]", "[@v, o]", "[self, o]", "nil", "[o]", "7", "(log(:c); [o, 3])", "[o, K9.new(2)]", "[1.5, o]", "[o, nil]"].freeze
  RIGHT = ["K0.new(3)", "K0.new(2)", "K1.new(4)", "k", "K9.new(5)", "2", "2.5", "nil", "Rational(1, 2)", "pick(1)", "pick(2)"].freeze
  LEFT = ["3", "7", "2.5", "Rational(3, 2)", "n", "pick(0)", "pick(1)", "\"s\"", "K0.new(6)", "nil"].freeze

  def source
    @used = Array.new(@rng.rand(2..5)) { pick(OPS) }.uniq
    classes = %w[K0 K1].map do |c|
      ops = @used.select { chance(0.6) }.map { |op| "def #{op}(o) = #{pick(["\"#{c}#{op}\"", "(log(#{c.inspect}); 1)", "\"\#{@v}#{op}\#{o.is_a?(K0) ? o.v : :other}\"", ("nil" if op == "<=>")].compact)}" }
      "class #{c}\nattr_reader :v\ndef initialize(v) = @v = v\n#{"def coerce(o) = #{pick(PAIRS)}\n" if c == "K0" || chance(0.5)}#{ops.join("\n")}\nend"
    end
    uses = Array.new(@rng.rand(4..9)) do
      op, l, r = pick(@used), pick(LEFT), pick(RIGHT)
      e = pick([*["#{l} #{op} #{r}"] * 6, "(#{l} #{op} 1) #{pick(@used)} #{r}", "[1, 2].map { |x| x #{op} #{r} }", "#{pick(%w[3 K0.new(1)])}.coerce(#{pick(["K0.new(8)", "4"])})", ("(x = #{l}; x #{op}= #{r}; x)" unless op.match?(/[<>]/))].compact)
      "t { #{e} }"
    end
    <<~RUBY
      def log(x) = puts("log \#{x}")
      class K9
      attr_reader :v
      def initialize(v) = @v = v
      end
      #{classes.join("\n")}
      n = 5
      k = K0.new(9)
      def pick(i) = [4, 1.5, K0.new(1), nil][i]
      def show(v) = v.is_a?(Array) ? v.map { |x| show(x) } : (v.is_a?(K0) || v.is_a?(K1) || v.is_a?(K9) ? [:obj, v.v] : v)
      def t
      p show(yield)
      rescue TypeError, ArgumentError, NoMethodError, ZeroDivisionError => e
      puts "\#{e.class}\#{": \#{e.message}" if e.is_a?(ArgumentError)}"
      end
      #{uses.join("\n")}
    RUBY
  end
end

class CompareProgram < RandomProgram
  BODIES = ["7", "-3", "nil", "0", "(log(self.class); 1)", "o.is_a?(Integer) ? 5 : -5", "(log(:o); o.is_a?(K) ? nil : 2)"].freeze
  VALUES = ["1", "2", "2.5", "nil", ":a", ":b", "\"s\"", "\"t\"", "K.new", "P.new", "[1, 2]", "[1, 3]", "[1]", "[\"s\", 1]", "[K.new]", "x", "y", "true"].freeze

  # モジュールの `<=>` だけで、比べる順が見える min・max・minmax・sort を呼ぶ
  LISTS = ["[C.new(X), C.new(X)]", "[C.new(X), D.new(X), C.new(X)]", "[D.new(X), C.new(X), D.new(X), C.new(X)]", "[C.new(X)]", "xs"].freeze
  ORDERS = ["(LOG; v <=> o.v)", "v <=> o.v", "(LOG; o.v <=> v)", "(LOG; 0)", "(LOG; v == 2 ? nil : v <=> o.v)"].freeze

  def module_source
    fill = ->(t) { t.gsub("X") { @rng.rand(4).to_s } }
    order = pick(ORDERS).sub("LOG", "puts(\"\#{v},\#{o.v}\")")
    # 並べ替える形は、`<=>` が出力すると意味論の対象外
    calls = ["min", "max", "minmax", *(["min(2)", "max(2)", "sort"] unless order.include?("puts"))]
    uses = Array.new(@rng.rand(3..7)) { "t { #{fill.(pick(LISTS))}.#{pick(calls)} }" }
    "module M\ndef <=>(o) = #{order}\nend\nclass C\ninclude M\nattr_reader :v\ndef initialize(v) = @v = v\nend\nclass D < C\nend\n" \
      "xs = #{fill.(LISTS[2])}\ndef t\nr = yield\np(r.is_a?(C) ? r.v : r.map(&:v))\nrescue ArgumentError, NoMethodError => e\np(e.class)\nend\n#{uses.join("\n")}\n"
  end

  def source
    return module_source if chance(0.25)

    core = %w[Integer Float String Symbol Object NilClass].select { chance(0.35) }
    core = ["Object"] if core.empty?
    text = core.map { |c| "class #{c}\ndef <=>(o) = #{pick(BODIES)}\nend" }
    text << "module M\ndef <=>(o) = #{pick(BODIES)}\nend" if (mod = chance(0.4))
    text << "class K\n#{mod ? "include M" : "def <=>(o) = #{pick(BODIES)}"}\nend" << "class P\nend"
    uses = Array.new(@rng.rand(5..11)) do
      a, b = pick(VALUES), pick(VALUES)
      # 同じでないオブジェクトどうしの値は nil
      pick([*["p(#{a} <=> #{b})"] * 4, "p(cmp(#{a}, #{b}))", "[#{a}, #{b}].each { |v| p(v <=> #{pick(VALUES)}) }", "p(#{pick(%w[x y nil 3])}&.<=>(#{b}))"])
    end
    "def log(x) = puts(\"log \#{x}\")\n#{text.join("\n")}\ndef cmp(a, b) = a <=> b\nx, y = [3, \"u\"].map { |v| v }\n#{uses.join("\n")}\n"
  end
end

class ToProcProgram < RandomProgram
  BODIES = ["proc { |x| [@v, x] }", "proc { |x| @v }", "->(x) { [x, @v] }", "(puts(:conv); v = @v; proc { |x| [v, x] })", "nil", "3", "@v", "@f"].freeze
  VALUES = ["K0.new(1)", "K0.new(2)", "K1.new(3)", "nil", "proc { |x| [:p, x] }", ":inspect", "k", "f", "pick(0)", "pick(1)", "pick(2)", "5"].freeze
  USES = ["one(&X)", "give(&X)", "maybe(&X)", "[1, 2].map(&X)", "pass(X)", "[3].each(&X)", "one(&(1 > 0 ? X : nil))", "X.to_proc.call(4)", "K0.new(6).to_proc.call(1)", "hold(&X)"].freeze

  def source
    classes = %w[K0 K1].map { |c| "class #{c}#{" < K0" if c == "K1" && chance(0.4)}\ndef initialize(v)\n@v = v\n@f = proc { |x| [:f, x] }\nend\n#{"def to_proc = #{pick(BODIES)}\n" if c == "K0" || chance(0.6)}end" }
    <<~RUBY
      #{classes.join("\n")}
      def one = yield(1)
      def give(&b) = b.nil? ? :none : b.call(2)
      def maybe = block_given? ? yield(3) : :none
      def pass(o) = give(&o)
      def hold(&b) = one(&b)
      def pick(i) = [K0.new(7), nil, 8][i]
      k = K0.new(9)
      f = proc { |x| [:local, x] }
      def show(v) = v.is_a?(K0) || v.is_a?(K1) ? :obj : v
      def t
      p show(yield)
      rescue TypeError, NoMethodError, LocalJumpError, ArgumentError => e
      puts "\#{e.class}\#{": \#{e.message}" if e.is_a?(TypeError)}"
      end
      #{Array.new(@rng.rand(4..9)) { "t { #{pick(USES).sub("X") { pick(VALUES) }} }" }.join("\n")}
    RUBY
  end
end

class InspectProgram < RandomProgram
  BODIES = ["\"m1\"", "\"<\#{@v}>\"", "\"v=\#{@v.inspect}\"", "(puts(:called); \"m\")", "\"[\#{size}]\"", "\"\#{self.class}!\""].freeze

  def source
    mods = Array.new(@rng.rand(1..2)) { |i| "module M#{i}\ndef size = 1\n#{chance(0.8) ? "def inspect = #{pick(BODIES)}" : "def inspect\n#{pick(BODIES)}\nend"}\nend" }
    names = []
    classes = Array.new(@rng.rand(2..4)) do |i|
      up = pick(names) if chance(0.4) && names.any?
      names << "K#{i}"
      body = []
      body << "include M#{@rng.rand(mods.size)}" if up.nil? || chance(0.4)
      body << "def inspect = #{pick([*BODIES, *(["super", "\"s\" + super"] if body.any? || up)])}" if chance(0.3)
      body << "def initialize(v) = @v = v" if up.nil?
      body.shuffle!(random: @rng)
      "class K#{i}#{" < #{up}" if up}\n#{body.join("\n")}\nend"
    end
    made = -> { "#{pick(names)}.new(#{pick(["1", ":a", "\"s\"", "nil", "#{pick(names)}.new(2)"])})" }
    uses = Array.new(@rng.rand(3..8)) { pick(["p X", "p [X, 1]", "puts X.inspect", "p({ a: X })", "p X.is_a?(M0)", "puts \"\#{X.inspect}\"", "p [X].map(&:inspect)", "p X.size"]).gsub("X") { made.call } }
    "#{[*mods, *classes, *uses].join("\n")}\n"
  end
end

make = { "errors" => ErrorProgram, "to_ary" => ToAryProgram, "equal" => EqualProgram, "answer" => AnswerProgram,
         "coerce" => CoerceProgram, "compare" => CompareProgram, "to_proc" => ToProcProgram, "inspect" => InspectProgram }.fetch(opts[:kind])
rng = Random.new(opts[:seed])
sources = Array.new(opts[:count]) { make.new(rng).source }
queue = Queue.new
sources.each { queue << _1 }
queue.close
tally = Hash.new(0)
failures = []
lock = Mutex.new

# inspect の番地
plain = ->(s) { s.b.gsub(/(?<=:0x)\h{16}/, "0" * 16) }

compare = lambda do |source|
  want, status = output(source)
  want = plain.(want)
  text = SourceRewrite.apply(source)
  # 書き換えずに読む形（モジュールの `<=>` だけのものなど）も、意味論とは比べる
  after, ended = text == source ? [want, status] : output(text)
  after = plain.(after)
  return [:different, "#{source}--- 書き換えた後\n#{text}\nCRuby: #{want} (#{status})\n書き換えた後: #{after} (#{ended})"] unless (after == want && ended == status) || (ended == 3 && want.start_with?(after))

  begin
    ast = SpinelAst.program(source, "implicit_method")
  rescue SpinelAst::Unsupported
    return [:unread, nil]
  end
  got = run_lean(JSON.generate(ast, max_nesting: false), "cruby", timeout: 30)
  return [:stopped, nil] if got.exc == "LeanOutOfModel" && want.start_with?(got.stdout.b)

  got.stdout.b == want && (got.status == 0) == (status == 0) ? [:same, nil] : [:different, "#{source}\nCRuby: #{want.inspect} (#{status})\n意味論: #{got.stdout.inspect} #{got.exc}"]
end

Array.new(Etc.nprocessors) {
  Thread.new {
    while (source = queue.pop)
      kind, text = compare.call(source)
      lock.synchronize { tally[kind] += 1; failures << text if text }
    end
  }
}.each(&:join)

puts "implicit-method-check（#{opts[:kind]}）: #{sources.size} 本: 一致 #{tally[:same]}、意味論の対象外 #{tally[:stopped]}、読めない #{tally[:unread]}、違い #{tally[:different]}（種 #{opts[:seed]}）"
puts failures.min_by(&:size) if failures.any?
abort "implicit-method-check: 一致したものが少なすぎます" if tally[:same] < sources.size / 5
exit 1 if failures.any?
