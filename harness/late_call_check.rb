# frozen_string_literal: true

# 読めない呼び出しを後に延ばす読み方（来たら対象外で止まるか、受け手が持たなければ NoMethodError）と、`__method__`・`fail`・`pp`・
# 省いた self・`H = Hash; H.new`・値にしたクラスの allocate・LocalJumpError の値の、ランダムな差分テスト
# （docs/decisions/2026-12-28-late-calls.md）。
#
#   $CRUBY harness/late_call_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class LateCallCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, FrozenError, RangeError, ZeroDivisionError => e
      puts "\#{e.class}: \#{e.message.lines.first.to_s.gsub(/0x\\h+/, "0x")}"
    end

  RUBY
  # 呼ぶと、止まる・待つ・書き出す・外を見るもの
  UNSAFE = /\A(?:exit!?|abort|at_exit|sleep|wait|join|stop|raise|kill|pass|wakeup|run|gets|read.*|write.*|put.*|print.*|p|pp|display|cycle|loop|fork|exec|system|spawn|syscall|trap|sys.*|close.*|reopen|lock|test|open|select|srand|
              rand|sample|shuffle!?|object_id|__id__|hash|warn|caller.*|binding|local_variables|global_variables|require.*|load|autoload.*|set_trace_func|trace_var|untrace_var|methods|.*_methods|catch|throw|gem.*|eval|irb|now|encod.*|crypt|
              callcc|at|DelegateClass|Digest|URI|JSON|jj?|y|sprintf|format|Pathname|exit_value|instance_exec|instance_eval|class_eval|module_eval|class_exec|module_exec|refine|using|remove_const|const_source_location|taguri|to_yaml.*|to_json|
              ruby2_keywords|yield_self|then|tap|public_send|send|__send__|extend|singleton_.*|define_.*|instance_variable.*|remove_.*|undef_method|alias_method|prepend|include|append_features|included.*|prepended|extended|extend_object|prepend_features|
              method_added|method_removed|method_undefined|const_.*|private.*|public.*|protected|module_function|attr.*|class_variable.*|freeze|dup|clone|initialize.*|respond_to.*|method|to_enum|enum_for)\z/x
  NAMES = [Integer, Float, String, Symbol, Array, Hash, Range, Struct, Set, Rational, Complex, Enumerator, Regexp, Proc, Exception, Comparable, Enumerable, Module, Class, Kernel]
          .flat_map { |k| k.instance_methods(false) }.map(&:to_s).uniq.sort.grep(/\A[a-z]\w*[?!]?\z/).grep_v(UNSAFE).freeze
  KERNEL = (Kernel.private_instance_methods(false).map(&:to_s).sort.grep(/\A[a-z]\w*[?!]?\z/) - %w[exec exit! fork] + %w[_dump marshal_dump]).freeze
  VALUES = ["5", "-1.5", "nil", "true", ":sym", '"text"', "[1, 2]", "[[1, 2], [3, 4]]", "{ k: 1 }", "(1..3)", "3r", "2i", "Time.at(0).utc", "[1].each", "[3, 4].each_with_index", "Set[1]", "Plain.new", "Kid.new", "Pair.new(1, 2)", "Plain", "Loud",
            "Integer", "Array", "Comparable", 'KeyError.new("k")', "-> { 1 }"].freeze
  CLASSES = <<~RUBY
    module Loud
      def speak = "LOUD"
    end
    class Plain
      attr_reader :a
      def initialize = @a = 1
      def f(x = 1) = x
      def inspect = "PL"
    end
    class Kid < Plain
      include Loud
      def g = f(2)
    end
    Pair = Struct.new(:a, :b)
  RUBY

  def initialize(rng) = @rng = rng

  def source = HEAD + pick([method(:calls), method(:calls), method(:calls), method(:names), method(:printed), method(:selves), method(:fails), method(:makers), method(:jumps)]).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &)

  # --- 読めない呼び出し ---

  def arguments
    as = pick([[], [], ["1"], ["2, 3"], ["nil"], [":a"], ["*[1, 2]"], ['"x"'], ["k: 1"], ["Integer"], ["(puts 9; 1)"]])
    block = pick(["", "", "", " { |x| x }", " { |x, y| [x, y] }", "(&:to_s)", " { raise \"no\" }"])
    return "(#{as.join})#{block}" unless block.start_with?("(&")

    "(#{[*as, "&:to_s"].join(", ")})"
  end

  def call
    r = pick(VALUES)
    r = pick(["[#{r}, 1][T]", "(#{r})", "(#{r})", "(#{r}).then { |q| q }"])
    n = chance(0.3) ? pick(%w[zork blip speak g a]) : pick(NAMES)
    "#{r}#{chance(0.1) ? "&." : "."}#{n}#{arguments}"
  end

  # 動かない枝だけにある読めない呼び出しと、動く読めない呼び出し
  def calls
    top = chance(0.3) ? "def #{pick(["zork(*)", "blip", "speak", *NAMES.sample(1, random: @rng).map { "#{_1}(*)" }])} = :top\n" : ""
    lines = times(7) do
      case @rng.rand(6)
      when 0 then "#{pick(["if T > 0", "while T > 0", "unless T.zero?"])}\n  #{pick(KERNEL)}#{pick(["", "(1)", " 1, 2", " { 1 }"])}\nend"
      when 1 then "def later#{@rng.rand(99)} = #{pick([call, "#{pick(KERNEL)}(3)"])}"
      when 2 then "try { T.zero? || #{call} }"
      else "try { #{call} }"
      end
    end
    # 後ろほど読めない呼び出しが動きやすいように、動かない枝を前に置く
    "T = 0\n#{CLASSES}#{top}#{lines.sort_by { _1.start_with?("try") ? 1 : 0 }.join("\n")}\nputs :done\n"
  end

  # --- `__method__`・`__callee__` ---

  def names
    ask = -> { pick(["__method__", "__method__", "__callee__", "__method__.to_s", "[__method__, 1]", "proc { __method__ }.call", "[1, 2].map { |x| __method__ }", "\"in \#{__method__}\"", "(__method__ == __callee__)", "lambda { __callee__ }.()"]) }
    constant = chance(0.3)
    extra = pick(["alias h f", "alias_method :h, :f", "alias_method \"h\", \"g?\"", "def h = f", "define_method(:h) { #{ask.()} }", "define_method(\"h\") { #{ask.()} }"])
    extra = "def h = 1\n  #{extra.sub("h", "h2")}" if chance(0.2) && extra.start_with?("define")
    <<~RUBY
      module Tool
        def tool = #{ask.()}
        #{chance(0.8) ? "def self.make = #{ask.()}" : pick(["module_function def make = #{ask.()}", "extend self\n  def make = #{ask.()}"])}
      end
      class Base
        include Tool
        #{"X = #{ask.()}" if constant}
        def f(x = #{ask.()}) = [x, #{ask.()}]
        def g? = #{ask.()}
        def self.k = #{ask.()}
        class << self
          def z! = #{ask.()}
        end
        #{extra}
        #{"def __method__ = :own" if chance(0.08)}
      end
      class Kid < Base
        def f(*) = [super, #{ask.()}]
      end
      def top = #{ask.()}
      try { #{ask.()} }
      try { [#{"Base::X, " if constant}top, Tool.make] }
      #{times(5) { "try { #{pick(%w[Base Kid])}.#{pick(["new.f", "new.g?", "k", "z!", "new.h", "new.tool", "new.method(:f).call", "instance_method(:f).bind(Kid.new).call"])} }" }.join("\n")}
    RUBY
  end

  # --- `pp` ---

  def shown(depth = 0)
    return pick(["1", "-2.5", "nil", "true", ":a", ":\"a b\"", '"text"', "\"a\\nb\"", "\"\\u3042\"", "10**30", "(1..2)", "2r", "Plain.new", "Pair.new(1, [2])", "\"x\" * #{60 + @rng.rand(25)}", "\"e\" * 200"]) if depth > 2 || chance(0.4)
    return "Array.new(#{@rng.rand(35)}) { |i| #{pick(["i", "i * 100", "[i]"])} }" if chance(0.25)

    xs = times(@rng.rand(5)) { shown(depth + 1) }
    chance(0.6) ? "[#{xs.join(", ")}]" : "{ #{xs.each_with_index.map { |x, i| "#{pick([":k#{i} =>", "k#{i}:", "\"s#{i}\" =>", "#{i} =>"])} #{x}" }.join(", ")} }"
  end

  def printed
    own = pick(["", "", "", "class Array\n  def inspect = \"AR\"\nend\n", "class Hash\n  def to_s = \"HS\"\nend\n", "class Plain\n  def pretty_print(q) = q.text(\"Q\")\nend\n", "def last(v) = pp(*v)\nlast([1, [2]])\n", "def inspect = \"top\"\n",
                "class Own\n  def pp(x) = puts(\"own \#{x}\")\n  def run = pp([1])\nend\nOwn.new.run\n", "class Integer\n  def inspect = \"I\"\nend\n"])
    lines = times(7) do
      a = shown
      pick(["pp #{a}", "pp(#{a})", "x = pp(#{a})\nputs x.class", "pp(#{a}, #{shown})", "pp(*[#{a}, 1])", "p(pp())", "pp(*nil, #{a})", "[1, 2].each { |i| pp i, (next if i == 1; #{a}) }", "try { pp((raise ArgumentError, \"x\")) }", "pp a: 1"])
    end.map { |l| l.start_with?("x =", "pp {") ? l : l.sub(/\App \{/, "pp({").then { |t| t == l ? l : "#{t})" } }
    "T = 0\n#{CLASSES}#{own}#{lines.join("\n")}\n"
  end

  # --- 省いた self ---

  def selves
    asks = ["inspect.class", "equal?(o)", "eql?(o)", "(hash == o.hash)", "(object_id == o.object_id)", "nil?", "itself.equal?(self)", "frozen?", "dup.class", "clone.equal?(self)", "instance_variable_get(:@v)", "instance_variable_set(:@w, 3)",
            "instance_variable_defined?(:@w)", "instance_variables", "[1].map { |x| nil? }", "(freeze; frozen?)", "instance_variable_get(\"@v\")", "inspect"]
    bodies = times(4) { |i| "  def m#{i}(o) = #{pick(asks)}" }
    own = pick(["", "", "  def inspect = \"C\#{@v}\"\n", "  def ==(o) = true\n  def eql?(o) = o.is_a?(C)\n  def hash = 7\n", "  def equal?(o) = :own\n", "  def nil? = true\n", "  def dup = 3\n"])
    <<~RUBY
      class C
        def initialize(v = 1) = @v = v
      #{own}#{bodies.join("\n")}
      end
      class D < C
        #{pick(["def inspect = \"D\"", "def eql?(o) = :d", "", "def frozen? = :no"])}
      end
      #{"class Integer\n  def look = [nil?, frozen?, inspect, itself]\nend\ntry { 3.look }" if chance(0.4)}
      #{"try { #{pick(["nil?", "frozen?", "inspect", "itself.inspect", "equal?(self)", "instance_variables"])} }" if chance(0.4)}
      c = C.new
      d = D.new([2])
      #{times(6) { "try { #{pick(%w[c d])}.m#{@rng.rand(4)}(#{pick(%w[c d nil 3])}).then { |r| r.is_a?(C) ? :obj : r } }" }.join("\n")}
    RUBY
  end

  # --- `fail` ---

  def fails
    f = -> { pick(["fail", "fail \"m\"", "fail(ArgumentError)", "fail ArgumentError, \"a\"", "fail TypeError.new(\"t\")", "fail(Oops, \"o\")", "fail ArgumentError, \"a\", []", "fail(*[TypeError, \"s\"])", "fail 3", "fail Oops unless x > 1"]) }
    own = pick(["", "", "class Grader\n  def fail(x) = \"F\#{x}\"\n  def run = fail(3)\nend\nputs Grader.new.run\n", "def fail(*) = puts(\"own\")\n", "class Grader\n  def raise(*) = puts(\"own raise\")\n  def run = fail(\"r\")\nend\ntry { Grader.new.run }\n",
                "module Failing\n  def fail(*) = :mod\nend\n#{pick(["include Failing", "class Q; include Failing; def run = fail(1); end\ntry { Q.new.run }"])}\n"])
    <<~RUBY
      class Oops < StandardError
        def initialize(m = "dflt") = super
      end
      def shield
        yield
      rescue => e
        puts "\#{e.class}: \#{e.message} \#{e.cause.inspect}"
      end
      #{own}class Work
        def run(x) = x == 0 ? (#{f.()}) : x
        def self.go(x)
          #{f.()}
          :end
        end
      end
      #{times(4) { "shield { x = #{@rng.rand(4)}; #{pick([f.(), "Work.new.run(0)", "Work.go(x)", "begin; raise \"first\"; rescue; #{f.()}; end", "[1].each { |i| #{f.()} }"])} }" }.join("\n")}
    RUBY
  end

  # --- 値にしたクラスの allocate と、組み込みのクラスの別名 ---

  def makers
    k = pick(%w[Hash Array String])
    news = { "Hash" => ["", "(5)", "(*[1])", " { |h, x| x }", "(note)"], "Array" => ["(2)", "(2, 7)", "", "([1])", "(3) { |i| i }"], "String" => ["(\"a\")", "", "(note.to_s)"] }[k]
    where = pick(["H = #{k}\n", "H = #{k}\n", "0.times { H = #{k} }\n", "H = #{k} if T > 0\n", "try { H.new }\nH = #{k}\n", "module M\n  class #{k}; def initialize(*) = @m = 1; end\n  H = #{k}\nend\nH = #{k}\n"])
    <<~RUBY
      T = 0
      def note = (puts "note"; 7)
      class A
        attr_accessor :v, :w
        def initialize(v#{pick(["", " = 2", ", w: 3"])}) = (puts "init"; @v = v)
        def twin = self.class.allocate
        #{pick(["", "def self.blank = allocate", "def self.allocate = (puts \"own\"; super)"])}
      end
      class B < A
        #{pick(["def initialize = super(4)", "", "def initialize(*) = @w = 1"])}
      end
      #{where}#{times(3) { "try { x = H.new#{pick(news)}; [x, #{{ "Hash" => "x[:q]", "Array" => "x.size", "String" => "x + \"!\"" }[k]}] }" }.join("\n")}
      #{times(5) { "try { o = #{pick(["[A, B][T]", "B", "A", "[Integer, A][T]", "[Array, 1][T]", "3.class", "[String, A][T]", "[Rational, A][T]", "[Comparable, A][T]", "[nil, A][T]"])}.allocate; [o.class, #{pick(["o.v", "o.w", "o.twin.v", "(o.v = 3; o.v)"])}] }" }.join("\n")}
    RUBY
  end

  # --- LocalJumpError の値 ---

  def jumps
    value = -> { pick(["", " 5", " nil", " [1, 2]", " \"s\"", " 1, 2", " (puts :v; 3)"]) }
    ask = -> { pick(["e.reason", "e.exit_value", "[e.reason, e.exit_value]", "[e.message, e.exit_value]", "[1].map { |i| e.reason }"]) }
    parts = [
      -> { "begin; proc { break#{value.()} }.call; rescue LocalJumpError => e; p #{ask.()}; end" },
      -> { "def mk = proc { |x| return#{value.()} }\nbegin; mk.call(1); rescue LocalJumpError => e; p #{ask.()}; end" },
      -> { "def keep(&b) = b\nbegin; keep { break#{value.()} }.call; rescue LocalJumpError => e; p #{ask.()}; end" },
      -> { "def none = yield\nbegin; none; rescue LocalJumpError => e; p #{ask.()}; end" },
      -> { "def live = proc { return#{value.()} }.call\np live" },
      -> { "begin; begin; proc { break#{value.()} }.call; rescue LocalJumpError => e; proc { break 8 }.call; end; rescue LocalJumpError => e; p #{ask.()}; end" },
      -> { "begin; begin; proc { break#{value.()} }.call; rescue LocalJumpError => e; begin; proc { break 9 }.call; rescue LocalJumpError => f; p f.exit_value; end; p #{ask.()}; end; end" },
      -> { "begin; raise LocalJumpError, \"unexpected return\"; rescue LocalJumpError => e; p #{ask.()}; end" },
      -> { "h = Hash.new { |g, k| break#{value.()} if k == :z; k }\np h[:y]\nbegin; h[:z]; rescue LocalJumpError => e; p #{ask.()}; end" }
    ]
    parts.shuffle(random: @rng).first(3).map(&:call).join("\n") + "\n"
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("late-call-check", opts, least: 6) { |rng| LateCallCase.new(rng).source }
