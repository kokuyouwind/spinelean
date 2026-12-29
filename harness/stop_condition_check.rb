# frozen_string_literal: true

# 書き換えが読むのをやめる条件を狭めた所（組み込みクラスの開き直し・String の to_ary・クラスの `[]` への `||=`・演算子を呼ばない Range・
# method_defined? の表・BasicObject を継承したクラス・Object に足したメソッドと method_missing・`private_class_method :new`）の、
# 狭めた条件の境目の両側を作るランダムな差分テスト（docs/decisions/2026-12-30-reopen-and-conversion-stops.md）。
#
#   $CRUBY harness/stop_condition_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class StopConditionCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, RuntimeError => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY

  KINDS = %i[reopened overridden number_texts string_to_ary string_to_ary class_index class_index ranges method_tables method_tables blank_slates object_methods object_methods hidden_new range_case kernel_functions].freeze

  def initialize(rng) = @rng = rng

  # 例外のクラスの名前があると読まない形があるので、number_texts には HEAD を付けない
  def source = (kind = pick(KINDS)) == :number_texts ? send(kind) : HEAD + send(kind)

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def lines(n, &) = Array.new(n, &).join("\n")
  def some(xs, least = 1) = xs.sample(least + @rng.rand(xs.size - least + 1), random: @rng)

  # --- 組み込みのクラスに足した名前と、同じ名前のトップレベルの def ---

  def reopened
    ks = some(%w[Integer Float String Array Symbol Numeric], 2)
    owner = pick(ks)
    bodies = ->(k) { some(["def loud = shout(self)", "def soft(x) = shout(x)", "def own = self.shout(1)", "def pair = [helper(self), shout(2)]", ("def shout(v) = \"#{k} \#{v}\"" if k == owner || chance(0.15))].compact, 2) }
    vals = { "Integer" => "3", "Float" => "2.5", "String" => "\"s\"", "Array" => "[1]", "Symbol" => ":y", "Numeric" => "4" }
    <<~RUBY
      def shout(v) = "top \#{v}"
      def helper(v) = [v]
      #{ks.map { |k| "class #{k}\n  #{bodies.call(k).join("\n  ")}\nend" }.join("\n")}
      #{lines(6) { "try { #{pick(ks.map { vals[_1] })}.#{pick(%w[loud soft(5) own pair])} }" }}
      p shout(0)
    RUBY
  end

  # --- 定義し直した inspect・to_s・sum・times など ---

  def overridden
    defs = {
      "Integer" => ["def times = (yield 7; self)", "def inspect = \"i\"", "def to_s = \"n\"", "def downto(n) = [self, n]", "def upto(n) = :up", "def shown = \"<\#{self}>\""],
      "String" => ["def inspect = \"str\"", "def respond_to?(*a) = :asked", "def times = size"],
      "Range" => ["def sum(*a) = :sum", "def step(n) = :step", "def ===(o) = o == 3"],
      "Array" => ["def sum(*a) = a", "def inspect = \"ary\"", "def each_slice(n) = n"]
    }
    <<~RUBY
      #{some(defs.keys).map { |k| "class #{k}\n  #{some(defs[k]).first(2).join("\n  ")}\nend" }.join("\n")}
      r = []
      try { 3.times { |i| r << i } }
      #{lines(6) { "try { #{pick(["3.downto(1)", "r", "[1, 2].sum", "[1, 2].sum(1)", "(1..3).sum", "(1..3).sum { |x| x * 2 }", "\"a\"", "[\"b\", 2]", "\"\#{4}\"", "4.to_s", "(1..4).step(2).class", "\"a\".respond_to?(:upcase)", "(case 3 when 1..2 then :a when 3..4 then :b else :c end)", "(1..2) === 3", "[1, 2, 3].each_slice(2).class", "1.upto(2)", "(x = 2; x **= -1; [x, x.to_s])", "\"\#{2 ** -1}\"", "[2, -1].inject(:**)", "(-8) ** 0.5", "[[2, 3i]]", "3.shown"])} }" }}
    RUBY
  end

  # --- 数の to_s・inspect の定義し直しと、中に数を持つ値 ---

  def number_texts
    k = pick(%w[Integer Integer Float])
    vals = ["3", "1.5", "[1, 2.5]", "(1..2)", "(1.0..2.0)", "2 ** -1", "3r", "2i", "Complex(1.5, 2)", "RuntimeError.new(3)", "RuntimeError.new(\"m\")", "nil", ":s", "{ 1 => 2.5 }", "S.new(4)", "[[1], 2]"].sample(4, random: @rng)
    <<~RUBY
      #{"S = Struct.new(:a)" if vals.include?("S.new(4)")}
      class #{k}
        #{pick(["def to_s = \"T\"", "def to_s = \"T\"", "def inspect = \"I\"", "def to_s = \"T\"\n  def inspect = \"I\""])}
      end
      #{lines(5) do
        v = pick(vals)
        pick(["p(#{v})", "puts(#{v})", "puts \"<\#{#{v}}>\"", "x = #{v}\nputs x.to_s", "x = #{v}\nputs x.inspect", "puts [#{v}, 1].join(\"-\")", "print #{v}, \"\\n\"", "puts \"%s\" % [#{v}]"])
      end}
    RUBY
  end

  # --- String の to_ary と `a, b = v` ---

  def string_to_ary
    body = pick(["[self, 1]", "empty? ? nil : [self, :t]", "$h", "($n += 1; [$n, self])", "nil", "3"])
    vals = ["+\"\"", "\"ab\"", "\"ab\".upcase", ":s.to_s", "nil", "4", "Pair.new(1)", "Pair.new(nil)", "[1, 2]", "[\"x\", 2]", "$g", "mk(0)", "mk(1)"]
    step = lambda do
      v = pick(vals)
      case @rng.rand(12)
      when 0..3 then "a, b = #{v}\ntry { [a, b] }"
      when 4, 5 then "(a, b), c = #{v}, #{pick(vals)}\ntry { [a, b, c] }"
      when 6 then "a, *b = #{v}\ntry { [a, b] }"
      when 7 then "a, (b, *c) = 1, #{v}\ntry { [a, b, c] }"
      when 8 then "x = (a, b = #{v})\ntry { [x.class, a, b] }"
      when 9 then "puts #{pick(["\"lit\"", ":sym"])}"
      when 10 then pick(["$h = [8, 9]", "$h = nil", "$g = \"later\""])
      # 境目の向こう: ほかの変換
      else chance(0.3) ? pick(["try { [[\"a\"]].flatten }", "[\"p\"].each { |x, y| p [x, y] }", "puts #{v}", "try { [1] + \"s\" }", "try { Array(\"s\") }"]) : "p 1"
      end
    end
    <<~RUBY
      $h = nil
      $n = 0
      $g = "glob"
      class String
        def to_ary = #{body}
      end
      class Pair
        def initialize(n) = @n = n
        def to_ary = @n && [@n, :p]
        def inspect = "pair"
      end
      def mk(n) = n == 0 ? "zero" : Pair.new(n)
      #{lines(7) { step.call }}
    RUBY
  end

  # --- クラスの `[]`・`[]=` への `||=`・`+=` ---

  def class_index
    form = pick([["module Reg\n  class << self", "  end\nend", ""], ["class Reg", "end", "self."], ["module Reg", "end", "self."]])
    key = -> { pick(%w[:a :b k i "s"]) }
    step = lambda do
      v = pick(["1", "(puts \"v\"; 5)", "nil", "false", "[2]", "V.new(3)"])
      n = pick(["2", "(puts \"n\"; 3)", "i"])
      case @rng.rand(8)
      when 0, 1 then "try { Reg[#{key.call}] ||= #{v} }"
      when 2 then "try { Reg[#{key.call}] &&= #{v} }"
      when 3, 4 then "try { Reg[#{key.call}] #{pick(%w[+ - * <<])}= #{n} }"
      when 5 then "Reg[#{key.call}] = #{v}"
      when 6 then "Reg[#{key.call}] ||= #{v}"
      else "try { Reg[#{key.call}] }"
      end
    end
    <<~RUBY
      class V
        attr_reader :n
        def initialize(n) = @n = n
        #{some(["def +(o) = V.new(@n + o)", "def *(o) = V.new(@n * o)", "def inspect = \"v\#{@n}\""], 2).join("\n  ")}
        def to_s = "v"
      end
      #{form[0]}
        def #{form[2]}[](k) = (puts "get"; (@h ||= {})[k])
        def #{form[2]}[]=(k, v)
          puts "set"
          (@h ||= {})[k] = v
          #{pick(["v", ":ret", "nil"])}
        end
      #{form[1]}
      def k = (puts "k"; :a)
      i = 1
      #{"all = [Reg]\ntry { all[0][:a] }" if chance(0.2)}
      #{lines(8) { step.call }}
    RUBY
  end

  # --- `%` などを定義したクラスと、`%` の受け手にならない Range ---

  def ranges
    <<~RUBY
      class W
        attr_reader :n
        def initialize(n) = @n = n
        def %(o) = W.new(@n % o)
        def +(o) = W.new(@n + (o.is_a?(W) ? o.n : o))
        def inspect = "w\#{@n}"
      end
      def g(x, n) = (1..n).map { |i| x % i }
      m = #{@rng.rand(2..6)}
      w = W.new(m)
      #{lines(6) do
        pick(["p g(w, 3)", "p g(#{@rng.rand(5..9)}, 3)", "(1..m).each { |i| print i % 3 }\nputs", "p (0...m).sum { |i| i % 2 }", "p (1..m).select { |i| i % 2 == 0 }", "p w + 1, w + w", "p [w, w].sum(w)",
              "p (1..m).inject { |a, b| a + b }", *("r = (1..m)\np r.to_a" if chance(0.4)), *("p ((1..m) % 2).to_a" if chance(0.3)), "p (1..m).to_a.reverse", "p (1..m).include?(3)"])
      end}
    RUBY
  end

  # --- method_defined? などの表と、名前を計算する send ---

  def method_tables
    names = %w[a b c d]
    ask = -> { "try { #{pick(%w[K K S])}.#{pick(["method_defined?(:#{pick(names)})", "instance_methods(false).sort", "public_method_defined?(:#{pick(names)})", "new.respond_to?(:#{pick(names)})"])} }" }
    changes = ["def self.make(n) = define_method(n) { 1 }", "def self.wide(s) = module_eval(\"def \#{s} = 2\")", "def poke(n, v) = __send__(n, v)", "def self.any(m, *a) = send(m, *a)", "def write(n) = send(\"\#{n}=\", 1)"]
    used = { 0 => "K.make(:b)", 1 => "K.wide(\"c\")", 2 => "try { K.new.poke(:instance_variable_get, :@z) }", 3 => "K.any(:define_method, :d) { 3 }", 4 => "K.new.write(\"a\")" }
    at = (0...changes.size).to_a.sample(1 + @rng.rand(2), random: @rng)
    calls = at.map { |i| used[i] if chance(0.4) }
    <<~RUBY
      class K
        attr_accessor :a
        #{at.map { changes[_1] }.join("\n  ")}
        #{pick(["def c = 5 unless method_defined?(:c)", "def b = 6 unless method_defined?(:a)", "attr_reader :d"])}
      end
      class S < K
        #{pick(["def b = 1", "def d = 2", ""])}
      end
      #{ask.call}
      #{calls.compact.join("\n")}
      #{lines(4) { ask.call }}
      class K
        #{pick(["def d = 4", "alias_method :b, :a", "attr_writer :c"])}
      end
      #{lines(3) { ask.call }}
      try { S.new.#{pick(names)} }
    RUBY
  end

  # --- BasicObject を継承したクラス ---

  def blank_slates
    made = chance(0.6)
    <<~RUBY
      class B < BasicObject
        #{some(["def go = 1", "def initialize = @x = 0", "def size = 9"]).join("\n  ")}
      end
      class U < BasicObject
        def far = 2
      end
      class R
        def table = [:size, :succ, :go]
        def run(o, i) = o.send(table[i])
      end
      k = 4
      #{"b = B.new" if made}
      #{lines(6) do
        pick(["try { R.new.run(#{pick([*("b" if made), "3", "\"abc\""])}, #{@rng.rand(3)}) }", "try { 3.instance_exec(1) { |a| a + k } }",
              *(["try { b.instance_exec(1, 2, 3) { |*xs| xs } }", "try { b.instance_exec(2) { |a| a * k } }", "try { b.instance_exec(2) { |a| [a, k].sum } }", "try { b.go }", "try { b.size }"] if made)])
      end}
    RUBY
  end

  # --- Object に足したメソッドと method_missing ---

  def object_methods
    late = chance(0.2)
    open = <<~RUBY
      class Object
        def tap2
          yield self
          self
        end
        #{some(["def mark = :mark", "def me = self", "def many?(n = 1) = [n]"]).join("\n  ")}
      end
    RUBY
    <<~RUBY
      #{open unless late}
      class Prox
        def initialize(t) = @t = t
        #{pick(["def method_missing(n, *a, &b) = @t.send(n, *a, &b)", "def method_missing(n, *a) = [n, a]"])}
        #{pick(["def respond_to_missing?(*) = true", "def respond_to_missing?(n, all = false) = n == :size", "def respond_to_missing?(n, all = false) = @t.respond_to?(n, all)"])}
      end
      x = Prox.new([3, 1])
      #{"try { x.mark }\n#{open}" if late}
      #{lines(7) { "try { #{pick(["x.tap2 { |o| o << 2 }.equal?(x)", "x.mark", "x.size", "x.first", "x.respond_to?(:mark)", "x.respond_to?(:size)", "x.respond_to?(:nope)", "x.many?(3)", "x.me.equal?(x)", "[1].tap2 { |o| o << 5 }", "x.last", "5.mark"])} }" }}
    RUBY
  end

  # --- 組み込みのクラスの new を隠す ---

  def hidden_new
    args = { "String" => "\"q\"", "Array" => "2, 0", "Hash" => "7" }
    toggles = lines(3) do
      k = pick(args.keys)
      "class #{k}\n  #{pick(%w[private_class_method private_class_method public_class_method])} :new\nend\n#{lines(2) { j = pick(args.keys); "try { #{j}.new#{"(#{args[j]})" if chance(0.7)} }" }}"
    end
    <<~RUBY
      #{"class Kid < #{pick(%w[String Array])}; end" if chance(0.2)}
      p Array.new(1, 3)
      #{toggles}
      p [1, 2].map { |v| v + 1 }, "a b".split, [1, 1].tally
      #{"try { Kid.new }" if chance(0.1)}
    RUBY
  end

  # --- Range の `===` と case ---

  def range_case
    <<~RUBY
      #{pick(["module Eq\n  def ===(o) = (print \"e \"; super)\nend\nclass Range\n  prepend Eq\nend", "class Range\n  def ===(o) = (print \"r \"; cover?(o))\nend"])}
      def kind(v)
        case v
        when 1..3 then :low
        when 4.. then :high
        when "a".."c" then :word
        when Integer then :int
        else :none
        end
      end
      #{lines(6) { "try { #{pick(["kind(#{pick(["2", "9", "-1", "\"b\"", "nil", "2.5"])})", "(1..3) === #{@rng.rand(5)}", "[1, 5].map { kind(_1) }", "(1..3).include?(2)", "[2, 7].grep(1..3)"])} }" }}
    RUBY
  end

  # --- 呼ばれない Kernel の関数と Module のメソッドの定義し直し ---

  def kernel_functions
    f = pick(%w[raise Array puts format loop])
    call = { "raise" => "raise(\"x\")", "Array" => "Array(nil)", "puts" => "puts(\"z\")", "format" => "format(\"%d\", 3)", "loop" => "loop { break 4 }" }
    <<~RUBY
      #{pick(["class Object\n  private def #{f}(*a) = :own\nend", "module Kernel\n  def #{f}(*a) = :own\nend", "class Module\n  def open_up(n)\n    public n\n  end\nend"])}
      class T
        def x = 1
        private def y = 2
      end
      def ask(o) = o.call
      #{lines(5) { "try { #{pick(["T.new.x", "ask(\"s\")", "ask(-> { 3 })", "Integer(\"z\")", "[3, nil].compact", "nil.foo", *(call[f] if chance(0.2)), *("T.open_up(:y)" if chance(0.1))])} }" }}
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 400)
SemanticsCompare.run("stop-condition-check", opts, least: 6) { |rng| StopConditionCase.new(rng).source }
