# frozen_string_literal: true

# 引数とブロックの残りの形（どこへ行くかわからない Proc の必須でない引数・`raise` の書き方・Proc に渡すブロックの `break`・引数の並び・
# each が渡す値の数の決まらない Enumerable・だれもブロックを渡さない `&b`・`class_eval` の値・`next 1, k: 2`）の、ランダムな差分テスト
# （docs/decisions/2026-12-29-block-shapes.md）。
#
#   $CRUBY harness/block_shape_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class BlockShapeCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, FrozenError, RangeError, LocalJumpError, RuntimeError => e
      puts "\#{e.class}: \#{e.message.lines.first.to_s.chomp}"
    end

  RUBY
  VALUES = ["1", "nil", "[4, 5]", "[6]", "[]", ":s", '"t"', "{ k: 1 }", "[[7, 8], 9]", "false"].freeze

  def initialize(rng) = @rng = rng

  # break を throw にする段は、例外をまとめて受けるファイルでは働かない
  PLAIN_HEAD = "def try = p(yield)\n\n"

  # 書き換えが足す文の呼ぶメソッドを、定義し直すか、値にいつも答えるもの
  HOSTILE = [
    "class Integer\n  def is_a?(k) = true\nend\n", "class Array\n  def drop(n) = [:dropped]\nend\n", "class Array\n  def take(n) = [:taken]\nend\n", "class Array\n  def size = 1\nend\n", "class NilClass\n  def nil? = false\nend\n",
    "class Hash\n  def empty? = true\n  def merge(*) = { m: 1 }\nend\n", "class Object\n  def is_a?(k) = false\nend\n", "class Proc\n  def call(*xs) = :own_call\nend\n", "class Array\n  def <<(x) = self\nend\n", "class Class\n  def ===(x) = true\nend\n",
    "class Symbol\n  def ==(x) = true\nend\n", "module Kernel\n  def catch(*) = :own_catch\nend\n", "class Array\n  def each = :own_each\nend\n", "def proc = :own_proc\n", "def raise(*) = :own_raise\n", "class Array\n  def concat(*) = :own_concat\nend\n",
    "class Integer\n  def ==(o) = false\nend\n", "class Array\n  def [](i) = :own_at\nend\n", "class Object\n  def method_missing(m, *xs) = [:missing, m]\n  def respond_to_missing?(*) = true\nend\n", "class Array\n  def to_a = [:own]\n  def to_ary = [:own]\nend\n",
    "class Integer\n  def +(o) = 100\nend\n", "class Object\n  def tap = :own_tap\n  def itself = :own_itself\nend\n", "class Object\n  def instance_eval(*) = :own_eval\n  def instance_exec(*) = :own_exec\nend\n", "class Integer\n  def nil? = true\nend\n"
  ].freeze

  def source
    kind = pick([method(:procs), method(:procs), method(:raises), method(:breaks), method(:walks), method(:walks), method(:walks), method(:unblocked), method(:shapes), method(:small)])
    (kind.name == :breaks ? PLAIN_HEAD : HEAD) + (chance(0.1) ? pick(HOSTILE) : "") + kind.call
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &)
  def values(max = 3) = times(@rng.rand(max + 1)) { pick(VALUES) }.join(", ")

  # --- どこへ行くかわからない Proc ---

  def shape
    pick([["a, b = 2", "[a, b]"], ["a, b = a, *c", "[a, b, c]"], ["*a", "a"], ["a, *b", "[a, b]"], ["a, (b, c), d = 3", "[a, b, c, d]"], ["a = 1, *b, c", "[a, b, c]"], ["a", "a"], ["a, b", "[a, b]"], ["a, b, &q", "[a, b]"], ["a, &q", "a"], ["(a, b), c = 0", "[a, b, c]"], ["a,", "a"],
          ["a = (puts :d; 5)", "a"], ["*a, b", "[a, b]"], ["a, b = 1, c = b", "[a, b, c]"]])
  end

  def maker
    ps, body = shape
    body = "(return #{body} if #{pick(%w[true false])}; #{body})" if chance(0.08)
    body = "(next #{body} if a.nil?; :late)" if chance(0.15) && ps.match?(/\Aa\b/)
    pick(["proc { |#{ps}| #{body} }", "proc { |#{ps}| #{body} }", "lambda { |#{ps}| #{body} }", "->(#{ps.delete_suffix(",")}) { #{body} }", "keep { |#{ps}| #{body} }", "Box.new.hold { |#{ps}| #{body} }", "Box.kept { |#{ps}| #{body} }"])
  end

  def used(f)
    pick(["#{f}.call(#{values})", "#{f}.call(#{values})", "#{f}.(#{values})", "#{f}[#{values}]", "#{f}.yield(#{values})", "[[1, 2], [3], 4].map(&#{f})", "{ z: 1 }.map(&#{f})", "give(#{f}) { |g| g.call(#{values}) }", "pass(&#{f})", "each_two(&#{f})", "#{f}.lambda?",
          "#{f}.call(*[#{values}])", "#{f}.arity", "#{f}.parameters", "[3, 4].each_with_index.map(&#{f})", "#{f}.curry.call(1)", "Box.new.instance_exec(#{values}, &#{f})".sub("(, ", "("), "(#{f} >> ->(x) { [x] }).call(1)", "[[1, 2]].each_with_object(:m).map(&#{f})",
          "#{f}.then { |g| g.call(#{values}) }", "#{f}.dup.call(1)", "#{f}.call([1, 2], **{})", "#{f}.call([1, 2], **NONE)", "Box.new.run(#{values.empty? ? 0 : values}, &#{f})", "Pair.new(1, 2).then(&#{f})", "#{f}.call(Pair.new(3, 4))"])
  end

  def procs
    <<~RUBY
      Pair = Struct.new(:l, :r)#{" { def to_ary = [l, r] }" if chance(0.15)}
      NONE = {}
      def keep(&b) = b
      def give(f) = yield(f)
      def pass(&b) = b.call(1, 2)
      def each_two = [yield(1, 2), yield([3, 4]), yield]
      class Box
        def hold(&b) = b
        def self.kept(&block) = [block][0]
        def run(*xs, &b) = b.call(*xs)
      end
      fs = [#{times(2 + @rng.rand(2)) { maker }.join(", ")}]
      #{times(5) { "try { #{used("fs[#{@rng.rand(3)} % fs.size]")} }" }.join("\n")}
      #{"f = #{maker}\ntry { #{used("f")} }" if chance(0.5)}
    RUBY
  end

  # --- raise ---

  def raises
    r = lambda do
      pick(["raise(cause: #{pick(["nil", "RuntimeError.new(\"q\")", "$!"])})", "raise(x: (puts :x; 1))", "raise(cause: nil, y: 2)", "raise(**{})", "raise(**h)", "raise(**h, z: 1)", "raise(*a)", "raise(*a)", "fail(*[TypeError])", "fail(*[TypeError.new(\"t\")])", "throwing(ArgumentError, \"b\")", "throwing(\"b\") { 1 }",
            "raise(*[Odd, \"3\"])", *(["raise(*nil)"] if chance(0.2))])
    end
    h = pick(["{}", "{ cause: nil }", "{ cause: ArgumentError.new(\"c\") }", "{ a: 1 }", "{ \"cause\" => 1 }"])
    a = pick(["[\"m\"]", "[ArgumentError, \"m\"]", "[ArgumentError]", "[3]", "[]", "[TypeError.new(\"o\"), \"n\"]"])
    own = pick(["", "", "", "class Hash\n  def empty? = true\nend\n", "class Array\n  def size = 9\nend\n", "class Own\n  def raise(*x, **k) = [x, k]\n  def run = raise(cause: 1)\nend\np Own.new.run\n"])
    <<~RUBY
      class Odd < StandardError#{"\n  def initialize(n = 0) = super(\"odd\#{n}\")" if chance(0.1)}
      end
      #{own}h = #{h}
      a = #{a}
      def throwing(*xs, &b) = raise(*xs, &b)
      def shield
        yield
      rescue StandardError => e
        p [e.class, e.message, e.cause.class]
      end
      #{times(4) { x = r.call; "shield { #{chance(0.3) ? "begin; Integer(\"z\"); rescue ArgumentError; #{x}; end" : x} }" }.join("\n")}
      try { #{pick(["NoMethodError.new(\"m\", :f, [1, 2]).args", "NameError.new(\"m\", :f).name", "NoMethodError.new(\"m\", :f).args", "NoMethodError.new(\"m\", :g, [], true).private_call?"])} }
    RUBY
  end

  # --- Proc に渡すブロックの break ---

  def breaks
    out = -> { pick(["break x", "(break)", "(break x, 2)", "break [x]", "next x", "break *[x, 1]", "x + 1"]) }
    f = pick(["proc { |v, &k| k.call(v) }", "proc { |v, &k| [k.call(v), k.call(v + 1)] }", "proc { |v, &k| begin; k.call(v); ensure; puts :in; end }", "lambda { |v, &k| k.call(v) + 1 }", "proc { |v, &k| [5, 6].each { |i| k.call(i) }; v }"])
    <<~RUBY
      def once(b, n = 1) = p(b.call(n) { |x| #{out.()} if x > #{@rng.rand(3)}; :fell })
      def deep(b, n) = n == 0 ? b.call(9) { |x| #{out.()} } : [deep(b, n - 1), b.call(n) { |x| #{out.()} }]
      def loops(b) = [1, 2, 3].map { |i| b.call(i) { |x| #{out.()} } }
      f = #{f}
      try { once(f) }
      try { once(f, 3) }
      try { deep(f, #{1 + @rng.rand(2)}) }
      try { loops(f) }
      try { f.call(2) { |x| [1, 2].each { |y| break y if y == x }; #{out.()} } }
    RUBY
  end

  # --- each が渡す値の数の決まらない Enumerable ---

  STEPS = ["yield 1", "yield 2, 3", "yield", "yield [4, 5]", "yield nil", "yield(*[6, 7])", "puts :step", "yield 0, 1, 2", "@xs.each { |x| yield x }", "@xs.each_with_index { |x, i| yield x, i }", "return if @xs.empty?", "r = yield(8, 9)"].freeze
  ASKS = ["to_a", "map { |x| x }", "map { |x, y| [y, x] }", "map { |*x| x }", "select { |x| x }", "select { |x, y| y }", "reject { |x, y| y }", "count", "count { |x, y| y }", "include?([2, 3])", "include?(1)", "first", "first(2)", "find { |x, y| y }", "find_index { |x, y| y }", "any?", "all?",
          "none? { |x, y| y }", "any? { |x| x }", "take(2)", "drop(1)", "each_with_index.to_a", "each_with_index { |x, i| p [x, i] }.class", "each_with_object([]) { |x, m| m << x }", "partition { |x, y| y }", "group_by { |x| x.class }", "each_entry { |x| p x }.class",
          "flat_map { |x, y| [x, y] }", "filter_map { |x, y| y }", "take_while { |x| x }", "drop_while { |x| x }", "entries", "detect { |x| x == [4, 5] }", "zip([1])", "map { |x| break x if x.is_a?(Array) }", "each_slice(2).to_a", "uniq", "inject { |a, b| [a, b] }",
          "sort_by { |x| x.to_s }", "min_by { |x| x.to_s }", "map(&:class)", "select(&:nil?)", "map(&proc { |x, y| y })", "each { |x| x }.class", "sum { |x| x.to_s.size }", "tally", "is_a?(Enumerable)", "reverse_each { |x| p x }.class", "collect { |x, y = 7| [x, y] }"].freeze

  def walks
    ps = pick(["", "", "(n = 2)", "(&b)", "(n = 1, m = n)"])
    steps = times(1 + @rng.rand(4)) { pick(STEPS) }
    steps.map! { |s| s.gsub("yield", "b.call").sub(/b\.call(?!\()\s*(.*)\z/) { $1.empty? ? "b.call" : "b.call(#{$1})" } } if ps == "(&b)"
    steps.push(pick(["self", ":done", "nil"])) if chance(0.6)
    own = pick(["", "", "  def map = :own_map\n", "  def first(n = 1) = :own_first\n", "  def to_a = [:own]\n", "  def size = count\n", "  def heads = first(2)\n", "  def each_pair = each { |x, y| yield y, x }\n"])
    mix = pick(["include Enumerable", "include Enumerable", "include Enumerable", *(["include Enumerable, Comparable"] if chance(0.2)), "include Walking"])
    <<~RUBY
      #{"module Walking\n  include Enumerable\nend\n" if mix.end_with?("Walking")}class Walk
        #{mix}
        def initialize(xs) = @xs = xs
        def each#{ps}
          #{steps.join("\n    ")}
        end
      #{own}end
      #{"class Kid < Walk\n  #{pick(["def each = super", "def kid = map { |x| x }", "def select = :kid", ""])}\nend\n" if chance(0.25)}w = #{chance(0.2) ? "Walk.new([])" : "Walk.new([1, 2])"}
      #{times(4) { ask = pick(ASKS); chance(0.06) ? "try { [*w] }" : "try { w.#{ask} }" }.join("\n")}
      #{"for x in w do p x end" if chance(0.15)}
      #{"try { #{pick(["w.size", "w.heads", "w.each_pair { |x, y| p [x, y] }.class", "w.each.class"])} }" if chance(0.3)}
    RUBY
  end

  # --- だれもブロックを渡さない `&b` と `...` ---

  def unblocked
    body = -> { pick(["[x, b]", "b ? b.call(x) : [x]", "(b ||= proc { 3 }; b.call)", "[x, b.nil?, block_given?]", "sink(x, &b)", "Own.make(x, &b)", "(b = x if b.nil?; b)", "[x].map { |y| b ? 1 : y }"]) }
    <<~RUBY
      def sink(x, &b) = b ? [:block, x] : [:none, x]
      class Own
        def self.make(x = 0, &b) = #{body.().sub(/\bOwn\.make/, "sink")}
        def initialize(x = 5, &b) = (@x = #{body.().gsub("Own.make", "sink")})
        def f(x, &b) = #{body.()}
        def show = @x
        def g(x = 1, &#{pick(["b", "b", ""])}) = f(x#{pick(["", ", &nil", ""])})
      end
      class Kid < Own
        #{pick(["def initialize(...) = super", "def f(x, &b) = super", "def f(...) = super", "def g(*) = super", ""])}
      end
      def fw(...) = target(...)
      def target(*a, **k) = [a, k, block_given?]
      #{times(6) { "try { #{pick(["Own.make(1)", "Own.new.show", "Own.new(2).f(3)", "Kid.new(4).f(6)", "Kid.new(7).show", "Kid.new.g(8)", "fw(1, 2)", "fw({ a: 1 })", *(["fw(1, k: 2)"] if chance(0.5)), "fw", "fw(**{})", "sink(9)", *(["sink(9) { 1 }", "Own.new.f(1) { |x| [x] }"] if chance(0.3)), "Own.new { 1 }.show"])} }" }.join("\n")}
    RUBY
  end

  # --- 引数の並び ---

  def shapes
    ps = pick(["_a, _a", "_a, _b, _a", "_a, *_a", "_a, &_a", "_a, k: 1", "_a = 1, _b = _a", "_a, _b = 2, *_c, d: 4, **_e", "(_a, _b), _c", "", "_a, (_b, _a)", "_a = 1, _a = 2"])
    lines = [
      -> { "f = #{pick(["proc", "lambda"])} { |#{ps}| #{ps[/_a/] || 1} }\ntry { f.parameters }\ntry { f.call(1, 2) }\ntry { f.arity }" },
      -> { "try { #{pick(%w[proc lambda])} { #{pick(%w[_1 it _1+_2 [_2]])} }.parameters }" },
      -> { "def rep(#{ps}) = #{ps[/_a/] || 1}\ntry { rep(3, 4) }\ntry { rep(5) }\n#{"try { method(:rep).parameters }" if chance(0.3)}" },
      -> { "def cap(s, a = #{pick(["(s =~ /b(.)/)", "s[/b(.)/]", "s.match?(/b/)"])}, b = #{pick(["$1", "$~ && $~[0]", "$1.to_s"])}#{pick(["", ", *r", ", k: 3"])}) = [a, b, #{pick(["$1", "1"])}]\ntry { cap(\"abc\") }\ntry { cap(\"zz\") }\ntry { cap(\"abd\", 1) }\n\"bq\" =~ /b(.)/\ntry { cap(\"xy\", 1) }" },
      -> { "try { [[1, 2], [3, 4]].map { |#{pick(["_a, _a", "_a, _b, &_c", "(_a, _b), _a", "_a, &_b"])}| _a } }" }
    ]
    times(3) { pick(lines).call }.join("\n") + "\n"
  end

  # --- 小さな形 ---

  def small
    lines = [
      -> { "xs = [3, 1, 2]\ntry { xs.map!.with_index#{pick(["", "(1)", "(nil)"])} { |x, i| #{pick(["x * i", "xs.dup", "(break i if i == 1; x)", "(next 0 if i == 1; x)", "[x, i]"])} } }\ntry { xs }" },
      -> { "ys = #{pick(["[1, 2, 3]", "{ a: 1, b: 2 }", "[1, 2].freeze"])}\ntry { ys.#{pick(%w[select! reject! filter!])}.each { |*x| x.last > 1 } }\ntry { ys }" },
      -> { "zs = [[1, 2], [3, 4]]\ntry { zs.map!.each_with_index { |(a, b), i| a + b + i } }" },
      -> { "try { #{pick(["5", "[1]", "Tapped.new"])}.tap(#{pick(["1", "1, 2", "(puts :arg; 1)"])}) { |x| x } }" },
      -> { "try { Space::Inner.class_eval { #{pick(["hello", "@k = 3", "[self, hello]", "next hello if true; 1", "self"])} } }\ntry { Space::Inner.class_exec(#{pick(%w[1 2])}) { |n| [n, hello] } }\ndef inside = Space::Inner.class_eval { hello }\ntry { inside }" },
      -> { "g = ->(h) { next 1, k: 2, **h }\ntry { g.call({}) }\ntry { g.call({ z: 1 }) }" },
      -> { "def many(*a, **k) = (return *a, #{pick(["x: 2", "**k"])})\ntry { many }\ntry { many(1, y: 3) }" },
      -> { "buf = +\"ab\"\ntry { [65].pack(\"C\", **#{pick(["{ buffer: buf }", "{}", "{ buffer: nil }", "{ buf: 1 }", "{ buffer: 3 }", "{ buffer: buf, z: 1, y: 2 }"])}) }\ntry { buf }" },
      -> { "class Rec\n  attr_reader :v\n  def initialize(v:, w: 1) = @v = [v, w]\nend\nv = 1\nw = 2\ntry { Rec.new(v:).v }\ntry { Rec.new(w:, v:).v }" },
      -> { "e = #{pick(["(1..5).slice_when { |a, b| b.odd? }", "(1..6).chunk(&:even?)", "(1..4).chunk_while { |a, b| b != 3 }"])}\ntry { e.next }\ntry { e.next }\ntry { e.to_a }" },
      -> { "try { [1, 2].map(&(proc { |x, y = 3| [x, y] }.itself)) }" }
    ]
    <<~RUBY
      class Tapped
        #{pick(["", "def tap(n) = yield(n)"])}
      end
      module Space
        class Inner
          def self.hello = "hi \#{self}"
        end
      end
      #{times(3) { pick(lines).call }.join("\n")}
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("block-shape-check", opts, least: 6) { |rng| BlockShapeCase.new(rng).source }
