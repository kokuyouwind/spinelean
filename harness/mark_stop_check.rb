# frozen_string_literal: true

# 書き換えが置く「対象外」の印を減らした形（組み込みの値と Struct のインスタンス変数・計算した名前のインスタンス変数・クラスを値にした Struct と
# Data の new・`encoding:` などの変換・変換のある pack・strip の引数・キーワードつきの代入のメソッドの send・`&b` を受け取るクラスの関数・
# 継承したクラスのある例外の文面）の、ランダムな差分テスト（docs/decisions/2026-12-29-mark-stops.md）。
#
#   $CRUBY harness/mark_stop_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class MarkStopCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, FrozenError, RuntimeError => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY

  def initialize(rng) = @rng = rng

  def source = HEAD + send(pick(%i[value_ivars value_ivars held_names records records conversions conversions packs packs setters class_blocks class_blocks subclass_errors steps lookups lambdas jumps string_keys]))

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def lines(n, &) = Array.new(n, &).join("\n")

  # --- 組み込みの値と Struct のインスタンス変数 ---

  def value_ivars
    names = [":@a", "\"@b\"", ":@c", "nm"]
    odd = chance(0.3) ? [":a", "3", "nil", "\"@ x\"", "Object.new.class"] : []
    v = -> { pick(%w[xs[0] xs[1] xs[2] xs[3] xs[4] xs[5] xs[6] s st h]) }
    copies = %w[dup clone dup clone itself merge({}) merge({z:\ 1}) compact freeze to_a to_s to_h]
    step = lambda do
      case @rng.rand(9)
      when 0..3 then "try { #{v.call}.instance_variable_set(#{pick(names + odd)}, #{pick(["1", "nil", "[2]", "\"v\"", "(print \"x\"; 3)"])}) }"
      when 4 then "try { #{v.call}.instance_variable_defined?(#{pick(names + odd)}) }"
      when 5 then "try { xs.map { |o| o.instance_variable_get(#{pick(names)}) } }"
      when 6 then "try { y = #{v.call}.#{pick(copies)}; #{pick(["", "y.instance_variable_set(:@b, 9); "])}[y.instance_variable_get(#{pick(names)}), y.instance_variable_defined?(:@b)] }"
      when 7 then "try { #{v.call}.instance_variables }"
      else pick(["s << \"q\"", "st.a = 5 unless st.frozen?", "h[:k] = 1 unless h.frozen?", "p xs[0], xs[2], xs[3]", "s.freeze", "st.freeze", "p st == S.new(1), h == {a: 1}", "xs[3] << 1 unless xs[3].frozen?"])
      end
    end
    <<~RUBY
      S = Struct.new(:a#{", :b" if chance(0.3)})
      D = Data.define(:v)
      class K
        attr_reader :a
        def initialize(a) = @a = a
      end
      nm = "@" + "a"
      s = +"str"
      st = S.new(1)
      h = {a: 1}
      xs = [s, st, h, [1, 2], K.new(#{pick(%w[7 nil])}), #{pick(["D.new(1)", "3", "nil", ":sym", "1.5"])}, #{pick(["S.new(1)", "[]", "+\"\"", "(1..2)"])}]
      #{lines(9) { step.call }}
    RUBY
  end

  # --- 名前を計算したインスタンス変数 ---

  def held_names
    keys = %w[name count own extra late].sample(3, random: @rng)
    ask = -> { pick(["get", "has?"]) + "(#{pick([":#{pick(keys)}", ":own", ":none", "\"#{pick(keys)}\""])})" }
    <<~RUBY
      class Base
        def initialize(h)
          @own = 0
          h.each { |k, v| instance_variable_set("@\#{k}", v) }
        end
        def get(k) = instance_variable_get("@\#{k}")
        def has?(k) = instance_variable_defined?("@\#{k}")
        def own = @own
      end
      class View < Base
        def shown = [@#{keys[0]}, @#{keys[1]}]
      end
      v = View.new({ #{keys.first(2).map { |k| "#{k}: #{pick(%w[1 nil "s" [2]])}" }.join(", ")}#{", own: 5" if chance(0.4)} })
      b = Base.new({ #{keys[2]}: :c })
      p v.shown, v.own, b.own
      #{lines(5) { "try { #{pick(%w[v b])}.#{ask.call} }" }}
      def put(o, i, x) = o.instance_variable_set(:"@slot_\#{i}", x)
      put(v, #{@rng.rand(3)}, 8)
      p (0..2).map { |i| [v, b].map { |o| o.instance_variable_get("@slot_\#{i}") } }
    RUBY
  end

  # --- クラスを値にした new ---

  def records
    args = ["a: 1, b: 2", "b: 2, a: 1", "a: 1", "z: 1", "a: 1, z: 2", "z: 1, y: 2", "a: 1, b: 2, z: 3", "1, b: 2", "1, 2", "1", "1, 2, a: 3", "**h", "**e", "1, **e", "1, 2, **e", "1, **h", "a: (print \"x\"; 1), b: (print \"y\"; 2)"]
    <<~RUBY
      S = Struct.new(:a, :b)
      D = Data.define(:a, :b)
      #{"class P\n  attr_reader :a, :b\n  def initialize(a: 1, b: 2) = (@a = a; @b = b)\nend" if chance(0.5)}
      h = { a: 5, b: 6 }
      e = {}
      def make(k, *a, **o) = k.new(*a, **o)
      ks = [S, D]
      #{lines(4) { "ks.each { |k| try { o = k.new(#{pick(args)}); [o.a, o.b] } }" }}
      #{lines(4) { "try { o = #{pick(["make(#{pick(%w[S D S.itself])}, #{pick(args)})", "(k = #{pick(%w[S D])}; k.new(#{pick(args)}))"])}; [o.a, o.b, o.class] }" }}
    RUBY
  end

  # --- 変換のメソッドを呼ぶところ ---

  def conversions
    conv = lambda do
      ints = pick(["3", "3", "\"x\"", "nil", "1.5", "0"])
      strs = pick(["\"UTF-8\"", "\"a\"", "\"ab\"", "3", "nil", "\"@a\""])
      "O.new(#{pick(%w[1 2 3])}, #{ints}, #{strs})"
    end
    any = -> { pick([conv, conv, conv, -> { "\"a\"" }, -> { "Plain.new" }]).call }
    calls = [
      -> { "+\"abcab\".#{pick(%w[strip lstrip rstrip])}(#{any.call}#{", #{any.call}" if chance(0.4)})" },
      -> { "(q = +\"abcab\"; [q.#{pick(%w[strip! lstrip! rstrip!])}(#{any.call}), q])" },
      -> { "String.new(#{pick(["\"a\", ", "#{any.call}, ", "", ""])}#{["encoding: #{pick([any.call, "\"UTF-8\""])}", "capacity: #{pick([any.call, "3"])}"].sample(1 + @rng.rand(2), random: @rng).join(", ")}).size" },
      -> { "Hash.new(#{pick(["", "4, "])}capacity: #{pick([any.call, "3"])}).size" },
      -> { "(q = +\"abcab\"; [q.#{pick(%w[sub! gsub!])}(#{any.call}, #{any.call}), q])" },
      -> { "{a: 1, b: 2}.#{pick(%w[transform_keys transform_keys!])}(#{pick(["M.new({a: :z})", "M.new(4)", "M.new(nil)", "Plain.new", "{b: :y}"])})#{" { |k| k.to_s }" if chance(0.4)}" },
      -> { "(+\"abcab\").#{pick(%w[sub sub! gsub gsub!])}(#{any.call})#{pick(["", " { \"z\" }"])}" },
      -> { "w.instance_variable_get(#{any.call})" }, -> { "w.instance_variable_defined?(#{any.call})" }, -> { "w.instance_variable_set(#{any.call}, 4)" }, -> { "65.chr(#{any.call})" }
    ]
    <<~RUBY
      class O
        def initialize(n, i, s) = (@n = n; @i = i; @s = s)
        def to_int = (print "i", @n, " "; @i)
        def to_str = (print "s", @n, " "; @s)
      end
      class M
        def initialize(h) = @h = h
        def to_hash = (print "h "; @h)
      end
      class Plain
        def inspect = "plain"
      end
      class W
        def initialize = @a = 5
        def a = @a
      end
      w = W.new
      #{lines(7) { "try { #{pick(calls).call} }" }}
      p w.a
    RUBY
  end

  # --- pack ---

  def packs
    ints = ["I.new(65)", "I.new(66)", "67", "I.new(\"x\")"]
    strs = ["T.new(\"ab\")", "T.new(\"c\")", "\"zz\"", "T.new(4)"]
    # 形と、その要素。ときどき、合わない値・足りない要素・余る要素にする
    call = lambda do |options|
      form, kinds = pick([%w[C i], %w[a s], %w[a* s], %w[A3 s], %w[C2 ii], %w[Ca* is], %w[a*C si], %w[C* iii], %w[N i], %w[m s], %w[CC ii], %w[U i], %w[H2 s], %w[xC i], %w[a2C si], %w[M s]])
      xs = kinds.chars.map { |k| (k == "i" ? ints : strs).then { |v| chance(0.06) ? v.last : v[@rng.rand(3)] } }
      xs.pop if chance(0.05)
      xs << "I.new(1)" if chance(0.1)
      "x = [#{xs.join(", ")}]; x.pack(\"#{form}\"#{options})"
    end
    own = chance(0.5) && "class Own\n  def pack(f, buffer: nil) = [:own, f, buffer]\nend\n"
    options = -> { pick(["", "", ", buffer: +\"q\"", ", buffer: nil", ", buffer: b"]) }
    <<~RUBY
      class I
        def initialize(v) = @v = v
        def to_int = (print "i "; @v)
      end
      class T
        def initialize(v) = @v = v
        def to_str = (print "s "; @v)
      end
      #{own || ""}b = "".b
      #{lines(5) { "try { #{call.call(options.call)} }" }}
      #{lines(3) { "try { x = [#{["[65]", ("Own.new" if own), "[I.new(70)]"].compact.join(", ")}][#{@rng.rand(own ? 3 : 2)}]; x.pack(\"C\"#{options.call}) }" }}
      p b
    RUBY
  end

  # --- 代入のメソッドの send ---

  def setters
    given = ["**h", "**e", "c: 1", "h", "5", "\"c\" => 2", "**h, d: 4"]
    <<~RUBY
      class A
        def x=(v)
          @x = [v]
          :ret
        end
        def x = @x
      end
      class B
        attr_accessor :x
      end
      h = { c: 3 }
      e = {}
      n = ["x="].first
      os = [A.new, B.new]
      #{lines(5) { "os.each { |o| try { o.#{pick(%w[send __send__ public_send])}(#{pick(%w[n n.to_sym n])}, #{pick(given)}) }; p o.x }" }}
    RUBY
  end

  # --- `&b` を受け取るクラスの関数 ---

  def class_blocks
    body = pick(["b ? b.call(#{pick(%w[1 a])}) : [:none, a]", "return [:none, a] unless b; [b.call(a), b.call(2)]", "[a, b.nil?, block_given?]", "yield(a) if b", "b.nil? ? [a] : [1, 2].map { |v| b.call(v) }"])
    params = pick(["a", "a = 4", "a, c = 5", "a = 1, *r"])
    call = -> { pick(["", "1", "1, 2", "1, 2, 3", "nil"]) }
    <<~RUBY
      class C
        def self.f(#{params}, &b)
          #{body}
        end
        def self.g(...) = f(...)
        def self.h(x, &b) = f(x, &b)
      end
      class E < C; end
      class Q
        def f(*a) = [:q, a]
      end
      #{lines(3) { "try { [C, E][#{@rng.rand(2)}].f(#{call.call}) }" }}
      #{lines(3) { "try { C.f(#{call.call})#{pick(["", " { |v| [v, :b] }", " { |v| v.nil? ? :nil : v }"])} }" }}
      try { [C, Q.new][#{@rng.rand(2)}].f(#{call.call}) }
      try { C.#{pick(%w[g h])}(1)#{pick(["", " { |v| [v] }"])} }
      pr = proc { |v| [:pr, v] }
      try { C.f(3, &#{pick(%w[pr nil pr])}) }
    RUBY
  end

  # --- 継承したクラスのある例外の文面 ---

  def subclass_errors
    calls = ["1 + nil", "\"a\" + nil", "\"a\" + 1", "[1] + 5", "[1] + \"s\"", "1 + \"s\"", "{a: 1}.merge(4)", "{a: 1}.merge([1])", "[1].first(\"x\")", "\"ab\".center(\"x\")", "[1].concat(3)", "nil + 1", "[3, \"a\"].sort", "[[1], \"text\"].transpose", "\"a\".freeze << \"b\"", "[1].freeze << 2"]
    made = { "L" => ["L.new", "L.new([1])"], "T" => ["T.new", "T.new(\"q\")"], "H" => ["H.new"] }
    ks = made.keys.sample(1 + @rng.rand(2), random: @rng)
    use = ks.map { |k| "v#{k} = #{pick(made[k])}; p v#{k}.class, v#{k}.size" }
    <<~RUBY
      #{ks.map { |k| "class #{k} < #{{ "L" => "Array", "T" => "String", "H" => "Hash" }[k]}; def tag = :#{k.downcase}; end" }.join("\n")}
      #{lines(4) { "try { #{pick(calls)} }" }}
      #{use.join("\n")}
      #{lines(4) { "try { #{pick(calls)} }" }}
    RUBY
  end

  # --- step のキーワード ---

  def steps
    kw = ["to: 5", "by: 2, to: 7", "to: 7, by: 2", "foo: 1", "foo: 1, bar: 2", "to: 4, foo: 1", "by: (print \"b\"; 2), to: (print \"t\"; 6)"]
    <<~RUBY
      class Walk
        def step(to: 1, by: 1) = [:walk, to, by]
        def go = step(by: 2, to: 3)
      end
      def run(o, n) = o.step(by: n, to: 6)
      p Walk.new.go
      #{lines(4) { "try { #{pick(["1", "2.0", "(print \"r\"; 1)", "Walk.new", "[1, 2][0]"])}.step(#{pick(kw)})#{pick([".then { |x| x.is_a?(Array) ? x : x.to_a }", ".then { |x| x.is_a?(Array) ? x : x.first(2) }"])} }" }}
      try { r = []; #{pick(["1", "[1, 2][0]"])}.step(#{pick(kw)}) { |x| r << x }; r }
      try { run(#{pick(["1", "Walk.new"])}, 2).then { |x| x.is_a?(Array) ? x : x.to_a } }
    RUBY
  end

  # --- const_get のモジュール ---

  def lookups
    <<~RUBY
      module Reg
        LIST = [+"a"]
        def self.tag = :reg
      end
      module Other
        LIST = [1.5]
        def self.tag = :other
      end
      class Kl
        LIST = [:k]
        def self.tag = :kl
      end
      def look(n) = Object.const_get(n)
      #{lines(5) { "try { #{pick(["look(\"#{pick(%w[Reg Other Kl None])}\").tag", "(k = \"#{pick(%w[Reg Other Kl])}\"; Object.const_get(k)::LIST << 1)", "look(#{pick(%w[:Reg "Kl"])})", "Object.const_defined?(#{pick(%w["Reg" :None])})"])} }" }}
      p Reg::LIST, Other::LIST, Kl::LIST
    RUBY
  end

  # --- Hash を渡す lambda ---

  def lambdas
    given = ["5, {k: 2}", "5", "5, {}", "5, k: 2", "h", "5, h", "[1, 2]", "1, 2, 3", "", "*[5, h]"]
    head, shown = pick([["a, k = 9", "a, k"], ["a, *r", "a, r"], ["a = 1, k: 4", "a, k"], ["a, b", "a, b"], ["*r, k: 3", "r, k"], ["a, **o", "a, o"]])
    <<~RUBY
      l = ->(#{head}) { [#{shown}] }
      m = proc { |a, k = 7| [a, k] }
      h = { k: 3 }
      #{lines(4) { "try { l.call(#{pick(given)}) }" }}
      #{lines(3) { "try { m.call(#{pick(given)}) }" }}
      try { l.nope }
    RUBY
  end

  # --- String を継承したクラスの値が Hash のキーになる形 ---

  def string_keys
    made = ["[[k, 1], [q, 2]].to_h", "[q, k].to_h { |x| [x, 1] }", "Hash[k, 1]", "{ a: 1, b: 2 }.transform_keys { |x| x == :a ? #{pick(%w[k q])} : \"z\" }", "{ a: k, b: q }.invert", "{ q => 1 }.to_h", "[[q, k]].to_h", "[q].zip([k]).to_h", "{ \"m\" => k }"]
    <<~RUBY
      class Key < String
        def tag = :key
      end
      k = Key.new("#{pick(%w[a q z])}")
      q = +"q"
      #{lines(5) { "try { h = #{pick(made)}; [h, h.keys.map { |x| x.class }, h.values.map { |x| x.class }] }" }}
      p k.tag, k.class, q.class
    RUBY
  end

  # --- to_int の中から外のメソッドを終わらせる Proc ---

  def jumps
    <<~RUBY
      class Z
        define_method(:to_str) { "z" }
      end
      class Calls
        def initialize(pr) = @pr = pr
        def to_int
          @pr.call
        end
        #{"def to_i = 7" if chance(0.8)}
      end
      def run
        pr = #{pick(["proc { return :returned }", "proc { 5 }", "lambda { return 6 }", "proc { nil }", "proc { return :returned }"])}
        x = #{pick(["Integer(Calls.new(pr))", "[1, 2, 3].first(Calls.new(pr))", "Integer(Calls.new(pr), exception: false)", "Integer(\"4\")"])}
        [:after, x]
      end
      try { run }
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("mark-stop-check", opts, least: 6) { |rng| MarkStopCase.new(rng).source }
