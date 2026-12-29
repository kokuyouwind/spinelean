# frozen_string_literal: true

# フックの本体（`base.class_eval`・`base.extend(M)`）・条件の中の定義・いつも開く組み込みのクラス・モジュールの値・入れ子の名前を使う
# 演算子の、ランダムな差分テスト（docs/decisions/2026-12-30-hook-and-body-stops.md）。
#
#   $CRUBY harness/hook_body_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class HookBodyCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, FrozenError => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY
  # 動くまで決まらないように見える条件
  YES = ["ARGV.empty?", "!ARGV.any?", "ARGV.size < 100", "ENV[\"SPINELEAN_UNSET\"].nil?"].freeze
  NO = ["ARGV.any?", "ENV[\"SPINELEAN_UNSET\"]", "ARGV.size > 100"].freeze

  def initialize(rng) = @rng = rng

  def source = HEAD + send(pick(%i[hooks hooks hooks conditional conditional opened values values spaces spaces reopened parents sends mixins]))

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def some(xs, n) = Array.new(n) { pick(xs) }
  def lines(xs) = xs.join("\n")
  def indent(text, by = 2) = text.lines.map { " " * by + _1 }.join
  def tries(xs, n) = lines(some(xs, n).map { |x| "try { #{x} }" })
  def condition = chance(0.75) ? pick(YES) : pick(NO)

  # --- フック ---

  def hooks
    mods = %w[Tags Limits].first(1 + @rng.rand(2))
    how = mods.to_h { |m| [m, pick(%w[included included extended])] }
    bodies = mods.map { |m| hook_module(m, how[m]) }
    classes = %w[Post Page Note].map do |c|
      own = some(["def size = 7", "def label = \"own \#{super}\"", "def label = :own", "def self.kind = :own", "@seen = :before", "attr_reader :v"], @rng.rand(3)).uniq
      uses = mods.select { chance(0.8) }.map { |m| "#{how[m] == "included" ? "include" : "extend"} #{m}" }
      up = c == "Note" && chance(0.4) ? " < Post" : ""
      up = " < #{pick(%w[Hash Array])}" if up.empty? && chance(0.1)
      "class #{c}#{up}\n#{indent(lines((own + uses).shuffle(random: @rng)))}\nend"
    end
    asks = %w[Post Page Note].flat_map do |c|
      ["#{c}.tags", "#{c}.kind", "#{c}.new.label", "#{c}.new.old_size", "#{c}.seen", "#{c}.respond_to?(:tags)", "#{c}.new.note(2)", "#{c}.tags << 3; #{c}.tags", "#{c}.new.size",
       "#{c}.new.respond_to?(:note)", "#{c}.limit"]
    end
    asks.reject! { |a| (m = a[/\.(old_size|seen|limit|tags|kind|note)\b/, 1]) && !bodies.join.match?(/(?:def (?:self\.)?|:)#{m}\b/) }
    lines([*bodies, *classes, tries(asks, 7)]) + "\n"
  end

  def hook_module(name, hook)
    inner = "module ClassMethods\n  attr_accessor #{pick([":tags", ":limit", ":tags, :limit"])}\n  def kind = #{chance(0.2) ? "name" : ":#{name}"}\nend"
    evaled = some(["def note(x) = [x, :#{name}]", "@seen = \"#{name}\"", "def self.seen = @seen", *(["alias_method :old_size, :size", "alias_method :old_label, :label"] if hook == "included"), "attr_accessor :v",
                   "if #{condition}\n  def self.limit = :#{name}\nend", "def self.kind = \"#{name}:\#{self}\"", "@tags = []", "define_method(:made) { self.class.name }"], 1 + @rng.rand(4)).uniq
    acts = [("super" if chance(0.2)), (chance(0.4) && inner.include?(":tags") ? "base.extend(ClassMethods)\nbase.tags = []" : ("base.extend(ClassMethods)" if chance(0.5))),
            ("base.class_eval do\n#{indent(lines(evaled))}\nend" if chance(0.7)), ("base.instance_variable_set(:@seen, #{pick([":set", "[1]", "nil"])})" if chance(0.2)),
            ("puts \"#{name} in \#{base}\"" if chance(0.4))].compact
    acts = acts.shuffle(random: @rng) if chance(0.3)
    acts << "puts :#{name}" if acts.empty?
    "module #{name}\n#{indent(inner)}\n  def self.#{hook}(base)\n#{indent(lines(acts), 4)}\n  end\n  def label = :#{name}\n  def size = 3\nend"
  end

  # --- 条件の中の定義 ---

  def conditional
    names = %w[f g h]
    defs = ->(c) { some(names, 1 + @rng.rand(3)).map { |n| maybe("def #{pick(["", "", "self."])}#{n}(*a) = #{pick(["[:#{c}, *a]", "[:#{c}, @v]", "(@v = a)", "[:#{c}, self.class]"])}") } }
    up = chance(0.5) ? " < A" : ""
    asks = %w[A B].flat_map { |c| names.flat_map { |n| ["#{c}.new.#{n}", "#{c}.#{n}", "#{c}.new.#{n}(1)", "o = #{c}.new; o.f(2); o.g", "#{c}.f(3); #{c}.g"] } }
    first, second, again = %w[a b a2].map { |c| lines(defs.call(c)) }
    # どこにも定義のないクラスの関数は、意味論の対象外
    asks.reject! { |a| (c, f = a.match(/\A([AB])\.([fgh])/)&.captures) && !(c == "A" ? first + again : second).include?("self.#{f}") }
    <<~RUBY
      class A
      #{indent(first)}
      end
      class B#{up}
      #{indent(second)}
      end
      #{tries(asks, 5)}
      class A
      #{indent(again)}
      end
      #{tries(asks, 5)}
    RUBY
  end

  def maybe(code)
    case @rng.rand
    when 0...0.3 then code
    when 0.3...0.6 then "#{code} if #{condition}"
    when 0.6...0.8 then "#{pick(%w[if unless])} #{condition}\n  #{code}\nend"
    else "if #{condition}\n  #{code}\nelse\n  #{code.sub("[:", "[:else, :")}\nend"
    end
  end

  # いつも開く組み込みのクラスの中の、条件つきの def
  def opened
    c, made = pick([["Array", "[1, 2]"], ["Hash", "{ a: 1 }"], ["String", "+\"ab\""]])
    k = pick(%w[Module Class])
    <<~RUBY
      class #{c}
      #{indent(lines([maybe("def mark(v) = (@mark = v)"), maybe("def marked = @mark"), maybe("def mark_or(d) = (@mark || d)")]))}
      end
      class Target; end
      #{pick(["if", "unless"])} #{condition}
        class #{k}
          def shown(m, &block) = (block ? "\#{name}.\#{m} block" : "\#{name}.\#{m}")
        end
      end
      x = #{made}
      #{tries(["x.mark(:q)", "x.marked", "x.mark_or(0)", "#{made}.marked", "#{made}.mark_or(5)", "x.mark(nil); x.mark_or(1)", "Target.shown(:a)", "Target.shown(:b) { 1 }", "x.dup.marked"], 8)}
    RUBY
  end

  # --- モジュールの値 ---

  def values
    asks = ["k = [Prog, 123, \"s\", Shape][ARGV.size + #{@rng.rand(4)}]; k.respond_to?(:const_defined?) && k.const_defined?(:NAME)",
            "[Prog, Shape].map { |m| m.instance_methods(false) }", "[Prog, Shape, 1].map { |m| m.is_a?(Module) }", "[Prog, nil].compact.map(&:name)",
            "a.any?(#{pick(pats)})", "a.all?(#{pick(pats)})", "a.none?(#{pick(pats)})", "a.one?(#{pick(pats)})", "h.any?(#{pick(["Array", "[:a, 1]", "Enumerable", "Comparable"])})",
            "a.grep(#{pick(pats)})", "case a.first when #{pick(pats)} then :yes else :no end", "[Shape, nil][ARGV.size].new.greet", "([nil, Shape][ARGV.size].new)", "[Shape, Prog][ARGV.size].superclass",
            "[Prog, Shape][ARGV.size].superclass", "{ Prog => 1 }[Prog]", "[Prog, Shape].index(Shape)", "Prog.to_s + Shape.name", "[Prog, Shape].first == Prog"]
    <<~RUBY
      module Prog
        NAME = "prog"
        def greet = "hi \#{self.class}"
      end
      class Shape
        include Prog
        include Comparable
        def <=>(o) = 0
      end
      a = [#{pick(["[3, 1, \"a\"]", "[1, 2.5]", "[]", "[nil, :b]", "[Shape.new, 1]"])}, 5][0]
      h = [{ a: 1, b: 2 }, 5][0]
      #{tries(asks, 3)}
    RUBY
  end

  def pats = %w[Integer Comparable Enumerable Kernel Prog Shape String 1..2 nil 3 Numeric Float]

  # --- 入れ子の名前を使う演算子 ---

  def spaces
    leaf = pick(%w[C Table])
    asks = ["\"%s\" % [S::#{leaf}.new.name]", "\"%05d\" % S::#{leaf}::K", "S::#{leaf}.new + 1", "S::#{leaf}.name + \"!\"", "S::#{leaf}.name.to_sym", "\"\#{S::#{leaf}}\" + \"x\"", "S::#{leaf}.new.k", "S::#{leaf}.own", "S::D.new.is_a?(S::#{leaf})",
            "S::D.new.k", "T::#{leaf}.new.k", "format(\"%s\", S::D)", "[S::D.name] + [1]", "S::D.name.sub(\"::\", \"%\")", "S::D::RE.match?(\"ab\")", "S::#{leaf}::K + 1", "\"%s\" % S::#{leaf}", "(S::D.name + S::#{leaf}.name).size",
            "case T::#{leaf}.new when S::#{leaf} then :s when T::#{leaf} then :t end", "defined?(S::#{leaf}::K)", "S.const_get(:#{leaf}).name"]
    <<~RUBY
      #{pick(["class #{leaf}\n  K = 0\n  def k = [:top, K]\nend", "K = 9", ""])}
      module S
        class #{leaf}
          K = 7
          def +(o) = "\#{self.class}+\#{o}"
          def k = K
          def name = "n\#{K}"
          def self.own = [name, K]
        end
        class D < #{leaf}
          RE = /a\#{K}?/
          #{pick(["K = 8", "def k = [super, K]", "", "def self.own = super + [K]"])}
        end
      end
      module T
        class #{leaf}
          def k = #{pick(["K", ":t", "S::#{leaf}::K"])}
        end
      end
      #{tries(asks, 7)}
    RUBY
  end

  # 開き直したクラスの関数・メソッドを呼ぶ、module_function の写し
  def reopened
    single = chance(0.5)
    d = ->(v) { single ? "def self.v = #{v}" : "def v = #{v}" }
    call = single ? "K.v" : "K.new.v"
    <<~RUBY
      class K
        #{d.call(1)}
      end
      module U
        #{pick(["module_function\n  def b = #{call}\n  def c = [b, #{call}]", "def b = #{call}\n  def c = [b]\n  module_function :b, :c", "def self.b = #{call}\n  def self.c = b"])}
      end
      try { U.b }
      #{pick(["class K\n  #{d.call(2)}\nend", single ? "def K.v = 2" : "class K\n  #{d.call(3)}\n  def w = v\nend"])}
      try { U.b }
      try { U.c }
      #{pick(["class Q < K\n  #{d.call(4)}\nend\ntry { Q.#{single ? "v" : "new.v"} }", ""])}
      try { #{call} }
    RUBY
  end

  # 条件の中のクラスを、同じ名前のクラスがあるモジュールの中で継承する
  def parents
    yes = condition
    <<~RUBY
      if #{yes}
        class B
          def who = :top
        end
      end
      #{pick(["", "try { B.new.who }"])}
      module Outer
        class H < B; end
      end
      module Outer
        class B
          def who = :outer
        end
        #{pick(["class L < B; end", ""])}
      end
      #{tries(["Outer::H.superclass", "Outer::H.new.who", "Outer::B.new.who", "B.new.who", "Outer::B.superclass", "Outer::H.superclass == B"], 4)}
    RUBY
  end

  # 上のクラスと下のクラスが、同じモジュールを混ぜる
  def mixins
    up, low = Array.new(2) { some(["include L", "include K", "include J"], @rng.rand(3)).uniq }
    <<~RUBY
      module L; def size = 3; def tag = :l; end
      module K; include L; def k = [size]; end
      module J; def size = 5; end
      class P
        #{lines((up + some(["def size = 7", "def tag = :p"], @rng.rand(2))).shuffle(random: @rng))}
      end
      #{"class Q < P; end" if (mid = chance(0.3))}
      class N < #{mid ? "Q" : "P"}
        #{lines(low)}
        #{pick(["alias_method :old, :size", "alias old size", "def size = [super]", "def old = size", "def tag = [size, super]", ""])}
      end
      #{"class P; include #{pick(%w[L K J])}; end" if chance(0.25)}
      #{tries(["N.new.size", "N.new.old", "N.new.tag", "N.new.k", "P.new.size", "N.ancestors.first(3)"], 4)}
    RUBY
  end

  # 見えないメソッドを、まとめて渡す引数で呼ぶ
  def sends
    vis = pick(%w[private protected public])
    <<~RUBY
      class Foo
        def first(n = 1, *r) = [:f, n, r]
        #{vis} :first
        def ask(o, *a) = o.#{pick(%w[public_send send])}(:first, *a)
      end
      def pub(o, *a) = o.public_send(:first, *a)
      def dyn(o, *a) = o.send(:first, *a)
      #{tries(["pub(Foo.new)", "pub(Foo.new, 2)", "pub([1, 2, 3], 2)", "pub([4, 5])", "pub({ a: 1 }, 1)", "pub([1], nil)", "dyn(Foo.new, 3, 4)", "Foo.new.ask(Foo.new, 1)", "Foo.new.ask([1, 2])", "pub(Foo.new, [1, 2])", "pub([1, 2], [3])"], 6)}
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("hook-body-check", opts, least: 6) { |rng| HookBodyCase.new(rng).source }
