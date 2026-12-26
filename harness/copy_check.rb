# frozen_string_literal: true

# ふつうのクラスと Struct のオブジェクトの `dup`・`clone`、`initialize_copy`・`initialize_dup`・`initialize_clone` の書き換えの、
# ランダムな差分テスト（docs/decisions/2026-12-24-object-copies.md）。
#
#   $CRUBY harness/copy_check.rb [--seed N] [--count N] [--jobs N]
#
# クラスの継承・フックと super・凍結・まだ値のない変数・自分で定義した dup を混ぜたプログラムを作り、CRuby と意味論の出力を比べる。

require_relative "semantics_compare"

class CopyCase
  VARS = %w[a b c].freeze
  PLAIN = ["1", "nil", ":s", "[1, [2]]", "{ k: [1] }", "2.5", "true"].freeze
  # 凍結を尋ねると意味論の対象外になる値
  LOOSE = ["\"text\"", "(1..3)"].freeze

  def initialize(rng) = @rng = rng

  def source
    @kw = chance(0.5)
    @freeze = chance(0.5)
    # 凍結したオブジェクトの `defined?(@b)` は、意味論の対象外で止まる
    @asks = !@freeze && chance(0.6)
    @twin = chance(0.5)
    <<~RUBY
      #{"module Notes\n  def note(v) = (@c = [@c, v])\nend" if (@mixin = chance(0.3))}
      #{klass("A", nil)}
      #{"p A.new([0]).dup.a\n" if chance(0.2)}
      #{klass("B", "A")}
      #{klass("C", pick([nil, "A", "B"]))}
      #{struct}
      class A
        #{hook(pick(%i[copy dup]), false)}
      end
      #{helpers}
      xs = [#{Array.new(4) { value }.join(", ")}]
      #{Array.new(5) { action }.join("\n")}
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x

  def struct
    @struct = chance(0.4) && "S"
    return "" unless @struct

    pick(["S = Struct.new(:a, :b)", "S = Data.define(:a, :b)"])
  end

  def init
    pick(["def initialize(a) = @a = a", "def initialize(a, b = [9])\n    @a = a\n    @b = b\n  end", "def initialize(a)\n    puts \"new \#{a.inspect}\"\n    @a = a\n    @b = nil\n  end"])
  end

  # initialize_copy などの def。up は、上のクラスも同じフックを持ちうるか
  def hook(kind, _up)
    name = "initialize_#{kind}"
    params = kind == :clone && @kw ? "o, freeze: nil" : "o"
    sup = pick(["super", "super", "super(o)", ""])
    work = pick(["@a = @a.dup", "@b = [:by_#{kind}, o.a]", "@c = o.equal?(self)", "@b = [@b, :by_#{kind}]", "puts \"#{kind} \#{o.a.inspect}\"", "@a = o.a.clone"])
    lines = chance(0.7) ? [sup, work] : [work, sup]
    "def #{name}(#{params})\n    #{lines.reject(&:empty?).join("\n    ")}\n  end"
  end

  def klass(name, up)
    <<~RUBY
      class #{name}#{" < #{up}" if up}
        #{"include Notes" if @mixin && up.nil?}
        attr_accessor :a, :b, :c
        #{init if up.nil?}
        #{%i[copy dup clone].filter_map { |k| hook(k, up) if chance(0.3) }.join("\n  ")}
        #{"def twin = #{pick(%w[dup clone self.dup])}" if @twin && (up.nil? || chance(0.3))}
        #{"def dup = #{pick(["super", "self", "(puts \"own\"; super)"])}" if chance(0.08)}
        #{"undef #{pick(["dup", "clone", "dup, clone"])}" if chance(0.06)}
        def show = [self.class, @a, @b, @c#{", defined?(@b) ? 1 : 0" if @asks}]
      end
    RUBY
  end

  def helpers = "def copy(x) = x.#{pick(%w[dup clone])}\ndef look(x) = x.is_a?(A) || x.is_a?(C) ? x.show : x\n"

  def value
    return pick(@freeze ? PLAIN : PLAIN + LOOSE) if chance(0.3)
    return "S.new([1], 2)" if @struct && chance(0.2)

    "#{pick(%w[A B C])}.new(#{pick(["[1]", "2", @freeze ? ":t" : "\"s\"", "[[3]]", "nil"])})#{".freeze" if @freeze && chance(0.4)}"
  end

  def action
    how = pick(["dup", "clone", "dup", "clone", *(["clone(freeze: true)", "clone(freeze: false)", "clone(freeze: nil)"] if @freeze)])
    pick([
           "xs.each { |x| p look(copy(x)) }",
           "xs.each { |x| p((look(x.#{how}) rescue $!.message)) }",
           "p xs.map(&:#{pick(%w[dup clone])}).map { |x| look(x) }",
           "o = #{pick(%w[A B C])}.new([5])\no.#{pick(VARS)} = [7]\nq = o.#{how}\nq.a = q.a.to_a + [8] if q.a.is_a?(Array) && !q.frozen?\np look(o), look(q), q.equal?(o)#{", q.frozen?, o.frozen?" if @freeze}",
           "o = #{pick(%w[A B C])}.new([5])\nq = o.#{how}\nq.a << 6 if q.a.is_a?(Array)\np look(o), look(q)",
           "o = xs[#{@rng.rand(4)}]\np look(o&.#{pick(%w[dup clone])})",
           "o = #{pick(%w[A B C])}.new(1)\no.b = o\nq = o.dup\np q.b.equal?(o), q.b.equal?(q), q.class",
           *(["o = B.new([1])\no.note(4)\np look(o.dup), look(o.clone)"] if @mixin),
           *(["p look(#{pick(%w[A B C])}.new(1).twin)"] if @twin)
         ])
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 100)
  SemanticsCompare.run("copy-check", opts) { |rng| CopyCase.new(rng).source }
end
