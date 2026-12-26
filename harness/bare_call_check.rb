# frozen_string_literal: true

# 受け手のない呼び出しと、トップレベルの `@x`・`self.f` のランダムな差分テスト
# （docs/decisions/2026-12-25-bare-calls.md・2026-12-25-method-places.md）。
#
# クラスの並び・トップレベルの def・ブロックを混ぜ、上のクラスにないメソッドやどこにもない名前を呼び、いろいろな self のところで `@x` を読み書きする。
# CRuby と意味論で、標準出力を比べる。
#
#   harness/bare_call_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class BareCallCase
  METHODS = %w[area side label zork].freeze
  IVARS = %w[@a @b].freeze

  def initialize(rng) = @rng = rng

  def pick(xs) = xs.sample(random: @rng)

  def chance(x) = @rng.rand < x

  def int = @rng.rand(0..9).to_s

  def source
    @tops = %w[t0 t1 t2].take(@rng.rand(1..3))
    @rescue = chance(0.95)
    @classes = []
    # 名前どうしが呼び合って終わらなくならないように、番号の小さいものだけを呼ぶ
    parts = @tops.each_with_index.map { |t, i| "def #{t}(x = 1) = #{top_body(i)}" }
    parts += [klass("A", nil), klass("B", "A")]
    parts << klass("C", pick(%w[A B])) if chance(0.7)
    # 開き直した組み込みのクラスの中の `size` は、組み込みのメソッド
    (opened = chance(0.2)) && parts << "class #{pick(%w[String Object])}\n  def wide(n) = n + size\nend"
    # `P = Struct.new(:side)` を開き直したクラスと、クラスか String に入れたモジュールの中
    (record = chance(0.2)) && parts << "S = #{pick(["Struct.new", "Data.define"])}(:side)\nclass S\n  def tall = #{pick(%w[side area side])}\nend"
    # メンバーを `X.new(:side)` で後から決める Struct の下のクラス
    (late = chance(0.2)) && parts << "class Late < Struct\n  def tall = #{pick(["side", "[side, area]", "area"])}\nend\nL = Late.new(:side)"
    (mixed = chance(0.3)) && parts << "module M\n  def deep = #{pick(%w[size area side zork] + ["area(1)", "zork(1)"])}\nend\nclass #{pick(%w[A String])}\n  include M\nend"
    parts.shuffle!(random: @rng) if chance(0.2)
    parts.sort_by! { |s| s[/\Aclass (\w)/, 1] || "0" }
    head = IVARS.map { |v| "#{v} = #{int}" }
    [*parts, *(chance(0.7) ? head : head.take(1)), *Array.new(6) { |i| statement(i) }, *("p \"ab\".wide(#{int})" if opened), *("p S.new(4).tall" if record && chance(0.7)), *("p((L.new(5).tall rescue $!.message))" if late),
     *("p((#{pick(["A.new", "B.new", "\"abc\""])}.deep rescue [$!.class, $!.message]))" if mixed), "p [#{IVARS.join(", ")}]"].join("\n") + "\n"
  end

  def top_body(i)
    calls = @tops.take(i)
    pick(["(#{pick(IVARS)} = x)", "[#{pick(IVARS)}, x]", "(#{pick(IVARS)} ||= x)", "[1, 2].map { |y| [y, #{pick(IVARS)}] }", *calls, *calls.map { |c| "self.#{c}(x)" }, "zork", "x"])
  end

  # メソッドの本体の式
  def inside
    m = pick(METHODS)
    # トップレベルの def は、ほかの self で呼ぶと、その self の `@x` を使う
    pick([m, "#{m}(1)", "[#{pick(IVARS)}, #{m}]", "[1].map { |y| [y, #{m}] }", "(#{pick(IVARS)} = #{int})", pick(IVARS), "[x, #{int}]", *(chance(0.15) ? @tops : [])])
  end

  def klass(name, up)
    @classes << name
    own = METHODS.take(3).select { chance(up ? 0.5 : 0.25) }
    out = ["class #{name}#{" < #{up}" if up}"]
    out << "  def initialize = @a = #{int}" if up.nil? || chance(0.2)
    own.each { |m| out << pick(["  def #{m}(x = 0) = [:#{name}, x]", "  def #{m}(*xs) = xs", *(chance(0.2) ? "  private def #{m}(x = 5) = x" : nil)]) }
    out << "  attr_reader :side" if chance(0.2) && !own.include?("side")
    2.times { |i| out << "  def #{%w[go run][i]}(x = 3) = #{inside}" if up.nil? || chance(0.4) }
    out << "  def self.make = #{pick(["build", "zork", "zork(2)", "[1].map { build }"])}" if up.nil?
    out << "  def self.build = [:#{name}]" if up && chance(0.6)
    (out << "end").join("\n")
  end

  def statement(i)
    c = pick(@classes)
    s = pick(["#{c}.new.go", "#{c}.new.run", "#{c}.make", *@tops, *@tops.map { |t| "self.#{t}(#{int})" }, *@tops.map { |t| "[1, 2].map { |y| #{t}(y) }" }, "zork", "zork(#{int})",
              "(#{pick(IVARS)} = #{int})", "[3].each { |y| #{pick(IVARS)} = y }", "(#{pick(IVARS)} += 1)", "->(y) { #{pick(IVARS)} = y }.call(#{int})", "\"\#{#{pick(IVARS)}}\"",
              *(chance(0.15) ? ["#{c}.new.instance_variable_get(:@a)", "#{c}.new.instance_exec { @a }"] : []), "send(:#{pick(@tops)})", "method(:#{pick(@tops)}).call(#{int})"])
    return "p((#{s}))" unless @rescue

    pick(["begin\n  p((#{s}))\nrescue NameError => e\n  p e.class, e.message\nend", "p((#{s} rescue $!.message))", "begin\n  p((#{s}))\nrescue NoMethodError\n  p :none\nrescue NameError\n  p :name\nend"])
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 150)
  SemanticsCompare.run("bare-call-check", opts) { |rng| BareCallCase.new(rng).source }
end
