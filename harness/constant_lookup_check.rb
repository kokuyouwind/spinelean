# frozen_string_literal: true

# `M.const_get(name)`・`M.const_defined?(name)` と、`o.public_send(:x=, v)` の、ランダムな差分テスト
# （docs/decisions/2026-12-27-constant-lookups.md）。
#
#   $CRUBY harness/constant_lookup_check.rb [--seed N] [--count N] [--jobs N]
#
# どの定数が見つかるか・例外のメッセージ・後で定義した定数の扱いを、CRuby と意味論で比べる。

require_relative "semantics_compare"

class ConstantLookupCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError => e
      puts "\#{e.class}: \#{e.message}"
    end

    def note(x)
      print "<", x.inspect, ">"
      x
    end

  RUBY
  NAMES = %w[A B C X Y].freeze

  def initialize(rng) = @rng = rng

  def source = HEAD + pick([method(:lookups), method(:lookups), method(:lookups), method(:setters)]).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &).join("\n")

  # 定数を持つクラス・モジュールの本体。paths に、定義したクラス・モジュールの名前を足す
  def space(name, at, depth, paths)
    kind = chance(0.4) ? "module" : "class"
    full = [*at, name]
    ups = paths.select { |k, _| k == "class" }.map { _1[1] }
    mixed = paths.select { |k, _| k == "module" }.map { _1[1] } - [full.join("::"), *at.each_index.map { |i| at[0..i].join("::") }]
    up = " < #{pick(ups)}" if kind == "class" && ups.any? && chance(0.4)
    # 上のクラスを計算して決める形。名前からは、どのクラスを継ぐかわからない
    up = " < Object.const_get(#{pick(ups).inspect})" if up && chance(0.1)
    paths << [kind, full.join("::")]
    lines = []
    2.times { lines << "include #{pick(mixed)}" if mixed.any? && chance(0.3) }
    ((chance(0.1) ? %w[String] : []) + (NAMES - [name]).sample(@rng.rand(4), random: @rng)).each do |n|
      lines << (n != "String" && depth < 2 && chance(0.4) ? space(n, full, depth + 1, paths) : constant(n))
    end
    lines << "def self.look(n) = const_get(n)" if chance(0.15)
    lines << "def self.at = #{lookup(paths)}" if chance(0.15)
    lines << "HAS = const_defined?(:#{pick(NAMES)})" if chance(0.2)
    "#{kind} #{name}#{up}\n#{lines.join("\n").gsub(/^/, "  ")}\nend"
  end

  def constant(n) = chance(0.1) ? "#{n} = 1 if #{pick(%w[true false])}" : "#{n} = #{@rng.rand(90)}"

  def name_text
    path = Array.new(chance(0.35) ? 2 : 1) { pick(NAMES + %w[String Nope]) }.join("::")
    path = pick(["low", "", "A b", "3X", "::#{path}", "HAS", "Comparable", "DATA", "ARGV", "T"]) if chance(0.15)
    return path.match?(/\A\w+\z/) && chance(0.5) && !path.match?(/\A\d/) ? ":#{path}" : path.inspect if chance(0.5)
    return pick(%w[nil 5 [1] 2.5 true]) if chance(0.06)

    pick(["note(#{path.inspect})", "[#{path.inspect}, \"Q\"][T]", "\"\#{#{path[0..1].inspect}}#{path[2..]}\"", "[:#{pick(NAMES)}, :Q][T]"])
  end

  def lookup(paths)
    r = pick([*paths.map(&:last), *paths.map(&:last), "Object", "Comparable"])
    flag = pick(["", "", ", true", ", false"])
    return "#{pick(%w[IO Float File])}.#{pick(%w[const_get const_defined?])}(:#{pick(%w[RDONLY SEEK_SET MAX String Nope])}#{flag})" if chance(0.05)
    return "#{r}.at" if chance(0.08) && !%w[Object Comparable].include?(r)
    return "#{r}.look(#{name_text})" if chance(0.08) && !%w[Object Comparable].include?(r)

    "#{r}.#{pick(%w[const_get const_defined?])}(#{name_text}#{flag})"
  end

  def lookups
    paths = []
    tops = NAMES.sample(2 + @rng.rand(3), random: @rng)
    parts = tops.map { |n| chance(0.75) ? space(n, [], 0, paths) : constant(n) }
    parts << "#{tops[0]}2 = #{pick(paths)[1]}\nclass #{tops[0]}2\n  Z = 5\nend" if paths.any? && chance(0.05)
    return lookups if paths.empty?

    # まだないクラスや、代入の途中の定数に聞く
    parts = parts.flat_map { |x| chance(0.12) ? [x, chance(0.5) ? "try { #{lookup(paths)} }" : "T#{@rng.rand(3)} = Object.const_defined?(:T#{@rng.rand(3)}#{", false" if chance(0.5)})"] : [x] }
    if chance(0.1)
      parts.insert(@rng.rand(1..parts.size), "k = #{tops[0]}\ntry { k.const_defined?(:#{pick(NAMES)}) }")
    end
    early = "def early = #{lookup(paths.select { |_, x| !x.include?("::") })}\n"
    "T = 0\n#{early if chance(0.2)}#{parts.join("\n")}\n#{times(4) { "try { #{lookup(paths)} }" }}\n#{"try { early }" if chance(0.4)}\n".then { |s| s.include?("def early") ? s : s.sub("try { early }", "") }
  end

  # 代入のメソッドを、名前を書いた `public_send` で呼ぶ
  def setters
    call = -> { "#{pick(["a", "b", "xs[#{@rng.rand(2)}]", "A.new", "note(a)"])}.public_send(:#{pick(%w[x= y= z=])}, #{pick(["1", "note(2)", "nil", "[3]"])})" }
    <<~RUBY
      class A
        attr_accessor :x
        #{chance(0.5) ? "attr_writer :y" : "def y=(v)\n    @x = [v]\n    :ignored\n  end"}
        #{pick(["def z=(v)\n    @x = v\n  end", "def w = 1"])}
        def inspect = "#<A \#{@x.inspect}>"
      end
      class B
        attr_reader :x
        def x=(v)
          @x = v.nil? ? 0 : v
        end
        def inspect = "#<B \#{@x.inspect}>"
      end
      a = A.new
      b = B.new
      xs = [a, b]
      #{times(5) { "try { #{call.call} }\np xs" }}
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 250)
SemanticsCompare.run("constant-lookup-check", opts) { |rng| ConstantLookupCase.new(rng).source }
