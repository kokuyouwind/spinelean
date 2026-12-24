# frozen_string_literal: true

# Enumerable・Comparable を include したクラスを継承する、ランダムなプログラム
# （harness/generator_check.rb の --kind mixin。docs/decisions/2026-12-24-mixin-inheritance.md）
class MixinProgram
  EACHS = ["def each = @xs.each { |x| yield x }", "def each\n    yield @n\n    @xs.each { |x| yield x }\n    self\n  end", "def each\n    @xs.each { |x| yield x * 10 }\n  end",
           "def each\n    r = nil\n    @xs.each { |x| r = yield(x) }\n    r\n  end", "def each\n    @xs.each { |x| return x if yield(x) }\n    :end\n  end"].freeze
  CMPS = ["def <=>(o) = o.is_a?(Base) ? @n <=> o.n : nil", "def <=>(o) = o.is_a?(Base) ? o.n <=> @n : nil", "def <=>(o)\n    return nil unless o.is_a?(Base)\n\n    [@n, @xs.size] <=> [o.n, o.xs.size]\n  end"].freeze
  OWN = ["def map = [:own_map]", "def first(*) = :own_first", "def size = 2", "def include?(x) = :own_include", "def count = -1", "def clamp(a, b) = :own_clamp", "def between?(a, b) = :own_between",
         "def <(o) = :own_lt", "def ==(o) = o.is_a?(Base) && @xs == o.xs", "def to_a = [:own_to_a]", "def twice = map { |x| [x, x] }", "def best = max", "def lower?(o) = self < o"].freeze
  ENUM = ["to_a", "map(&:to_s)", "select(&:odd?)", "group_by(&:even?)", "inject(&:+)", "sum(&:abs)", "map { |x| x + 1 }", "first", "first(2)", "select { |x| x > 1 }", "include?(2)", "count", "max", "min", "sort", "sum", "each_slice(2) { |x| p x }", "each_cons(2) { |x| p x }", "inject { |a, b| a + b }",
          "each_with_index { |x, i| p [x, i] }.class", "each_entry { |x| p x }.class", "reduce(:+)", "to_set.size", "tally", "group_by { |x| x > 1 }", "find { |x| x > 1 }", "each { |x| x }.class", "each { |x| x > 1 }.class",
          "twice", "best", "reject { |x| x > 2 }", "each_with_object([]) { |x, a| a << x }", "zip([1])", "sort_by { |x| -x }", "minmax", "to_h { |x| [x, 1] }", "size", "is_a?(Enumerable)", "respond_to?(:map)", "respond_to?(:lazy)"].freeze
  CMP = ["a < b", "a > b", "a <= b", "a >= b", "a == b", "a != b", "a.clamp(b, b).class", "a.clamp(b, a).class", "a.between?(b, c)", "[a, b, c].max.n", "list.max.n", "list.min.n", "list.minmax.map(&:n)", "[*list, a].min.n", "[a, b, c].min.n", "[a, b, c].sort.map(&:n)", "a < 1", "a.clamp(1, b)",
         "a > nil", "a == 1", "[a, b].include?(c)", "[a, b].index(c)", "[a, b, c].uniq.size", "{ a => 1 }[b]", "a.eql?(b)", "a.equal?(a)", "a.is_a?(Comparable)", "a.lower?(b)", "a.respond_to?(:clamp)", "a <=> b", "a.between?(:x, c)",
         "Base < Comparable", "Kid <= Comparable", "a == a", "[b, a].minmax.map(&:n)"].freeze

  # CRuby が比べる組と順が libc で決まるもの。クラスごとに違う `<=>` があると値が決まらないので使わない
  PICKS = /sort/

  def initialize(rng) = @rng = rng

  def source
    @mixin = pick(%w[Enumerable Enumerable Comparable Comparable both])
    @at = pick(%i[base base base kid leaf])
    text = klass("Base", nil) + klass("Kid", "Base")
    text += klass("Leaf", "Kid") if (leaf = chance(0.5) || @at == :leaf)
    @mixed = CMPS.count { text.include?(_1) } > 1
    names = leaf ? %w[Base Kid Leaf] : %w[Base Kid]
    "#{text}#{%w[a b c].map { |v| "#{v} = #{made(names)}" }.join("\n")}\nlist = [a, b, c]\n#{Array.new(@rng.rand(2..6)) { use }.join("\n")}\n"
  end

  private

  def chance(x) = @rng.rand < x
  def pick(xs) = xs.sample(random: @rng)
  def made(names) = "#{pick(names)}.new(#{@rng.rand(1..3)}, #{pick(["[1, 2, 3]", "[3]", "[2, 1]", "[]"])})"

  def mixes
    @mixin == "both" ? %w[Enumerable Comparable].shuffle(random: @rng) : [@mixin]
  end

  def klass(name, parent)
    here = @at == name.downcase.to_sym || (parent && chance(0.05))
    lines = []
    lines.concat(mixes.map { "include #{_1}" }) if here
    lines << "attr_reader :n, :xs" unless parent
    lines << "def initialize(n, xs)\n    @n = n\n    @xs = xs\n  end" if !parent || chance(0.2)
    lines << pick(EACHS) if !@mixin.start_with?("Comp") && (!parent || chance(0.3))
    lines << pick(CMPS) if !@mixin.start_with?("Enum") && (!parent || chance(0.3))
    lines << pick(OWN) while chance(0.3)
    lines << "def bump = @n += 1" if chance(0.1)
    "class #{name}#{" < #{parent}" if parent}\n  #{lines.uniq.join("\n  ")}\nend\n"
  end

  def use
    enum = @mixin.start_with?("Enum") || (@mixin == "both" && chance(0.5))
    call = enum ? "#{pick(%w[a b c])}.#{pick(ENUM)}" : pick(@mixed ? CMP.grep_v(PICKS) : CMP)
    "begin; p(#{call}); rescue StandardError => err; puts err.class, err.message; end"
  end
end
