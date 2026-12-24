# frozen_string_literal: true

# Enumerable を include するクラスの each に、`&b`・渡さなくてよい引数・値を2つ以上渡す yield を混ぜたランダムなプログラム
# （harness/generator_check.rb の --kind each。docs/decisions/2026-12-24-enum-each-forms.md）
class EnumEachProgram
  VALUES = ["1", "2", ":s", "nil", "\"t\"", "[7, 8]", "@n", "@xs", "@xs[0]", "[@n, 3]"].freeze
  # 値をまとめるメソッドと、値の数が見えないブロック
  PLAIN = ["to_a", "first", "first(2)", "take(2)", "count", "include?([1, 2])", "select { |v| v }", "reject { |v| v }", "each_with_index { |v, i| p [i, v] }", "each_slice(2).to_a",
           "each_cons(2) { |v| p v }", "inject { |a, b| [a, b] }", "each_with_object([]) { |v, a| a << v }", "find { |v| v }", "partition { |v| v }", "group_by { |v| v.to_s }", "tally",
           "drop(1)", "min_by { |v| v.to_s }", "sort_by { |v| v.to_s }", "each_entry { |v| p v }", "reverse_each { |v| p v }", "each_with_index { |(a, b), i| p [i, b, a] }", "to_set.size",
           "drop_while { |v| v == 1 }", "sum { |v| v.to_s.size }", "max_by { |a, b| b.to_s }", "entries", "uniq", "each_slice(2) { |v| p v }", "map { 5 }", "each { print 1 }", "first(1).map { |v| [v] }"].freeze
  # 値の数がそのままブロックに見えるメソッド
  RAW = ["map { |v| [v] }", "each { |v| p v }", "flat_map { |v| [v, 0] }", "any? { |v| v == 1 }", "all? { |v| v }", "count { |v| v }", "take_while { |v| v }", "find_index { |v| v == 2 }",
         "uniq { |v| v.to_s }", "filter_map { |v| v }", "each { |v| break v }", "none? { |v| v.nil? }", "map { |(a, b)| [a, b] }", "map(&:to_s)", "each(&SHOW)"].freeze
  TWO = ["map { |a, b| [b, a] }", "each { |a, b| p [a, b] }", "flat_map { |a, b| [a, b] }", "count { |a, b| b }", "any? { |a, b| b }", "to_h { |a, b| [a.to_s, b] }", "each { |a, b| break b if b }",
         "filter_map { |a, b| b }", "map { |a, b, c| [c, a] }", "uniq { |a, b| b }", "map { |(a, c), b| [a, c, b] }"].freeze

  def initialize(rng) = @rng = rng

  def source
    @enum = chance(0.4)
    classes = %w[Row Pair].first(@rng.rand(1..2))
    text = classes.map { |c| klass(c) }.join
    text = "SHOW = proc { |v| p v }\n#{text}" if chance(0.1)
    text += "def look(e) = e.#{pick(PLAIN + TWO + RAW)}\n" if chance(0.3)
    uses = Array.new(@rng.rand(2..5)) { use(classes, text) }
    "#{text}#{uses.join("\n")}\n"
  end

  private

  def chance(x) = @rng.rand < x
  def pick(xs) = xs.sample(random: @rng)

  def klass(c)
    form = pick(%i[one two two two mixed])
    <<~RUBY
      class #{c}
        include Enumerable
        def initialize(n, xs)
          @n = n
          @xs = xs
        end
      #{each_method(form)}
      #{pick(["", "", "", "  def twice = map { |v| [v, v] }\n", "  def own = each { |a, b| p [b, a] }\n", "  def size = @xs.size\n", "  def map = [yield(1)]\n"])}end
    RUBY
  end

  def each_method(form)
    return pick(["  def each(&b) = @xs.each(&b)", "  def each(...) = @xs.each(...)", "  def each(*a, &b) = @xs.each(*a, &b)", "  def each(*a, &b) = a.empty? ? @xs.each(&b) : @xs.each(*a, &b)"]) if form == :one && chance(0.4)

    head, extra = pick([["", nil]] * 6 + [["(n = 2)", "n"], ["(*r)", "r.size"], ["(k: 3)", "k"], ["(n = 1, *r, k: 2, **o)", "[n, r, k, o]"], ["(&b)", nil]])
    body = Array.new(@rng.rand(1..3)) { statement(form, head == "(&b)" && form != :mixed, extra) }
    body.unshift("return #{pick(%w[to_enum enum_for])}(:each) unless #{head == "(&b)" ? "b" : "block_given?"}") if @enum
    body << "self" if chance(0.5)
    "  def each#{head}\n#{body.join("\n")}\n  end"
  end

  def give(form, call, extra)
    n = { one: 1, two: 2, mixed: @rng.rand(0..3) }.fetch(form)
    n = 3 if form == :two && chance(0.1)
    vs = Array.new(n) { extra && chance(0.5) ? extra : pick(VALUES) }
    call ? "b.call(#{vs.join(", ")})" : pick(["yield(#{vs.join(", ")})", "yield #{vs.join(", ")}"])
  end

  def statement(form, call, extra)
    g = -> { give(form, call, extra) }
    second = form == :one ? "" : ", @n"
    pick([g, g, g, -> { "#{g.call} if @n > #{@rng.rand(0..3)}" }, -> { "@xs.each { |x| #{call ? "b.call(x#{second})" : "yield(x#{second})"} }" }, -> { "2.times { |i| #{call ? "b.call(i#{second})" : "yield i#{second}"} }" },
          -> { "r1 = #{call ? "b.call(@n#{second})" : "yield(@n#{second})"}" }, -> { "@xs.each do |x|\n#{g.call}\nend" }]).call
  end

  def use(classes, text)
    made = "#{pick(classes)}.new(#{@rng.rand(1..3)}, #{pick(["[1, 2]", "[3]", "[[4, 5], 6]", "[]"])})"
    return "for v in #{made}\np v\nend" if chance(0.06)
    return "for a, b in #{made}\np [a, b]\nend" if chance(0.06)
    return "p look(#{made})" if text.include?("def look") && chance(0.5)

    call = pick(chance(0.35) ? RAW : PLAIN + TWO)
    call = pick(%w[twice own]) if chance(0.1) && text.match?(/def (?:twice|own)/)
    call = "first" if call.include?("SHOW") && !text.include?("SHOW")
    call = "each.#{pick(["next", "to_a", "map { |v| v }", "map { |a, b| b }", "with_index(1) { |v, i| p [v, i] }"])}" if @enum && chance(0.3)
    "begin; e = #{made}; p(e.#{call}); rescue StandardError => err; puts err.class, err.message; end"
  end
end
