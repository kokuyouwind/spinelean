# frozen_string_literal: true

# harness/core_reopen_check.rb が使う、ランダムなプログラムの作り方。
module CoreReopenProgram
  # `Range#each` の定義し直しと undef（harness/source_rewrite_range_walk.rb）
  class RangeEach
    # Range を受け取る使い方。R は受け手
    CALLS = ["R.map { |x| [x] }", "R.to_a", "R.entries", "R.select { |x| x }", "R.reject { |x| x == 9 }", "R.each { |x| p x }", "R.each_with_index { |x, i| p [x, i] }", "R.each_slice(2) { |s| p s }",
             "R.each_cons(2) { |s| p s }", "R.each_slice(2).to_a", "R.each_with_index.to_a", "R.map.to_a", "R.each_with_object([]) { |x, m| m << x }", "R.inject { |a, b| [a, b] }", "R.inject(0) { |a, b| a + 1 }",
             "R.first(2)", "R.first(0)", "R.first", "R.last", "R.last(2)", "R.min", "R.max", "R.min(2)", "R.max(2)", "R.minmax", "R.min_by { |x| x.to_s }", "R.max { |a, b| a.to_s <=> b.to_s }",
             "R.minmax { |a, b| a.to_s <=> b.to_s }", "R.sum", "R.sum(1)", "R.sum(0.5)", "R.sum { |x| 2 }", "R.sum(0.0) { |x| x == 9 ? 0.1 : 3 }", "R.count", "R.count(9)", "R.count { |x| x }", "R.reverse_each { |x| p x }",
             "R.include?(2)", "R.size", "R.any?", "R.any? { |x| x == 9 }", "R.all? { |x| x }", "R.none?", "R.find { |x| x == 9 }", "R.find_index(9)", "R.partition { |x| x == 9 }", "R.group_by { |x| x.class }", "R.sort_by { |x| x.to_s }",
             "R.take(1)", "R.take_while { |x| x == 9 }", "R.drop(1)", "R.drop_while { |x| x == 9 }", "R.tally", "R.uniq", "R.flat_map { |x| [x, 0] }", "R.filter_map { |x| x }", "R.chunk_while { |a, b| a == b }.to_a", "R.each_entry { |x| p x }",
             "R.zip([5, 6])", "R.each { |x| break x }", "R.each_slice(1) { |x| break x }", "R.map(&:to_s)", "R.select(&f)", "R.map(&f)", "R.partition(&none).class", "R.sum(2, &f)", "R.count(&f)", "R.each(&f)", "R.each_with_index(&f)",
             "R.sum(1, 2)", "R.group_by.each { |x| x == 9 }", "R.grep(Integer)", "R.each_entry.to_a", "R.min_by.each { |x| 1 }", "R.each.to_a", "R.each_with_object(3).to_a", "R.sort { |a, b| a.to_s <=> b.to_s }", "R.map { |a, b| [a, b] }", "R.each { |a, b| p [a, b] }"].freeze
    RANGES = ["(1..3)", "(1..3)", "(1...4)", "(3..1)", "r", "r", "Range.new(2, 4)", "(\"a\"..\"c\")", "xs", "(..3)"].freeze
    BODIES = ["yield 9", "yield 9; yield 4", "p :walk; yield 7; :done", "x = 3; yield x; yield x + 1; self", "yield 1.5; yield 2", "yield nil", "i = first; while i < 3; yield i * 2; i += 1; end", "return 5 if exclude_end?; yield 0",
              "yield 9; raise \"late\"", "yield 9\n  rescue ArgumentError\n    p :rescued\n  ensure\n    p :done", "", "[5, 6].each { |v| yield v }", "r = yield(1); p r", "yield 1, 2", "yield 1, 2; yield 3, 4", "yield 1; yield 2, 3",
              "yield a", "a = 5; yield a", "yield first; yield self.end", "b = [self.begin, size]; b.each { |v| yield v }", "p b = exclude_end?; yield b"].freeze

    def initialize(rng) = @rng = rng

    def source
      parts = ["r = 1..3", "xs = [9, 1]", "f = proc { |x| x }", "none = nil"]
      parts << "early = #{pick(["r.map", "(1..2).each_slice(2)", "r.each_with_index", "r.select"])}" if (early = chance(0.4))
      parts << "def go(r)\n#{uses(1).join("\n")}\nend" if (go = chance(0.5))
      parts.concat(uses(1)) if chance(0.4)
      @rng.rand(1..3).times do
        parts << change
        parts.concat(uses(@rng.rand(1..2)))
        parts << "go(r)" if go && chance(0.7)
        parts << tried("early.to_a") if early
      end
      "#{parts.join("\n")}\n"
    end

    private

    def chance(x) = @rng.rand < x
    def pick(xs) = xs.sample(random: @rng)
    def tried(call) = "begin; p(#{call}); rescue StandardError => e; puts e.class; puts e.message; end"
    # `(..3).reverse_each { … }` は終わらない
    def uses(n) = Array.new(n) { (call = pick(CALLS)) && tried(call.sub("R") { pick(call.include?("reverse_each") ? RANGES - ["(..3)"] : RANGES) }) }

    def change
      text = chance(0.2) ? pick(["undef each", "undef_method :each"]) : "def each#{pick(["", "", "", "", "()", "(a = 1)", "(a = 1, *r)", "(*r)", "(a = [3, 4].map { |v| v + 1 }.sum)", "(a)"])}\n    #{pick(BODIES)}\n  end"
      other = chance(0.2) ? "  def twice = map { |x| [x, x] }\n" : ""
      text = pick(["if 1 > 0\n  #{text}\n  end", "if 1 > 2\n  #{text}\n  end", "#{text} unless 1 > 2"]) if other.empty? && chance(0.25)
      "class Range\n#{other}  #{text}\nend#{"\np r.twice" unless other.empty? || text.start_with?("undef")}"
    end
  end
end
