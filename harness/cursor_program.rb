# frozen_string_literal: true

# generator_check.rb の --kind cursor のプログラム。GeneratorPass では読めない `Enumerator.new`（harness/source_rewrite_cursors.rb）を、
# 本体の文と使い方をランダムに組み合わせて作る（docs/decisions/2026-12-25-enumerator-cursor.md）。
class CursorProgram
  HEAD = <<~RUBY
    class Halt < StandardError; end
    def note(x)
      print "<", x.inspect, ">"
      x
    end
  RUBY
  VALUES = ["1", "2", ":s", "nil", "[7, 8]", "n", "n + 1", "xs", "note(n)", "[n]", "[]", "false"].freeze
  STEPS = ["next", "next", "next", "next", "peek", "next_values", "peek_values", "rewind.class", "feed(:f)", "feed([1, 2])", "size"].freeze
  WALKS = ["to_a", "first", "first(2)", "first(9)", "count", "map { |*r| r }", "map { |a| a }", "map { |a, b| [b, a] }", "map { |a, *r| [a, r] }", "each { |*r| note(r) }", "each { |v| note(v) }.class",
           "each { |a, b| note([a, b]); a }", "each { |v| next 5 if v; :no }", "each { |v| break v if v }", "each { |v| raise Halt, \"out\" if v }", "each_with_index { |v, i| note([v, i]) }.class",
           "each_with_index.map { |v, i| [i, v] }", "with_index(1).to_a", "each_with_object([]) { |v, a| a << v }", "each_slice(2).to_a", "each_cons(2).to_a", "select { |v| v }", "select { |a, b| b }",
           "find { |v| v }", "any? { |v| v }", "all? { |a, b| b }", "none?", "take_while { |v| v }", "flat_map { |v| [v] }", "filter_map { |v| v }", "uniq { |v| v.class }", "group_by { |v| v.class }",
           "inject { |a, b| [a, b] }", "partition { |v| v }", "sort_by { |v| v.to_s }", "include?(2)", "each_entry.to_a", "take(2)", "drop(1)", "reject { |v| [v].map { |w| w }.first }", "size",
           "count { |v| v }", "map(&:class)", "map(&:to_s)", "map(&:to_a)", "flat_map(&:inspect)", "find_index { |v| v }", "each { |v| [[1, 2]].each { |w| note(w) }; v }", "each { |v| e.each { |w| break w }; v }"].freeze

  def initialize(rng) = @rng = rng

  def source
    @stepping = chance(0.6)
    @fancy = chance(0.4)
    text = program
    HEAD + (text.include?("spread(") ? "def spread(o) = o.map { |*r| r }\n" : "") + text
  end

  private

  def program
    <<~RUBY
      def make(n, xs)
        t = 0
        Enumerator.new#{pick(["", "", "", "(3)", "(-> { xs.size })", "(nil)", "(n * 2)"])} do |y|
      #{Array.new(@rng.rand(1..4)) { statement }.join("\n")}
          #{pick(["", ":done", "t", "y << 9", "y.yield(3)", "nil", "note(:end)"])}
        end
      end
      e = make(#{@rng.rand(1..4)}, #{pick(["[1, 2]", "[3]", "[]", "[4, 1, 2]"])})
      #{Array.new(@rng.rand(2..7)) { use }.join("\n")}
    RUBY
  end

  def chance(x) = @rng.rand < x
  def pick(xs) = xs.sample(random: @rng)

  def push
    one = ["y << #{pick(VALUES)}", "y << #{pick(VALUES)} << #{pick(VALUES)}", "y.yield(#{pick(VALUES)})", "y.yield #{pick(VALUES)}"]
    many = ["y.yield(#{pick(VALUES)}, #{pick(VALUES)})", "y.yield", "y.yield(*xs)", "y.yield(1, *xs)"]
    pick(@fancy && chance(0.5) ? many : one)
  end

  def answer = pick(["t = y.yield(#{pick(VALUES)})", "note(y.yield(#{pick(VALUES)}))", "note([y.yield(1), y.yield(2)])", "t = 5 if y.yield(n)", "xs.each { |v| t = y.yield(v) }"])

  def statement(depth = 0)
    simple = [-> { push }, -> { push }, -> { push }, -> { "note(:in)" }, -> { "t += 1 if t.is_a?(Integer)" }, -> { "note(t)" }, -> { answer }, -> { "raise Halt, \"in\" if n > 3" }]
    return pick(simple).call if depth > 1 || chance(0.4)

    inner = -> { statement(depth + 1) }
    pick([-> { "if n > #{@rng.rand(1..4)}\n#{inner.call}\nelse\n#{inner.call}\nend" }, -> { "xs.each { |v| y << v }" }, -> { "xs.each do |v|\nnote(v)\n#{inner.call}\nend" },
          -> { "2.times { |i| y << i }" }, -> { "j#{depth} = 0\nwhile j#{depth} < 2\n#{inner.call}\nj#{depth} += 1\nend" }, -> { "xs.each(&y)" }, -> { "next :early if n > #{@rng.rand(2..5)}" },
          -> { "begin\n#{inner.call}\nensure\nnote(:ensure)\nend" }, -> { "begin\n#{inner.call}\nrescue Halt => err\nnote(err.message)\n#{push}\nend" }, -> { "k = 0\nloop do\ny << k\nk += 1\nbreak if k > 2\nend" }]).call
  end

  def tried(call) = "begin; p(#{call}); rescue Halt, TypeError => err; puts err.class, err.message; end"
  def step = "begin; p e.#{pick(STEPS)}; rescue StopIteration => stop; p #{pick([":stop", "stop.message", "stop.result"])}; rescue Halt, TypeError => err; puts err.message; end"

  # e から作った Enumerator を続きから進める
  DERIVED = ["with_index", "with_index(3)", "each_with_index", "each_slice(2)", "each_slice(1)", "each_cons(2)", "each_cons(3)", "cycle", "cycle(2)", "cycle(0)"].freeze

  def derived
    made = Array.new(pick([1, 1, 2])) { pick(DERIVED) }.join(".")
    source = chance(0.15) ? "xs" : "e"
    steps = Array.new(@rng.rand(2..5)) { step.sub("p e.", "p d.") }
    steps << tried("d.#{pick(["first(3)", "first", "take(2)", "with_index.first(2)"])}") if chance(0.3)
    ["#{"xs = [6, 7, 8]\n" if source == "xs"}d = #{source}.#{made}", *steps, chance(0.3) ? step : nil].compact.join("\n")
  end

  def use
    return derived if @stepping && chance(0.3)
    return step if @stepping && chance(0.8)

    pick([-> { tried("e.#{pick(WALKS)}") }, -> { tried("e.#{pick(WALKS)}") }, -> { tried("e.#{pick(WALKS)}") }, -> { tried("e.#{pick(WALKS)}") }, -> { tried("spread(e)") }, -> { tried("#{pick(["[]", "[1]", "[1, 2, 3]"])}.zip(e)") },
          -> { "[1, 2].zip(e) { |r| note(r) } if true" }, -> { "begin; p(loop { note(e.next) }); rescue Halt => err; p err.message; end" }]).call
  end
end
