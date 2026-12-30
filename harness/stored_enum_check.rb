# frozen_string_literal: true

# ブロックなしのメソッドが返す Enumerator の、ランダムな差分テスト（docs/decisions/2026-12-25-stored-enumerators.md・
# 2026-12-29-blockless-enumerable.md）。
#
#   $CRUBY harness/stored_enum_check.rb [--seed N] [--count N] [--jobs N]
#
# 配列・Hash・Range・自作の Enumerable に、ブロックを渡さずにメソッドを呼び、返ってきたものを変数・引数・nil の `&b` で運んで使う
# プログラムを作り、CRuby と意味論の出力を比べる。

require_relative "semantics_compare"

class StoredEnumCase
  ARRAYS = ["[3, 1, 2]", "[1, 2, 3, 4]", "[]", "[\"b\", \"a\"]", "[[1, 2], [3, 4]]", "[nil, 1]"].freeze
  HASHES = ["{ a: 1, b: 2 }", "{}", "{ \"k\" => [1], \"l\" => [2, 3] }", "{ 1 => nil, 2 => 5 }"].freeze
  RANGES = ["(1..3)", "(1...1)", "(\"a\"..\"c\")"].freeze
  OWNS = ["Walk.new([5, 6, 7])", "Walk.new([])", "Walk.new([[1, 2], [3]])"].freeze
  SEARCHES = %i[find detect find_index take_while drop_while sort_by group_by minmax_by partition collect_concat map collect flat_map select filter find_all reject
                filter_map each_with_index each_slice each_cons reverse_each each_entry min_by max_by].freeze
  CHANGING = %i[select! filter! reject! keep_if delete_if].freeze
  NAMES = { ARRAYS => SEARCHES + CHANGING + %i[each index rindex rfind bsearch bsearch_index map! collect! sort_by! each_index],
            HASHES => SEARCHES + CHANGING + %i[each each_pair each_key each_value transform_values transform_values! transform_keys transform_keys!],
            RANGES => SEARCHES + %i[each bsearch], OWNS => SEARCHES }.freeze
  BODIES = ["true", "false", "nil", "1", "0", "x", "[x, 1]", "x.nil?", "x == 1", "x.to_s", "x.to_s.size", "p(x)", "(p x; x == 2)", "(p x; true)", "(p x; 0 <=> 1)"].freeze
  PAIR_BODIES = [*BODIES, "i", "i > 0", "i.to_s", "(p [x, i]; i == 1)", "(p [x, i]; nil)"].freeze

  def initialize(rng) = @rng = rng

  def source
    list = pick(NAMES.keys)
    name = pick(NAMES[list])
    name = "#{name}(#{pick([1, 2, 3])})" if %i[each_slice each_cons].include?(name)
    recv = pick(list)
    @change = list == ARRAYS && @rng.rand(3).zero?
    <<~RUBY
      class Walk
        include Enumerable
        def initialize(xs) = @xs = xs
        def each
          @xs.each { |x| (puts "at \#{x}"; r = yield(x); puts "got \#{r}"; r) }
          self
        end
        def inspect = "walk"
      end
      def try
        yield
      rescue StandardError => e
        puts "\#{e.class}: \#{e.message}"
      end
      def pass(xs, &b) = #{name.to_s.include?("(") ? "xs.#{name}" : "xs.#{name}(&b)"}
      xs = [#{recv}, 0][0]
      #{Array.new(1 + @rng.rand(4)) { |i| "try do\n  e#{i} = #{maker(name)}\n#{Array.new(1 + @rng.rand(2)) { "  #{use("e#{i}")}\n" }.join}end" }.join("\n")}
      p xs
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def maker(name) = pick(["xs.#{name}", "xs.#{name}", "pass(xs)"]) + pick(["", "", "", "", ".with_index", ".each_with_index", ".with_index(1)"])

  # 配列を回している途中で書き換える
  CHANGES = ["xs[0] = 9", "xs[1] = 8", "xs.push(7)", "xs.pop", "xs.clear", "xs.delete(1)"].freeze

  def use(e)
    return "p #{e}.next\n  #{pick(CHANGES)}\n  p #{e}.#{pick(%w[next peek first to_a])}\n  p #{e}.next" if @change && @rng.rand(2).zero?
    return "p #{e}.#{pick(%w[each map select sort_by flat_map each_with_index])} { |x| #{pick(CHANGES)} if xs.size < 6; #{pick(BODIES)} }" if @change && @rng.rand(3).zero?

    one = "{ |x| #{pick(BODIES)} }"
    split = "{ |(x, y), i| #{pick(["p [x, y, i]", "y", "(p [x, y, i]; i == 1)"])} }"
    two = pick(["{ |x, i| #{pick(PAIR_BODIES)} }", "{ |x, i| #{pick(PAIR_BODIES)} }", split])
    pick([
           "p #{e}.each #{one}", "p #{e}.each #{one}", "p #{e}.each { |x, i| p [x, i] }", "p #{e}.each { |x| break x }", "#{e}.each #{one}",
           "p #{e}.with_index #{two}", "p #{e}.with_index(#{pick([0, 1, -2, "nil"])}) #{two}", "p #{e}.each_with_index #{two}",
           "p #{e}.with_object([]) { |x, m| m << x }", "p #{e}.each_with_object([]) { |x, m| m << x }",
           "p #{e}.size", "p #{e}.class", "p #{e}", "puts #{e}.inspect", "p [#{e}]", "p #{e}.is_a?(Enumerator)", "p #{e}.is_a?(Enumerable)",
           "p #{e}.to_a", "p #{e}.entries", "p #{e}.first", "p #{e}.first(2)", "p #{e}.count", "p #{e}.include?(1)", "p #{e}.map #{one}", "p #{e}.map { |x, i| [i, x] }", "p #{e}.select #{one}",
           "p #{e}.next", "p [#{e}.next, #{e}.next]", "p #{e}.peek", "4.times { p #{e}.next }", "p #{e}.next\n  #{e}.rewind\n  p #{e}.next",
           "p #{e}.nope", "p #{e}.group_by #{one}", "p #{e}.partition #{one}", "p #{e}.any? #{one}", "p #{e}.each_slice(2) { |x| p x }.class", "p #{e}.lazy.map { |x| x }.first(1)", "p #{e}.sum", "p #{e}.each.size",
           "p 1 + #{e}", "p [1, 2].zip(#{e})", "p Array(#{e})"
         ])
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 100)
  SemanticsCompare.run("stored-enum-check", opts) { |rng| StoredEnumCase.new(rng).source }
end
