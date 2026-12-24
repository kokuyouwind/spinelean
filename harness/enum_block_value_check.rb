# frozen_string_literal: true

# include Enumerable したクラスの each が `yield` の値を使うときの、CRuby と意味論の差分テスト
# （docs/decisions/2026-12-24-enumerable-block-value.md）。
#
# Enumerable のメソッドの呼び方（USES）と、値の見せ方が違う each（EACH）を総当たりする。--count N で、ランダムに組み立てた each も足す。
# Spinel は CRuby と違う値を返すので比べない（tests/programs/enumerable_block_value.rb の spinel-bug）。
#
#   $CRUBY harness/enum_block_value_check.rb [--seed N] [--count N]

require "optparse"
require "etc"
require_relative "runners"
require_relative "rewrite_output"

opts = { seed: 1, count: 100 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

USES = [
  "to_a", "entries", "sort", "sort { |a, b| b <=> a }", "map { |x| :v }", "flat_map { |x| [x, x] }", "select { |x| x > 1 }", "find_all { |x| nil }",
  "reject { |x| x > 1 }", "filter_map { |x| x }", "partition { |x| x > 1 }", "take_while { |x| x < 3 }", "drop_while { |x| x < 2 }",
  "find { |x| x > 2 }", "detect { |x| x == 9 }", "find_index(2)", "find_index { |x| x == 3 }", "include?(2)", "member?(9)",
  "count", "count(1)", "count { |x| :v }", "sum", "sum { |x| x + 1 }", "min", "max", "min { |a, b| b <=> a }", "max(2)",
  "inject { |a, b| a + b }", "inject(:+)", "reduce(5) { |a, b| a * b }", "first", "first(2)", "take(2)", "drop(1)",
  "any?", "any? { |x| x > 1 }", "all? { |x| x < 3 }", "all?(Integer)", "none? { |x| x > 5 }", "one? { |x| x == 1 }",
  "min_by { |x| -x }", "max_by { |x| -x }", "minmax", "minmax_by { |x| -x }", "sort_by { |x| -x }", "group_by { |x| x % 2 }",
  "tally", "tally({ 1 => 2 })", "uniq", "uniq { |x| x % 2 }", "compact", "to_h { |x| [x, 1] }", "zip([4, 5])", "zip([4, 5]) { |x| :z }",
  "reverse_each { |x| :r }", "each_entry { |x| [:e, x] }", "each_with_index { |x, i| [:v, x, i] }", "each_with_object([]) { |x, m| m << x; :q }",
  "each_slice(1) { |x| :w }", "each_slice(2) { |x| [:w, x] }", "each_cons(2) { |x| [:c, x] }"
].freeze

INNER = "class Inner\ndef each\np yield(1)\np yield(2)\np yield(3)\nend\nend\n"
EACH = {
  "そのまま出力" => "p yield(1)\np yield(2)\np yield(3)",
  "変数に入れる" => "[1, 2, 3].each { |x| r = yield x; p r }\nself",
  "値を見て抜ける" => "i = 0\nwhile i < 3\ni += 1\nreturn :stop if yield(i)\nend",
  "ほかのオブジェクトの each を回す" => "Inner.new.each { |x| yield x }"
}.freeze

# 値を1〜3個渡し、返った値を使うか捨てる each の本体
def random_each(rng)
  use = lambda do |v|
    y = "yield(#{v})"
    ["p #{y}", y, "log << #{y}", "p(#{y} ? :t : :f)", "return #{y} if #{v} > 2", "p [#{y}, #{v}]", "p(#{y}.nil?)", "r = #{y}\np r", "p(#{y} || 0)",
     "case #{y}\nwhen nil then p :nil\nelse p :other\nend", "p \"<\#{#{y}}>\""].sample(random: rng)
  end
  lines = Array.new(rng.rand(1..3)) { |i|
    [use.(i + 1), "[#{i + 1}, #{i + 2}].each { |v|\n#{use.("v").sub("return ", "next ")}\n}", "if @n > #{rng.rand(0..3)}\n#{use.(i + 1)}\nelse\n#{use.(i + 2)}\nend"].sample(random: rng)
  }
  "log = []\n#{lines.join("\n")}\np log.size"
end

def program(body, use)
  "#{INNER if body.include?("Inner")}class C\ninclude Enumerable\ndef initialize = @n = 2\ndef each\n#{body}\nend\nend\n" \
    "r = C.new.#{use}\nputs r.is_a?(C) ? \"C\" : r.inspect\n"
end

rng = Random.new(opts[:seed])
sources = EACH.values.product(USES).map { |body, use| program(body, use) }
fixed = sources.size
sources += Array.new(opts[:count]) { program(random_each(rng), USES.sample(random: rng)) }
queue = Queue.new
sources.each_with_index { |source, i| queue << [source, i < fixed] }
queue.close
tally = Hash.new(0)
failures = []
lock = Mutex.new

compare = lambda do |source|
  want, status = output(source)
  next [:cruby, nil] unless status.zero?

  got = run_lean(JSON.generate(SpinelAst.program(source, "block_value"), max_nesting: false), "cruby", timeout: 30)
  next [:stopped, nil] if got.exc == "LeanOutOfModel" && want.start_with?(got.stdout)

  got.status.zero? && got.stdout == want ? [:same, nil] : [:different, "#{source}\nCRuby: #{want.inspect}\n意味論: #{got.stdout.inspect} #{got.exc}"]
end

Array.new(Etc.nprocessors) {
  Thread.new {
    while (source, always = queue.pop)
      kind, text = compare.call(source)
      lock.synchronize { tally[kind] += 1; tally[:fixed] += 1 if always && kind == :same; failures << text if text }
    end
  }
}.each(&:join)

puts "enum-block-value-check: #{sources.size} 本: 一致 #{tally[:same]}、意味論の対象外 #{tally[:stopped]}、CRuby で例外 #{tally[:cruby]}、違い #{tally[:different]}（種 #{opts[:seed]}）"
puts failures.first(3)
# 総当たりの分は、どれも CRuby と最後まで一致する。対象外に変わったものがあれば知らせる
abort "enum-block-value-check: 総当たり #{fixed} 本のうち、最後まで一致したのは #{tally[:fixed]} 本だけ" if tally[:fixed] < fixed
exit 1 if failures.any?
