# frozen_string_literal: true

# `Enumerator.new { |y| … }` の書き換え（harness/source_rewrite_generators.rb）のランダムな差分テスト
# （docs/decisions/2026-12-24-enumerator-new.md）。
#
# 値の渡し方・外の変数・self・制御の形が違う本体と、組み込みのメソッドや `next` での使い方をランダムに組み合わせ、書き換える前の
# プログラムを動かした CRuby と、書き換えたものを読んだ意味論の出力を比べる。--spinel をつけると Spinel とも比べる。
# --kind to_enum では、`to_enum(:m)`・`enum_for(:m)` の書き換え（harness/source_rewrite_enum_for.rb）を、harness/enum_for_program.rb の
# プログラムで同じように比べる（docs/decisions/2026-12-24-to-enum.md）。
# --kind cursor では、Fiber で1つずつ進める書き換え（harness/source_rewrite_cursors.rb）を、harness/cursor_program.rb のプログラムで比べる
# （docs/decisions/2026-12-25-enumerator-cursor.md）。
# --kind each では、Enumerable を include するクラスの each の書き換え（harness/source_rewrite_enum_each.rb）を、
# harness/enum_each_program.rb のプログラムで比べる（docs/decisions/2026-12-24-enum-each-forms.md）。
# --kind mixin では、Enumerable・Comparable を include したクラスの継承を、harness/mixin_program.rb のプログラムで比べる
# （docs/decisions/2026-12-24-mixin-inheritance.md）。
# 先に、値をまとめて渡しても同じになるメソッドの表（GeneratorPass::RAW）を CRuby で確かめる。
#
#   $CRUBY harness/generator_check.rb [--seed N] [--count N] [--kind new|cursor|to_enum|each|mixin] [--spinel]

require "optparse"
require "etc"
require_relative "runners"
require_relative "rewrite_output"
require_relative "cursor_program"
require_relative "enum_each_program"
require_relative "enum_for_program"
require_relative "mixin_program"

opts = { seed: 3, count: 800, kind: "new", spinel: false }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--kind KIND", %w[new cursor to_enum each mixin]) { opts[:kind] = _1 }
  o.on("--spinel") { opts[:spinel] = true }
end.parse!

# ブロックに渡る値が、`y.yield(*vs)` と、配列1つ（なければ nil）にまとめた `y.yield(vs)` で同じか
def packs?(name)
  args = { each_slice: [1], each_cons: [1], each_with_object: [[]], with_object: [[]], inject: [0], reduce: [0] }.fetch(name, [])
  [[[1, 2], [3, 4]], [[1], [2, 3, 4]], [[], [5]]].all? do |rows|
    seen = [false, true].map do |pack|
      e = Enumerator.new { |y| rows.each { |vs| pack && vs.size != 1 ? y.yield(vs.empty? ? nil : vs) : y.yield(*vs) } }
      got = []
      begin
        e.public_send(name, *args) { |a| got << a; a.hash.odd? }
      rescue StandardError => err
        got << err.class
      end
      got
    end
    seen[0] == seen[1]
  end
end

# cycle は終わらない。chunk・chunk_while・slice_* は、ブロックを後で呼ぶ
SKIPPED = %i[cycle lazy size rewind next peek next_values peek_values feed inspect + chunk chunk_while slice_when slice_before slice_after].freeze
raw = (Enumerable.instance_methods + Enumerator.instance_methods(false)).uniq.reject { SKIPPED.include?(_1) || packs?(_1) }.sort
table = SourceRewrite::GeneratorPass::RAW.sort
abort "generator-check: RAW が CRuby と違います: #{(raw - table) + (table - raw)}" unless raw == table

class GeneratorProgram
  HEAD = <<~RUBY
    def shout(v) = v.to_s + "!"
  RUBY
  DRAIN = <<~RUBY
    def drain(e)
      out = []
      loop do
        out << e.next
        break if out.size > 4
      end
      out
    end
  RUBY
  VALUES = ["1", "2", ":s", "nil", "\"t\"", "[7, 8]", "n", "n + 1", "xs", "xs[0]", "shout(n)", "[n, 3]"].freeze
  ONE = ["to_a", "first", "first(2)", "take(2)", "count", "include?(2)", "map { |v| [v] }", "each { |v| p v }", "select { |v| v }", "reject { |v| v }",
         "each_with_index { |v, i| p [i, v] }", "with_index(1).to_a", "each_with_index.map { |v, i| [i, v] }", "each_slice(2).to_a", "each_cons(2).to_a",
         "inject { |a, b| [a, b] }", "each_with_object([]) { |v, a| a << v }", "lazy.map { |v| [v, 0] }.first(2)", "find { |v| v }", "flat_map { |v| [v, v] }",
         "partition { |v| v }", "group_by { |v| v.to_s }", "tally", "uniq", "take_while { |v| v }", "drop(1)", "to_a.reverse", "each_entry.to_a", "min_by { |v| v.to_s }",
         "each { |v| break v }", "map { |v| next 0 if v; v }", "with_object([]).each { |v, a| a << v }", "any? { |v| v.nil? }", "sort_by { |v| v.to_s }"].freeze
  TWO = ["to_a", "first", "first(2)", "map { |a, b| [b, a] }", "each { |a, b| p [a, b] }", "each { |a| p a }", "count", "select { |a, b| b }", "each_with_index { |v, i| p [i, v] }",
         "to_h { |a, b| [a.to_s, b] }", "each_with_index.map { |(a, b), i| [i, b, a] }", "flat_map { |a, b| [a, b] }", "each_slice(2).to_a", "map { |v| [v] }", "find { |a, b| b }"].freeze
  ENDLESS = ["first(3)", "take(3)", "first", "lazy.map { |v| [v] }.first(2)", "lazy.select { |v| v }.first(2)", "each { |v| break v if v }", "take_while { |v| !v.nil? && v != 2 }.size",
             "each_with_index { |v, i| break i if i > 2 }", "find { |v| v }", "each_slice(2).first(2)", "include?(1)"].freeze
  NEXT = ["next", "peek", "next", "next", "rewind.class", "take(1)", "zip(e).first(2)"].freeze

  def initialize(rng) = @rng = rng

  # 1本に1つだけ作る。書き換えるかどうかは、ファイル全体の使い方で決まる
  def source
    text = chance(0.25) ? member : method
    HEAD + (text.include?("drain(") ? DRAIN : "") + text
  end

  private

  def chance(x) = @rng.rand < x
  def pick(xs) = xs.sample(random: @rng)
  def tried(call) = "begin; p(#{call}); rescue StandardError => err; puts err.class, err.message; end"

  def push(form)
    case form
    when :two then "y.yield(#{pick(VALUES)}, #{pick(VALUES)})"
    when :mixed then pick([push(:one), push(:two), "y.yield"])
    else pick(["y << #{pick(VALUES)}", "y << #{pick(VALUES)} << #{pick(VALUES)}", "(y << #{pick(VALUES)}) << 5", "y.yield(#{pick(VALUES)})", "y.yield #{pick(VALUES)}"])
    end
  end

  # pure なら、next で回し直しても同じになる文だけ（そうでない本体を next で使うものは、読めないことを確かめるために少し混ぜる）
  def statement(form, pure, depth = 0)
    simple = [-> { push(form) }] * 4
    simple << -> { "k = #{pick(%w[n 4 xs.size])}\n#{push(form)}\ny.yield(#{form == :two ? "k, k" : "k"})" }
    simple.push(-> { "puts \"in\"" }, -> { "total += 1" }, -> { "log << n" }, -> { "z = #{push(:one)}\np 1" }, -> { "raise ArgumentError, \"stop\" if n > 2" }) unless pure
    return pick(simple).call if depth > 1

    inner = -> { statement(form, pure, depth + 1) }
    nested = [-> { "if n > #{@rng.rand(1..4)}\n#{inner.call}\nelse\n#{inner.call}\nend" }, -> { "#{push(form)} if #{pick(["n.even?", "xs.empty?", "n < 3"])}" },
              -> { "xs.each { |v| #{form == :two ? "y.yield(v, n)" : "y << v"} }" }, -> { "xs.each do |v|\n#{inner.call}\nend" }, -> { "2.times { |i| y.yield(i#{", i" if form == :two}) }" },
              -> { "j = 0\nwhile j < 2\n#{inner.call}\nj += 1\nend" }, -> { "next if n > #{@rng.rand(1..6)}" }, -> { "# note\n#{push(form)} # more" }]
    nested << -> { "xs.each(&y)" } if form != :two
    nested << -> { "begin\n#{inner.call}\nensure\nputs \"end\"\nend" } unless pure
    (chance(0.5) ? pick(simple) : pick(nested)).call
  end

  def body(form, pure, endless)
    text = Array.new(@rng.rand(1..3)) { statement(form, pure) }.join("\n")
    text = "#{text}\ni = 0\nloop do\n#{push(form)}\ni += 1\nend" if endless
    text = "#{text}\n:done" if chance(0.4)
    text
  end

  def uses(form, pure, endless)
    if pure
      calls = Array.new(@rng.rand(2..5)) { tried("e.#{pick(endless ? NEXT - ["zip(e).first(2)"] : NEXT)}") }
      return chance(0.3) ? [*calls, tried("drain(e)")] : calls
    end

    list = endless ? ENDLESS : { one: ONE, two: TWO, mixed: TWO }[form]
    Array.new(@rng.rand(1..3)) { tried("e.#{pick(list)}") }
  end

  def plan
    pure = chance(0.35)
    [pick(pure ? %i[one one two] : %i[one one two mixed]), pure, chance(0.2)]
  end

  def method
    form, pure, endless = plan
    <<~RUBY
      def make(n, xs)
        total = 0
        log = []
        e = Enumerator.new do |y|
      #{body(form, pure && chance(0.8), endless)}
        end
        #{uses(form, pure, endless).join("\n  ")}
        p total, log
      end
      make(#{@rng.rand(1..4)}, #{pick(["[1, 2]", "[3]", "[4, 1, 2]"])})
    RUBY
  end

  # self と @x を使う本体と、`each` から作る Enumerator
  def member
    form, _, endless = plan
    <<~RUBY
      class Holder
        def initialize(n) = @n = n
        def twice(v) = [v, v]
        def items(n, xs)
          total = 0
          log = []
          Enumerator.new do |y|
      #{body(form, false, endless)}
            y.yield(@n#{", n" if form == :two})
            y.yield(twice(n)#{", self.twice(@n)" if form == :two})
          end
        end
        def bump = @n += 1
      end
      h = Holder.new(#{@rng.rand(1..4)})
      e = h.items(2, [6, 7])
      h.bump
      #{uses(form, false, endless).join("\n")}
    RUBY
  end
end

rng = Random.new(opts[:seed])
maker = { "new" => GeneratorProgram, "cursor" => CursorProgram, "to_enum" => EnumForProgram, "each" => EnumEachProgram, "mixin" => MixinProgram }.fetch(opts[:kind])
sources = Array.new(opts[:count]) { maker.new(rng).source }.select { Prism.parse(_1).success? }
queue = Queue.new
sources.each_with_index { |s, i| queue << [s, i] }
tally = Hash.new(0)
failures = []
build = File.join(ROOT, "build", "generator_check_#{opts[:kind]}")
FileUtils.mkdir_p(build)

compare = lambda do |source, i|
  json = JSON.generate(SpinelAst.program(source, "generator"), max_nesting: false)
  want, status = output(source)
  want = want.b.gsub(/(?<=:0x)\h{16}/, "0" * 16)
  next tally[:cruby] += 1 unless status == 0

  got = run_lean(json, "cruby", timeout: 30)
  # 意味論の対象外で止まったら、そこまでが同じ
  stopped = got.exc == "LeanOutOfModel"
  ok = stopped ? want.b.start_with?(got.stdout.b) : got.status.zero? && got.stdout.b == want.b
  tally[stopped ? :stopped : :same] += 1
  failures << [i, source, want, got.show] unless ok
  next if !opts[:spinel] || stopped

  path = File.join(build, "#{i}.rb")
  File.write(path, source)
  native = run_spinel(path, build, timeout: 60)
  model = run_lean(json, "spinel", timeout: 30)
  tally[:spinel] += 1 if native.to_h == model.to_h
  tally[:spinel_differs] += 1 if native.to_h != model.to_h
  File.write("#{path}.diff", "Spinel: #{native.show}\n意味論: #{model.show}\n") if native.to_h != model.to_h
rescue SpinelAst::Unsupported
  tally[:unread] += 1
end

Array.new(Etc.nprocessors) do
  Thread.new do
    while (item = (queue.pop(true) rescue nil))
      compare.call(*item)
    end
  end
end.each(&:join)

failures.min_by(&:first)&.then do |i, source, want, got|
  puts source, "--- CRuby", want, "--- 意味論", got
  abort "generator-check: #{failures.size} 本が違う（最初は #{i} 本目。--kind #{opts[:kind]} --seed #{opts[:seed]}）"
end
abort "generator-check: 比べられたものが少なすぎます: #{tally}" if tally[:same] < opts[:count] / 4
puts "generator-check（#{opts[:kind]}）: #{sources.size} 本のうち、CRuby と意味論が一致 #{tally[:same]} 本、途中まで一致して意味論の対象外 #{tally[:stopped]} 本、読めない #{tally[:unread]} 本#{"、CRuby が最後まで動かない #{tally[:cruby]} 本" if tally[:cruby] > 0}"
puts "  Spinel と一致 #{tally[:spinel]} 本、違う #{tally[:spinel_differs]} 本（#{build}/*.diff）" if opts[:spinel]
