# frozen_string_literal: true

# 名前を渡す inject・reduce（harness/source_rewrite_inject.rb）と、ブロックなしの find・sort_by など（harness/source_rewrite_enum_blockless.rb）の
# 書き換えで、値・評価の順・例外が変わらないかのランダムな差分テスト（docs/decisions/2026-12-24-inject-names.md）。
#
#   $CRUBY harness/enum_name_check.rb [--seed N] [--count N] [--semantics N]
#
# いろいろな受け手・名前・初めの値と、Enumerator の回し方を組み合わせたプログラムを作り、書き換えの前と後を CRuby で動かして出力を比べる。
# 続けて、呼び出しが1つだけのプログラムを意味論でも動かし、CRuby と比べる（意味論の Enumerator は to_a などでブロックから返す値が
# CRuby と違うので、書き換えた文面を CRuby で動かすだけでは、書き換えてはいけない形が見つからない）。

require "optparse"
require "etc"
require "fileutils"
require "json"
require_relative "ast"
require_relative "rewrite_output"
require_relative "runners"

opts = { seed: 7, count: 600, semantics: 160 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--semantics N", Integer) { opts[:semantics] = _1 }
end.parse!

class EnumNameProgram
  HEAD = <<~RUBY
    class Bag
      include Enumerable
      def initialize(*xs) = @xs = xs
      def each
        @xs.each { |x| yield x }
        self
      end
    end
    class Plain
      def find = :mine
      def sort_by = :sorted
    end
    class V
      attr_reader :n
      def initialize(n) = @n = n
      def join(o) = V.new(@n * 10 + o.n)
      def inspect = "V(\#{@n})"
    end
    def note(v) = (puts "note \#{v.inspect}"; v)
    def fold(a, x) = a.inject(x)
    def rest(a, *r) = a.reduce(*r)
    xs = [3, 1, 2]
    bag = Bag.new(4, 6, 5)
    h = { a: 1, b: 2 }
    op = :+
  RUBY
  LISTS = ["xs", "note(xs)", "[12, 18, 24]", "(1..4)", "bag", "[]", "[7]", "h", "%w[a b]", "[[1], [2, 3]]", "[V.new(1), V.new(2)]", "nil", "5"].freeze
  NAMES = [":+", ":-", ":*", "op", ":gcd", ":lcm", "\"+\"", "note(:max)", ":nope", ":join", "3", "nil", ":concat", "xs.size.even? ? :+ : :*", ":&", ":fdiv"].freeze
  SEEDS = ["1", "nil", "note(10)", "\"s\"", "[]", "2.5", "xs.pop"].freeze
  BARE = %w[find detect find_index index rindex take_while drop_while sort_by group_by min_by max_by minmax_by partition collect_concat map select reject filter_map flat_map each_with_index
            each_slice(2) each_cons(2) each_slice(0) reverse_each each_entry find(->\ {\ :none\ })].freeze
  ONE = ["{ |x| note(x) }", "{ |x| x == 1 }", "{ |x| x.to_s.size }", "{ |x, y| [x, y] }", "{ |x| break x }", "{ nil }", "{ |x| next 3 if x == 1; 0 }"].freeze
  TWO = ["{ |x, i| i }", "{ |x, i| note([x, i]); -i }", "{ |(x, y), i| i == 1 }", "{ |x, i| break i if i == 1; true }"].freeze

  def initialize(rng) = @rng = rng

  def source(calls = 4 + @rng.rand(5))
    lines = Array.new(calls) { "begin; #{call}; rescue ArgumentError, TypeError, NoMethodError => err; puts err.class, err.message; end\np xs" }
    [HEAD.chomp, *lines].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def call
    case @rng.rand(8)
    when 0 then "p #{pick(LISTS)}.#{pick(%w[inject reduce])}(#{pick(NAMES)})"
    when 1 then "p #{pick(LISTS)}.#{pick(%w[inject reduce])}(#{pick(SEEDS)}, #{pick(NAMES)})"
    when 2 then "p fold(#{pick(LISTS)}, #{pick(NAMES)})"
    when 3 then "p rest(#{[pick(LISTS), *Array.new(@rng.rand(4)) { pick(NAMES + SEEDS) }].join(", ")})"
    when 4 then "p((#{pick(LISTS + ["Plain.new"])}.#{pick(BARE)}).class)"
    when 5 then "e = #{pick(LISTS)}.#{pick(BARE)}; p((e.each #{pick(ONE)}).then { |v| v.is_a?(Bag) ? :bag : v })"
    when 6 then "p((#{pick(LISTS)}.#{pick(BARE)}.#{pick(["with_index", "with_index(1)", "each_with_index"])} #{pick(TWO)}).then { |v| v.is_a?(Bag) ? :bag : v })"
    else "p #{pick(LISTS)}.#{pick(BARE)}#{pick([".to_a", ".first(2)", ".map { |x| [x] }", ".count"])}"
    end
  end
end

rng = Random.new(opts[:seed])
changed = 0
cut = 0
opts[:count].times do |i|
  source = EnumNameProgram.new(rng).source
  rewritten = SourceRewrite.apply(source)
  next if rewritten == source

  before, status = output(source)
  next unless status == 0

  changed += 1
  after, status = output(rewritten)
  cut += 1 if status == 3
  next if status == 3 ? before.start_with?(after) : status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "enum-name-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "enum-name-check: 比べられたものがありません" if changed.zero?
puts "enum-name-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本（途中で対象外になった #{cut} 本を含む）は全部同じ"

dir = File.join(ROOT, "build", "enum-name-check", opts[:seed].to_s)
FileUtils.mkdir_p(dir)
queue = Queue.new
opts[:semantics].times { |i| queue << [i, EnumNameProgram.new(rng).source(1)] }
same = Queue.new
bad = Queue.new
Array.new([Etc.nprocessors, 4].min) do
  Thread.new do
    until queue.empty?
      i, source = queue.pop(true) rescue break
      src = File.join(dir, "case#{i}.rb")
      File.write(src, source)
      json = begin
        JSON.generate(SpinelAst.program(source, src))
      rescue SpinelAst::Unsupported
        next
      end
      lean = run_lean(json, "cruby", timeout: 20)
      next if %w[LeanOutOfModel LeanOutOfFuel].include?(lean.exc)

      cruby = run_cruby(src, timeout: 20)
      cruby.stdout == lean.stdout && cruby.status == lean.status && cruby.exc == lean.exc ? same << i : bad << "#{src}\n  CRuby  #{cruby.show}\n  意味論 #{lean.show}"
    end
  end
end.each(&:join)
abort [*Array.new(bad.size) { bad.pop }, "enum-name-check: 意味論が CRuby と違う結果になりました（--seed #{opts[:seed]}）"].join("\n") unless bad.empty?
abort "enum-name-check: 意味論と比べられたものが少なすぎます（#{same.size} / #{opts[:semantics]} 本）" if same.size < opts[:semantics] / 4
puts "enum-name-check: 呼び出しが1つの #{opts[:semantics]} 本のうち、読めて意味論で定まる #{same.size} 本は CRuby と全部同じ"
