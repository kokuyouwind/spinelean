# frozen_string_literal: true

# 中身のわからない値 k を `&k` で渡す呼び出しと、組み込みのメソッドと同じ名前の自作のメソッドにブロックを書く呼び出しの、
# ランダムな差分テスト（docs/decisions/2026-12-24-block-values.md）。
#
#   $CRUBY harness/block_value_check.rb [--seed N] [--count N] [--spinel]
#
# 受け手（組み込みの値、yield で呼ぶクラス、`&blk` を受け取るクラス、その子）と、k（Proc・lambda・Symbol・Hash・nil・渡せない値）を
# 組み合わせたプログラムを作り、CRuby と意味論（CRuby モード）の出力を比べる。--spinel で、Spinel と意味論（Spinel モード）も比べる。

require "etc"
require_relative "runners"

seed = 1
count = 240
spinel = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--spinel" then spinel = true
  else abort "usage: harness/block_value_check.rb [--seed N] [--count N] [--spinel]"
  end
end

class BlockValueProgram
  HEAD = <<~RUBY
    class A
      def initialize(a) = @a = a
      def each(&b) = @a.each(&b)
      def map(&b) = @a.map(&b)
      def go(x) = yield(x)
      def two(x)
        yield x, x + 1
      end
      def hold(&b) = b ? b.call(@a[0]) : :none
      def pass(x, &b) = go(x, &b)
      def fetch(x) = block_given? ? yield(x) : :bare
    end
    class B < A
      def each
        @a.each { |x| yield x }
        :b
      end
      def go(x, &b) = b.nil? ? 0 : b.call(x)
      def two(x) = yield(x * 2, x)
    end
    class M
      def map = yield(5)
      def select(&b) = [b.call(1), 2]
      def tally = 9
    end
    class E
      include Enumerable
      def each
        yield 1
        yield 2
      end
    end
    def one(x) = yield(x)
    def top(x, &b) = one(x, &b)
    def held(x, &b) = b.nil? ? :nil : b.call(x)
  RUBY
  # 渡す値の数が、場所で変わるメソッド。each があると、Enumerable のクラスの読み方も変わるので、入れない回もある
  UNEVEN = <<~RUBY
    class W
      def each
        yield 1
        yield [2, 3]
        yield 4, 5
      end
      def go(*xs)
        yield
        yield(*xs)
      end
    end
  RUBY
  VALUES = ["proc { |x| [x, o] }", "proc { |x, y| [y, x] }", "proc { |x, y, z| [x, y, z] }", "lambda { |x| [x] }", "lambda { |x, y| [x, y] }", ":to_s", ":size", ":succ", ":nope", "nil", "{ 1 => 5, \"a\" => 6 }", "3",
            "proc { |x, y| y <=> x }", "proc { |x| next 7 if x == 1; x }"].freeze
  OBJECTS = {
    "A.new([1, 2, 3])" => %w[each map go(1) two(1) hold pass(2) fetch(1)], "B.new([1, 2])" => %w[each map go(1) two(1) hold pass(2) fetch(1)], "M.new" => %w[map select],
    "E.new" => %w[each map select reject sort_by min_by any? find partition first count each_with_index], "W.new" => %w[each go(6) go(6,7)],
    "[4, 5].each_with_index" => %w[each map select reject flat_map], "[[1, 2]].each" => %w[map each select],
    "[1, 2, 3]" => %w[each map select tap then count any? inject sort_by find_all delete(1) fill uniq! sort! include?(1) size each_with_index first group_by partition zip([7,8,9]) fetch(1,0) fetch(9,0) fetch(1) fetch(9)
                      slice_when chunk chunk_while bsearch bsearch_index grep(1..2) at(0) dig(1) transpose push(4) each_slice(2) min_by reject flat_map
                      minmax max(2) min(2) max(0) max(-1) index(2) index(9) find_index(1) rindex(3) sort_by.with_index sort_by.with_index(1) group_by.with_index take_while.with_index drop_while.each_with_index find.with_index(2) find_index.with_index partition.with_index min_by.with_index max_by.each_with_index],
    "[[1, 2], [3, 4]]" => %w[each map to_h zip([5,6]) tap count find_all each_with_index flat_map select inject group_by.with_index sort_by.with_index find.with_index max(1) minmax], "[\"a\", \"bc\"]" => %w[each map sort_by group_by uniq! find_all count tap],
    "[]" => %w[each map inject first fetch(0) sort! fill], "(1..3)" => %w[to_h each map select inject include?(1) partition find_all count minmax max(2) min(1) sort_by.with_index take_while.with_index(1) find.each_with_index], "4" => %w[times tap then],
    "{ 1 => 2, 3 => 4 }" => %w[merge({1=>5,7=>8}) merge!({1=>5}) update({3=>0}) fetch(1,0) fetch(9,0) each map select count transform_values transform_keys! transform_values! fetch(1) fetch(9) delete(1) delete(9) size any? reject find detect find_all collect each_pair keep_if delete_if sort_by group_by each_with_index dig(1) take(1)], "{}" => %w[each map fetch(1)],
    "\"a1b\"" => ["gsub(/[a-z]/)", "sub(\"a\")", "chars", "bytes", "lines", "codepoints", "delete(\"a\")", "size", "tap", "then", "each_char"],
  }.freeze
  # 比べるブロックを呼ぶ順は、意味論と CRuby で違ってよい（出力すると対象外になる）ので、minmax などには p のないものを渡す。
  # `p` で見せる前に、番地や、Enumerator の inspect を見せない形にする
  BLOCKS = ["{ |x| p x }", "{ |x| next 5 if x == 1; x }", "{ |x| break o if x == 2; o += 1; x }", "{ |x| o += 1; [x, o] }", "{ |x, y| p [x, y] }", "{ |x| return p(x) if o > 1; o += 2 }",
            "{ |x, y| y <=> x }", "{ |x, y| x <=> y }", "{ |x, i| i }", "{ |x, i| next i > 1 }", "{ |x, i| break i if i == 1; [i, o] }", "{ |x| [1, 2].each { |y| break if y == x; o += y }; o }"].freeze

  def initialize(rng) = @rng = rng

  def source
    uneven = @rng.rand < 0.3
    objects = uneven ? OBJECTS : OBJECTS.except("W.new")
    cases = Array.new(2) do |i|
      # 同じ呼び出しを、それが書ける受け手2つに使う
      object = pick(objects.keys)
      c = pick(OBJECTS[object])
      other = pick(objects.select { |_, cs| cs.include?(c) }.keys)
      block = @rng.rand < 0.4 && !%w[fill sort! slice_when chunk chunk_while].include?(c)
      call = if block then "v.#{c} #{pick(c.start_with?("minmax", "max(", "min(") ? BLOCKS.grep_v(/\bp\b/) : BLOCKS)}"
             elsif @rng.rand < 0.2 then "#{pick(["one(1", "top(1", "held(1"])}, &k)"
             else c.end_with?(")") ? "v.#{c[0..-2]}, &k)" : "v.#{c}(&k)"
             end
      <<~RUBY
        def case#{i}(v, k, o)
          r = #{call}
          p(r.is_a?(Enumerator) ? :enum : r.is_a?(A) || r.is_a?(M) ? r.class : r)
          p o
        rescue ArgumentError, TypeError, NoMethodError, KeyError, IndexError, FrozenError, LocalJumpError => e
          p e.class
        end
        o = #{@rng.rand(3)}
        ks = [#{Array.new(2) { pick(VALUES) }.join(", ")}]
        [#{object}, #{other}].each_with_index { |v, i| case#{i}(v, ks[i], i) }
      RUBY
    end
    "#{HEAD}#{UNEVEN if uneven}#{cases.join}"
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
sources = Array.new(count) { BlockValueProgram.new(rng).source }
build = File.join(ROOT, "build", "block_value_check")
FileUtils.mkdir_p(build)
jobs = [Etc.nprocessors, 4].min
pipes = Array.new(jobs) do |j|
  r, w = IO.pipe
  pid = fork do
    r.close
    out = sources.each_with_index.filter_map do |s, i|
      next unless i % jobs == j

      path = File.join(build, "#{seed}_#{i}.rb")
      File.write(path, s)
      begin
        json = JSON.generate(SpinelAst.program(s, path), max_nesting: 0)
      rescue SpinelAst::Unsupported => e
        next [i, :unread, e.message]
      end
      runs = [[run_cruby(path, timeout: 30), run_lean(json, "cruby", timeout: 60)]]
      runs << [run_spinel(path, build, timeout: 60), run_lean(json, "spinel", timeout: 60)] if spinel
      bad = runs.find do |want, got|
        got.exc == "LeanOutOfModel" ? !want.stdout.start_with?(got.stdout) : want.to_h != got.to_h
      end
      next [i, :bad, "期待: #{bad[0].show}\n実際: #{bad[1].show}"] if bad

      [i, runs[0][1].exc == "LeanOutOfModel" ? :cut : :same, runs[0][1].stdout.lines.size]
    end
    w.write(Marshal.dump(out))
    w.close
    exit!(0)
  end
  w.close
  [pid, r]
end
results = pipes.flat_map { |pid, r| Marshal.load(r.read).tap { Process.wait(pid) } }.sort_by(&:first)
if (i, _, why = results.find { _1[1] == :bad })
  puts sources[i].delete_prefix(BlockValueProgram::HEAD), why
  abort "block-value-check: #{i} 本目で違う出力になりました（--seed #{seed}）"
end
n = results.map { _1[1] }.tally
abort "block-value-check: 最後まで比べられたものがありません" unless n[:same]
puts "block-value-check: ok（#{count} 本のうち、最後まで一致 #{n[:same]} 本、途中で対象外 #{n[:cut] || 0} 本（そこまでは一致）、読めない #{n[:unread] || 0} 本）"
