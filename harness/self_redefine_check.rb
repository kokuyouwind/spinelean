# frozen_string_literal: true

# 自分を `define_singleton_method` で定義し直すクラスの関数、Proc の写しと `equal?`、自作の merge がある所の `Hash#merge` のブロックの、
# ランダムな差分テスト（docs/decisions/2026-12-25-self-redefine.md）。
#
#   $CRUBY harness/self_redefine_check.rb [--seed N] [--count N] [--kind memo|same|merge] [--spinel]
#
# CRuby と意味論（CRuby モード）の出力を比べる。意味論が対象外で止まったときは、そこまでの出力を比べる。

require_relative "runners"

seed = 1
count = 120
kinds = %w[memo same merge]
spinel = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--kind" then kinds = [args.shift]
  when "--spinel" then spinel = true
  else abort "usage: harness/self_redefine_check.rb [--seed N] [--count N] [--kind #{kinds.join("|")}] [--spinel]"
  end
end

class SelfRedefineProgram
  def initialize(rng, kind) = (@rng, @kind = rng, kind)

  def source = send(@kind)

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  # 継承した3つのクラスと、extend したクラスから、呼ぶ順を変えて呼ぶ
  def memo
    build, body, store = pick([["map = {}", "map", "[:%d] = %d"], ["map = []", "map", ".push(%d + %d)"], ["n = 10", "n += 1", ""], ["n = 10", "n", ""],
                               ["map = { a: 1 }", "map.size", ""], ["map = {}", "Base.size; map", "[:%d] = %d"], ["map = {}", "name; map", "[:%d] = %d"]])
    store = format(store.sub(":%d", ":k%d"), @rng.rand(3), @rng.rand(9)) unless store.empty?
    var = build[/\A\w+/]
    f = pick(%w[table memo cached?])
    inside = pick(["", "", "#{var} = #{var}.dup\n", "puts \"made by \#{name}\"\n", "return #{var} if name == \"Low\"\n"])
    text = <<~RUBY
      #{build}
          #{inside}#{pick(["", "self."])}define_singleton_method(:#{f}) { #{body} }
          #{pick([var, var, "[#{var}, 1]", ""])}
    RUBY
    calls = Array.new(9) { "#{pick(%w[Base Mid Low Mix])}.#{f}" }
    other = pick(["", "", "", "def self.#{f} = :own", "def #{f} = :instance"])
    <<~RUBY
      class Base
        def self.size = 3
        def self.#{f}
          #{text.strip}
        end
      end
      class Mid < Base; end
      class Low < Mid
        #{other}
      end
      module Keep
        def kept
          m = [1]
          define_singleton_method(:kept) { m << m.size; m }
          m
        end
      end
      class Mix < Low
        extend Keep
      end
      class Last < Mix; end
      def show(c, v) = p([c, v])
      #{calls.each_with_index.map { |c, i| store.empty? || i.odd? || (store.start_with?("[") && body != "map") ? "show(#{i}, #{c})" : "begin; #{c}#{store}; rescue NoMethodError; p :no; end" }.join("\n")}
      #{Array.new(4) { "p #{pick(%w[Mix Last])}.kept" }.join("\n")}
    RUBY
  end

  MADE = ["proc { |x| (x || 0) + n }", "lambda { |x| x * 2 }", "->(x) { n += x }", "Proc.new { |x| [x, n] }"].freeze

  # Proc の写しどうしの equal?・==・eql? と、写しを呼んだ結果
  def same
    names = %w[a b c d]
    lines = ["n = 1", "a = #{pick(MADE)}", "b = #{pick(["a", "a.dup", "a.clone", pick(MADE)])}", "c = #{pick(["b.dup", "a.clone.dup", "b", "a"])}",
             pick(["d = c.dup", "d = c.dup", "d = a", "d = a.dup", "d = nil", "d = a.dup if n > 5", "d = a\nd = c.dup"])]
    asks = Array.new(6) do
      x, y = pick(names), pick(names)
      x += pick(["", "", ".dup", ".clone"]) if x != "d"
      pick(["p #{x}.equal?(#{y})", "p #{x}.equal?(#{y})", "p #{x} == #{y}", "p #{x} != #{y}", "p #{x}.eql?(#{y})"])
    end
    calls = names.first(3).map { |x| "p #{x}.call(3), #{x}.lambda?" }
    loop = pick(["", "", "", "", "q = nil\n2.times { |i| r = proc { i }; p r.equal?(q); q = r }", "q = nil\n2.times { |i| r = proc { i }; s = r; p s.equal?(r), r.dup.equal?(s) }"])
    [*lines, *asks, *calls, loop, *asks.first(2)].join("\n")
  end

  # Hash と自作のクラスの値の両方に、何行かのブロックを付けて merge を呼ぶ
  def merge
    f = pick(%w[merge merge! update])
    out = pick(["old + new", "[old, new]", "key == :a ? old : new", "break :stop if new == 4\n    old"])
    <<~RUBY
      class Box
        def initialize(h) = @h = h
        def #{f}(other, &block) = Box.new(@h.#{f}(other, &block))
        def to_h = @h
      end
      count = 0
      [{ a: 1, b: 2 }, Box.new({ a: 5 }), {}].each do |x|
        r = x.#{f}({ a: 3, c: 4 }) do |key, old, new| # 重なったとき
          count += 1

          #{out}
        end
        p r.is_a?(Box) ? r.to_h : r, x.to_h
        s = x.#{f}({ a: #{@rng.rand(5)} })
        p s.to_h, count
      end
    RUBY
  end
end

build = File.join(ROOT, "build", "self_redefine_check")
FileUtils.mkdir_p(build)
tally = Hash.new(0)
bad = 0
jobs = Queue.new
count.times { jobs << _1 }
lock = Mutex.new
report = ->(text) { lock.synchronize { puts text } }
Array.new(4) do
  Thread.new do
    while (i = begin; jobs.pop(true); rescue ThreadError; nil; end)
      path = File.join(build, "#{kinds[i % kinds.size]}#{seed}_#{i}.rb")
      src = SelfRedefineProgram.new(Random.new(seed * 100_003 + i), kinds[i % kinds.size]).source
      File.write(path, src)
      begin
        json = JSON.generate(SpinelAst.program(src, path), max_nesting: 0)
      rescue SpinelAst::Unsupported => e
        lock.synchronize { tally["読めない: #{e.message.sub(/ \(line.*/, "")}"] += 1 }
        next
      end
      c = run_cruby(path, timeout: 20)
      l = run_lean(json, "cruby", timeout: 60)
      stopped = l.exc.to_s == "LeanOutOfModel"
      got, want = l.stdout.lines, c.stdout.lines
      same = stopped ? want[0, got.size] == got : l.to_h == c.to_h
      lock.synchronize { tally[same ? stopped ? "途中まで一致（対象外で止まる）" : "一致" : "不一致"] += 1; bad += 1 unless same }
      unless same
        at = want.zip(got).index { |a, b| a != b } || want.size
        report.("self-redefine-check: #{path} が違う（#{at + 1} 行目から）\n  CRuby:  #{want[at].inspect}\n  意味論: #{got[at].inspect} #{l.exc}")
      end
      next unless spinel

      s = run_spinel(path, build, timeout: 60)
      report.("Spinel が CRuby と違う: #{path}") if s.to_h != c.to_h
    end
  end
end.each(&:join)

tally.sort_by { |_, n| -n }.each { |k, n| puts "  #{n} #{k}" } if ENV["VERBOSE"]
abort "self-redefine-check: 失敗（#{bad} 本）" if bad.positive?
abort "self-redefine-check: 一致したものが少なすぎる（#{tally["一致"]} / #{count}）" if tally["一致"] * 5 < count
puts "self-redefine-check: ok（#{count} 本のうち、一致 #{tally["一致"]}、対象外で止まるまで一致 #{tally["途中まで一致（対象外で止まる）"]}）"
