# frozen_string_literal: true

# proc の `return`・`break` と LocalJumpError を受け取る rescue、Proc でない値を `&` で渡す形、実行時に決まる名前の `Symbol#to_proc`・
# `Method#to_proc`、組み込みのメソッドと同じ名前の自作のメソッドに書いたブロックの、ランダムな差分テスト
# （docs/decisions/2026-12-25-block-passing.md）。
#
#   $CRUBY harness/block_passing_check.rb [--seed N] [--count N] [--kind jump|value|name|twin] [--spinel]
#
# CRuby と意味論（CRuby モード）の出力を比べる。意味論が対象外で止まったときは、そこまでの出力を比べる。

require_relative "runners"

seed = 1
count = 160
kinds = %w[jump value name twin]
spinel = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--kind" then kinds = [args.shift]
  when "--spinel" then spinel = true
  else abort "usage: harness/block_passing_check.rb [--seed N] [--count N] [--kind jump|value|name|twin] [--spinel]"
  end
end

class BlockPassingProgram
  def initialize(rng, kind) = (@rng, @kind = rng, kind)

  def source = send(@kind)

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def some(xs, n) = xs.shuffle(random: @rng).first(n)

  CATCH = ["rescue LocalJumpError => e\n  p e.message", "rescue => e\n  p e.class", "rescue StandardError\n  p :std", "rescue ArgumentError\n  p :arg", "rescue Exception => e\n  p e.class"].freeze
  ENDS = ["return v", "return [v, 1]", "return", "return p(v)", "break v", "break", "next v", "return v if v == 1; v + 5", "break v if v == 2; v + 5", "[1, 2].each { |x| return x if x == v }; 8",
          "[1, 2].each { |x| break if x == v }; 9", "begin; return v; ensure; p :in; end"].freeze
  MAKES = ["proc { |v| END }", "Proc.new { |v| END }", "keep { |v| END }", "lambda { |v| END }", "->(v) { proc { END }.call }"].freeze

  # 作るところ・呼ぶところ・受け取る rescue を組み合わせる
  def jump
    body = -> { pick(MAKES).sub("END") { pick(ENDS) } }
    guard = ->(call) { "begin\n  p(#{call})\n#{pick(CATCH)}\n#{pick(["", "else\n  p :else\n", "ensure\n  p :ens\n"])}end" }
    <<~RUBY
      def keep(&b) = b
      def now(x, &b)
        r = b.call(x)
        [:now, r]
      end
      def twice(x)
        yield x
        yield x + 1
      end
      def make = #{body[]}
      def orphan
        f = #{body[]}
        #{pick(["f", "[f][0]", "keep(&f)"])}
      end
      def live(n)
        f = #{body[]}
        #{guard["f.call(n)"]}
        #{pick(["[:live, n]", "now(n) { |v| #{pick(ENDS)} }", "twice(n) { |v| #{pick(ENDS)} }"])}
      end
      def deep(n, f = nil)
        g = f || proc { |v| return [:deep, n, v] }
        return deep(n - 1, g) if n > 0
        #{guard["g.call(7)"]}
        :bottom
      end
      #{guard["make.call(#{@rng.rand(1..3)})"]}
      #{guard["orphan.call(#{@rng.rand(1..3)})"]}
      p live(1), live(2)
      p deep(0), deep(2)
      #{guard["now(#{@rng.rand(1..3)}) { |v| #{pick(["break v", "next v", "break v if v == 2; v + 5"])} }"]}
      p((orphan.call(2) rescue $!.class))
    RUBY
  end

  NOT_PROCS = ["7", "2.5", "\"s\"", "[1]", "(1..2)", "Object.new", "Foo.new", "true", "false", "nil", ":succ", "{ 1 => 5 }", "proc { |x| [x, 1] }", "->(x) { [x] }", "method(:one)"].freeze

  # 呼び先は、組み込みのメソッドと自作のメソッド
  def value
    calls = ["[1, 2].map(&k)", "[1, 2].rindex(&k)", "[1].concat([2], &k)", "held(&k)", "yields(&k)", "\"ab\".size(&k)", "{ 1 => 2 }.min(&k)", "Foo.new.go(&k)", "[3, 1].each_with_index.map(&k)", "{ 1 => 2 }.each_key(&k)",
             "[1, 2].each_with_object([], &k)", "Foo.new.eql?(1, &k)", "2.eql?(2, &k)", "5.tap(&k)", "[2, 1].find(&k)"]
    <<~RUBY
      class Foo
        def go(&b) = b ? b.call(4) : :none
        def eql?(o, &b) = b ? b.call(o) : false
      end
      def one(x) = [:one, x]
      def held(&b) = b ? b.call(1) : :none
      def yields = block_given? ? yield(2) : :none
      ks = [#{some(NOT_PROCS, 5).join(", ")}]
      ks.each do |k|
        #{some(calls, 3).map { |c| "begin; p(#{c}); rescue TypeError, ArgumentError, NoMethodError => e; p e.class; p e.message if e.is_a?(TypeError); end" }.join("\n  ")}
      end
    RUBY
  end

  NAMES = [%w[upcase "up"+"case"], %w[reverse "esrever".reverse], %w[size "si"+"ze"], %w[succ ["succ"][0]], %w[center "cen"+"ter"], %w[nope "nope"], %w[zork ["zork"][0]], %w[to_s "to_"+"s"]].freeze

  def name
    k = pick(NAMES)[1]
    j = pick(NAMES)[1]
    uses = ["p f.call(\"ab\")", "p f.(\"ab\")", "p f[\"ab\"]", "p f.lambda?", "p f.call(\"ab\", 5)", "p f.call(\"ab\", 5, \"-\")", "p [\"xy\", \"z\"].map(&f)", "p((f.call rescue $!.class))", "p f === \"q\"",
            "p({ \"b\" => 1, \"a\" => 2 }.map(&f))", "p g.call(1)", "p g.call(1, 2)", "p h.call(3, 4, 5)", "p h.lambda?", "p [1, 2].map(&g)", "p((g.call rescue $!.message))", "p((h.call rescue $!.message))"]
    uses += ["p f.arity"] if @rng.rand < 0.3
    lines = some(uses, 4).map { |u| "begin; #{u}; rescue NoMethodError, ArgumentError, TypeError => e; p e.message; end" }
    <<~RUBY
      def opt(a, b = 10) = [a, b]
      def rest(a, *r) = [a, r]
      f = (#{k}).to_sym.to_proc
      f2 = (#{j}).to_sym
      g = method(:opt).to_proc
      h = method(:rest).to_proc
      #{lines.join("\n")}
      begin; p [\"ab\", \"c\"].map(&f2); rescue NoMethodError => e; p e.message; end
    RUBY
  end

  TWINS = { "tap" => ["{ |x| p x }", "{ |a, b| p [a, b] }", "{ |x| next 5 }"], "then" => ["{ |x| [x] }", "{ |a, b| [b, a] }", "{ |x| next 4 if x == 3; x }"], "size" => ["{ 7 }"], "last" => ["{ 7 }"],
            "chunk_while" => ["{ |a, b| b == a + 1 }"], "slice_when" => ["{ |a, b| b != a + 1 }"], "eql?(3)" => ["{ |x| x == 3 }"], "min" => ["{ |a, b| b <=> a }"], "merge({ 3 => 9 })" => ["{ |k, a, b| [k, a, b] }", "{ |k, a, b| a + b }"] }.freeze

  # 同じ名前の自作のメソッドと組み込みのメソッドを、同じ呼び出しから呼ぶ
  def twin
    m = pick(TWINS.keys)
    block = pick(TWINS[m])
    name = m[/\A\w+\??/]
    own = "def #{name}(#{"o, " if m.include?("(")}&blk) = blk ? [:own, #{pick(["blk.call(1, 2)", "blk.call(3)", "blk.arity"])}] : :bare"
    own = own.sub("blk.call(3)", "blk.call(1, 2, 3)").sub("blk.call(1, 2)]", "blk.call(1, 2, 3)]") if name == "merge"
    <<~RUBY
      class Own
        #{own}
      end
      def ask(v) = v.#{m} #{block}
      def give(v, &b) = v.#{m.end_with?(")") ? "#{m[0..-2]}, &b)" : "#{m}(&b)"}
      def shown(r) = r.is_a?(Enumerator) ? r.to_a : r
      vs = [Own.new, [1, 2, 4], { 3 => 4, 5 => 6 }, 3, "abc", nil, :s]
      vs.each do |v|
        begin; p(shown(ask(v)).then { |r| r.is_a?(Own) ? :self : r }); rescue NoMethodError, ArgumentError, TypeError => e; p e.class; end
        begin; p(shown(give(v) #{block}).then { |r| r.is_a?(Own) ? :self : r }); rescue NoMethodError, ArgumentError, TypeError => e; p e.class; end
        #{"begin; p(give(v)); rescue NoMethodError, ArgumentError, TypeError => e; p e.class; end" unless %w[tap then chunk_while slice_when].include?(m)}
      end
    RUBY
  end
end

build = File.join(ROOT, "build", "block_passing_check")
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
      src = BlockPassingProgram.new(Random.new(seed * 100_003 + i), kinds[i % kinds.size]).source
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
        report.("block-passing-check: #{path} が違う（#{at + 1} 行目から）\n  CRuby:  #{want[at].inspect}\n  意味論: #{got[at].inspect} #{l.exc}")
      end
      next unless spinel

      s = run_spinel(path, build, timeout: 60)
      report.("Spinel が CRuby と違う: #{path}") if s.to_h != c.to_h
    end
  end
end.each(&:join)

tally.sort_by { |_, n| -n }.each { |k, n| puts "  #{n} #{k}" } if ENV["VERBOSE"]
abort "block-passing-check: 失敗（#{bad} 本）" if bad.positive?
abort "block-passing-check: 一致したものが少なすぎる（#{tally["一致"]} / #{count}）" if tally["一致"] * 5 < count
puts "block-passing-check: ok（#{count} 本のうち、一致 #{tally["一致"]}、対象外で止まるまで一致 #{tally["途中まで一致（対象外で止まる）"]}）"
