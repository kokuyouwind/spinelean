# frozen_string_literal: true

# 組み込みのメソッドが受け取らない呼び出し（ないメソッド・個数の違う `*x`・数でない桁）と、空行で分ける `lines("")`、自作のメソッドと同じ名前の
# 組み込みのキーワード引数、`fetch_values` の KeyError の、ランダムな差分テスト（docs/decisions/2026-12-25-misfit-calls.md）。
#
#   $CRUBY harness/misfit_call_check.rb [--seed N] [--count N] [--kind missing|count|digits|lines|shared|errors] [--spinel]
#
# CRuby と意味論（CRuby モード）の出力を比べる。意味論が対象外で止まったときは、そこまでの出力を比べる。

require_relative "runners"

seed = 1
count = 180
kinds = %w[missing count digits lines shared errors]
spinel = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--kind" then kinds = [args.shift]
  when "--spinel" then spinel = true
  else abort "usage: harness/misfit_call_check.rb [--seed N] [--count N] [--kind #{kinds.join("|")}] [--spinel]"
  end
end

class MisfitCallProgram
  def initialize(rng, kind) = (@rng, @kind = rng, kind)

  def source = send(@kind)

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def some(xs, n) = xs.shuffle(random: @rng).first(n)

  VALUES = ["1", "2.5", "\"s\"", ":a", "nil", "true", "[1]", "{ a: 1 }", "(1..2)", "Plain.new", "Own.new"].freeze

  # 開き直したクラスに足したメソッドと、自作のクラスのキーワードを取るメソッドを、持たない値にも呼ぶ
  def missing
    k = pick(%w[Integer String Array NilClass Hash])
    body = pick(["[self, a]", "a + 1", "a + 1", "yield(a)"])
    <<~RUBY
      class #{k}
        def grow(a) = #{body}
      end
      class Plain; end
      class Own
        #{pick(["def grow(a) = [:own, a]", "attr_reader :other"])}
        def wide(a, k:) = [a, k]
      end
      def ask(label)
        r = yield
        p [label, r.is_a?(Own) || r.is_a?(Plain) ? :object : r]
      rescue NoMethodError => e
        p e.message#{pick(["", ", e.name"])}
      end
      [#{some(VALUES, 5).join(", ")}].each do |v|
        ask(:grow) { v.grow((puts "arg"; 3))#{" { |x| x + 5 }" if body.start_with?("yield")} }
        ask(:wide) { v.wide(1, k: (puts "kw"; 2)) } unless v.is_a?(Plain)
      end
    RUBY
  end

  HEADS = ["a", "a, b = 5", "a, b", "a, b = 5, c", "a, k: 1", "a, b, c, d = 1", "a = 1, b = 2"].freeze

  # `*x` の個数が合わない呼び出し
  def count
    rest = @rng.rand < 0.3
    shape = lambda do |tag|
      h = pick(rest ? ["a, *r", "a, b = 1, *r, c"] : HEADS)
      "def go(#{h}) = [:#{tag}, #{h.scan(/\*?\b([a-z]+)\b/).join(", ")}]"
    end
    size = -> { @rng.rand < 0.2 ? @rng.rand(5..20) : @rng.rand(0..4) }
    front = pick(["", "", "0, "])
    <<~RUBY
      class One
        #{shape[:one]}
      end
      class Two#{pick(["", " < One"])}
        #{shape[:two]}
      end
      #{shape[:top]}
      def ask = p(yield)
      [#{Array.new(4) { "(1..#{size[]}).to_a" }.join(", ")}].each do |xs|
        [One.new, Two.new].each { |o| begin; ask { o.go(#{front}*xs) }; rescue ArgumentError => e; p e.message; end }
        begin; ask { go(#{front}*xs) }; rescue ArgumentError => e; p e.message; end
        begin; ask { Hash.new(*xs)[0] }; rescue ArgumentError => e; p e.message; end
      end
    RUBY
  end

  DIGITS = ["nil", "1.7", "\"a\"", ":x", "[1]", "true", "1.0 / 0", "-1.0 / 0", "0.0 / 0", "-1.0", "0", "2", "-1", "Two.new"].freeze

  def digits
    xs = some(["15", "25", "-25", "2.55", "-0.5", "Rational(5, 3)", "Rational(-7, 2)", "1250.5"], 3)
    ds = some(DIGITS, 5)
    call = pick(["x.round(d, half: h)", "x.round(d, half: h)", "x.#{pick(%w[round floor ceil truncate])}(d)"])
    ds -= DIGITS - ["\"a\"", ":x", "[1]", "0", "2", "-1", "Two.new"] unless call.include?("half")
    <<~RUBY
      class Two
        def to_int = 2
      end
      [#{xs.join(", ")}].each do |x|
        [#{(ds + ["1"]).join(", ")}].each do |d|
          [#{call.include?("half") ? some([":up", ":even", ":down", ":zz", "nil", "\"even\""], 2).join(", ") : "nil"}].each do |h|
            p(#{call})
          rescue TypeError, ArgumentError, RangeError => e
            p e.class, e.message
          end
        end
      end
    RUBY
  end

  def lines
    text = -> { Array.new(@rng.rand(0..9)) { pick(["\\n", "\\n", "\\r", "a", "b,", "\\r\\n"]) }.join.then { |s| "\"#{s}\"" } }
    <<~RUBY
      def cut(s, sep, ch) = s.lines(sep, chomp: ch)
      def walk(s, sep, ch)
        r = []
        s.each_line(sep, chomp: ch) { |l| r << l }
        r
      end
      [#{Array.new(5) { text[] }.join(", ")}].each do |s|
        p s.lines(""), s.lines("", chomp: true), s.each_line("", chomp: #{pick(%w[true false])}).to_a
        [#{some(["\"\"", "\"\"", "\"\\n\"", "\",\"", "nil", "\"\\r\\n\""], 3).join(", ")}].each { |sep| p cut(s, sep, #{pick(%w[true false nil 1])}), walk(s, sep, #{pick(%w[true false])}) }
      end
    RUBY
  end

  # 組み込みと同じ名前の、キーワードを受け取る自作のメソッド
  def shared
    name, head, calls = pick([
      ["round", "*a, half: :none", ["round(half: :even)", "round(-1, half: :down)", "round(1, half: :up)", "round"]],
      ["step", "by:, to: 0", ["step(by: 2, to: 5).to_a", "step(to: 4, by: 1).to_a", "step(by: 2, to: 5) { |y| p y }.class"]],
      ["lines", "sep = \"-\", chomp: false", ["lines(chomp: true)", "lines(\"b\", chomp: true)", "lines(chomp: false)", "lines"]],
      ["each_line", "sep = \"-\", chomp: false", ["each_line(chomp: true) { |l| p l }.class", "each_line(\"b\", chomp: true) { |l| p l }.class"]]
    ])
    values = { "round" => ["2.5", "15", "-7", "Rational(5, 2)"], "step" => ["1", "1.5", "3"], "lines" => ["\"a\\nb\\n\"", "\"\""], "each_line" => ["\"a\\nb\\n\"", "\"ab\""] }[name]
    yields = name == "each_line" ? "yield [sep, chomp]; self" : "[:own, #{head.scan(/\b([a-z]+)\b(?=[,:]| =|\z)/).flatten.uniq.reject { |x| x == "none" }.join(", ")}]"
    <<~RUBY
      class Own
        def #{name}(#{head}); #{yields}; end
      end
      class Under < Own; end
      [#{[*some(values, 2), "Own.new", "Under.new"].shuffle(random: @rng).join(", ")}].each do |x|
        #{some(calls, 2).map { |c| "begin; p(x.#{c}); rescue TypeError, ArgumentError, NoMethodError => e; p e.class; end" }.join("\n  ")}
      end
    RUBY
  end

  def errors
    env = @rng.rand < 0.2
    <<~RUBY
      h = { #{some(["1 => 2", "\"a\" => 3", ":b => 4", "nil => 5"], 2).join(", ")} }
      ks = [#{some(["1", "\"a\"", ":b", "nil", "2.5", "[1]"], 3).join(", ")}]
      op = #{pick(%w[:* :+ :-])}
      def ask
        p yield
      rescue KeyError => e
        p e.message, e.key#{", e.receiver" unless env}
      rescue NoMethodError => e
        p e.message, e.name, e.args, e.receiver
      end
      ask { h.fetch_values(*ks) }
      ask { h.fetch_values(ks[0], ks[1]) }
      ask { h.fetch(ks[2]) }
      #{env ? "ask { ENV.fetch(\"SPINELEAN_NOT_SET\") }" : ""}
      [[1, 2], nil].each { |xs| ask { xs.#{pick(%w[inject reduce])}(#{pick(["", "10, "])}op) } }
      ask { [1, 2].slice(9..)&.reduce(op) }
    RUBY
  end
end

build = File.join(ROOT, "build", "misfit_call_check")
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
      src = MisfitCallProgram.new(Random.new(seed * 100_003 + i), kinds[i % kinds.size]).source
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
        report.("misfit-call-check: #{path} が違う（#{at + 1} 行目から）\n  CRuby:  #{want[at].inspect}\n  意味論: #{got[at].inspect} #{l.exc}")
      end
      next unless spinel

      s = run_spinel(path, build, timeout: 60)
      report.("Spinel が CRuby と違う: #{path}") if s.to_h != c.to_h
    end
  end
end.each(&:join)

tally.sort_by { |_, n| -n }.each { |k, n| puts "  #{n} #{k}" } if ENV["VERBOSE"]
abort "misfit-call-check: 失敗（#{bad} 本）" if bad.positive?
abort "misfit-call-check: 一致したものが少なすぎる（#{tally["一致"]} / #{count}）" if tally["一致"] * 5 < count
puts "misfit-call-check: ok（#{count} 本のうち、一致 #{tally["一致"]}、対象外で止まるまで一致 #{tally["途中まで一致（対象外で止まる）"]}）"
