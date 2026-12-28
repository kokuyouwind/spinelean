# frozen_string_literal: true

# `Thread.new { … }` の書き換えの条件（どの順に切り替わっても結果が同じ）のランダムな検査（docs/decisions/2026-12-24-thread.md）。
#
#   $CRUBY harness/thread_check.rb [--seed N] [--count N] [--runs N] [--shared] [--loosen NAME]
#
# スレッドを何本か作り、間に main の文をはさんで待つプログラムを作る。順による文（ロックなしの足し算、同じ配列への <<、
# 読まれている変数の書き換えなど）も混ぜる。
#
# - 読めたプログラム: CRuby で、行ごとに Thread.pass か短い sleep を乱数で差し込みながら runs 回動かし、Spinel でも runs 回動かす。
#   どの回の出力も、意味論（CRuby モード）の出力と同じはず。意味論が対象外で止まったら、そこまでの出力がどの回とも同じはず
# - 読めなかったプログラム: CRuby で同じように動かし、回によって出力が変わるものを数える。1本もなければ、差し込みが効いていない
#
# - tests/thread_order/*.rb: 結果が順によるか、順によらないと文面から言えない、手で書いた短いプログラム。どれも、読めないか、対象外で止まる
#
# --shared は、いくつものスレッドが書き込む入れ物の形だけを作る。
# --loosen は、条件の1つをわざとゆるめて流す（LOOSE の名前）。食い違いで落ちれば、この検査がその条件の抜けに気づけることがわかる。
#
# 何回動かしても同じだったことは、どの順でも同じことの証明ではない（docs/trust-boundary.md）。

require "etc"
require_relative "runners"

seed = 1
count = 160
runs = 6
loosened = false
shared = false
# 条件をわざとゆるめる書き方
LOOSE = {
  "guard" => -> { define_method(:guards) { |_| } },                            # 待っていない間の書き換えを止めない
  "at_once" => -> { define_method(:at_once?) { |_| true } },                   # どのスレッドも、すぐに待つものとして扱う
  "outside" => -> { define_method(:fresh?) { |*| true } },                     # 外の入れ物を書き換えてよい
  "unlocked" => -> { define_method(:sum) { |n, _| SourceRewrite::ThreadEffects::ADD.any? { |k| n.is_a?(k) } } }, # ロックなしの足し算を許す
  "partial" => -> { define_method(:check_sums) {} },                           # 足し込んでいる途中の値を、本体で読んでよい
  "two_sides" => -> { define_method(:sides) { |_| [] } },                        # 2本以上が積むか取り出してよい
  "look" => -> { define_method(:look) { |_| } },                               # スレッドが動いている間に、Queue の長さなどを見てよい
  "passing" => -> { define_method(:check_passing) {} },                        # 積んだ値を、積んだ後に書き換えてよい
  "owned" => -> { alias_method(:g0, :guarded?); define_method(:guarded?) { |n| n.is_a?(Prism::LocalVariableReadNode) ? @sums.key?(key_of(n)) : g0(n) } }, # 1本だけが書き込む入れ物を、待つ前に見てよい
  "claim" => -> { alias_method(:t0, :shared_text); define_method(:shared_text) { |stop| t0(stop).gsub(/unless o\.nil\? \|\| o\.equal\?\(t\);/, "if false;") } }, # 2本のスレッドが同じ番号を触ってよい
  "alias" => -> { define_method(:shown?) { |_| false } },                      # 入れ物にほかの名前が付いてもよい
  "order" => -> { define_method(:unordered?) { |_| true } },                   # 集めたものの並びを見てよい
  "private" => -> { define_method(:private_variable?) { |_| true } },          # スレッドの外の変数に、いくつものスレッドが書いてよい
  "peek" => -> { define_method(:shows_sum?) { |_| false } }                    # 足し込んでいる途中の値を、main で attr_reader などから読んでよい
}.freeze
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--runs" then runs = Integer(args.shift)
  when "--shared" then shared = true
  when "--loosen"
    loosened = true
    SourceRewrite::ThreadPass.class_exec(&LOOSE.fetch(args.shift))
  else abort "usage: harness/thread_check.rb [--seed N] [--count N] [--runs N] [--shared] [--loosen #{LOOSE.keys.join("|")}]"
  end
end

# すべてのスレッドの行の切れ目で、乱数でほかのスレッドに譲る
JITTER = <<~RUBY
  jitter = Random.new(Integer(ENV.fetch("THREAD_CHECK_SEED")))
  TracePoint.new(:line) do
    case jitter.rand(6)
    when 0, 1 then Thread.pass
    when 2 then sleep(jitter.rand * 0.0006)
    end
  end.enable
RUBY

class ThreadProgram
  HEAD = <<~RUBY
    class Box
      attr_reader :items, :total
      attr_accessor :mark
      def initialize(items)
        @items = items
        @total = 0
        @mark = 1
        @lock = Mutex.new
      end
      def gain(x)
        @lock.synchronize do
          @total += x
        end
      end
      def weigh
        sum = 0
        @items.each do |x|
          sum += x * @mark
        end
        sum
      end
      def push(x)
        @items << x
      end
    end
    def triangle(n)
      acc = []
      n.times do |i|
        acc << i
      end
      acc.sum
    end
    def fetch_at(xs, i)
      raise ArgumentError, "no item" if i >= xs.size
      xs[i]
    end
  RUBY

  # risk は、順によるかもしれない文を選ぶ割合
  def initialize(rng, risk, shared: false)
    @rng = rng
    @shared = shared
    @risk = risk
    @n = 0
  end

  def source
    <<~RUBY
      #{HEAD}
      Thread.report_on_exception = false
      data = [3, 1, 4, 1, 5]
      name = +"abc"
      step = 2
      total = 0
      spare = 0
      log = []
      lock = Mutex.new
      box = Box.new([2, 7, 1])
      other = Box.new([5])
      #{Array.new(1 + @rng.rand(3)) { group }.join("\n")}
      p total, spare, step, data, name, log
      p box.total, box.items, box.mark, other.items, other.mark
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def risky? = @rng.rand < @risk

  def group
    @n += 1
    t = "t#{@n}"
    case @shared ? 11 : @rng.rand(15)
    when 8..10 then queues(t)
    when 11..14 then shared(t)
    when 7 # 足し込んでいる途中の値を読む
      add, read = pick([["lock.synchronize do\ntotal += k\nend", "lock.synchronize { total }"], ["box.gain(k)", "box.total"]])
      early = pick(["p #{read}", "", "", "#{t} << Thread.new do\n#{read}\nend"])
      "#{t} = 3.times.map do |i|\nThread.new(i + 1) do |k|\n3.times do\n#{add}\nend\nk\nend\nend\n#{early}\np #{t}.map(&:value)\np #{read}"
    when 0 then "p Thread.new(#{pick(%w[2 data.size step])}) { |k|\n#{body("k", now: true)}\n}.value"
    when 1 then "#{t} = Thread.new do\n#{body("3", now: true)}\nend\n#{waiting("p #{t}.value")}"
    when 2, 3 then "#{t} = Thread.new(#{pick(%w[4 step])}) do |k|\n#{body("k")}\nend\n#{t}b = Thread.new do\n#{body("2")}\nend\n#{between}\n#{waiting("p #{pick(["#{t}.value, #{t}b.value", "#{t}b.value, #{t}.value"])}")}"
    when 4 then "#{t} = []\n#{2 + @rng.rand(3)}.times do |i|\n#{t} << Thread.new(i) do |k|\n#{body("k")}\nend\nend\n#{between}\n#{waiting("#{t}.each(&:join)")}\n#{waiting("p #{t}.map(&:value)")}"
    when 5 then "#{t} = [1, 2, 3].map do |i|\nThread.new do\n#{body("i")}\nend\nend\n#{between}\n#{waiting("p #{t}.map(&:value)")}"
    else "#{t} = #{2 + @rng.rand(2)}.times.map { |i| Thread.new(i + 1) { |k|\n#{body("k")}\n} }\n#{between}\n#{t}.each do |x|\n#{waiting("p x.value")}\nend"
    end
  end

  # 作る側から使う側へ、間に stages 本のスレッドをはさんで Queue で渡す。順による形も、risk の5倍の割合で混ぜる
  def queues(t)
    odd = @rng.rand < @risk * 5 ? @rng.rand(6) : nil
    n = 2 + @rng.rand(3)
    qs = Array.new(1 + @rng.rand(3)) { |i| "q#{@n}#{i}" }
    out = "out#{@n}"
    item = pick(["i", "i * 3", "[i, name]", "\"s\" + i.to_s", "data.sum + i"])
    push = "#{qs[0]}#{pick([" << (#{item})", ".push(#{item})", ".enq(#{item})"])}"
    push = "own = [i]\n#{qs[0]} << own\nown << 9" if odd == 0
    make = "#{n}.times do |i|\n#{push}\n#{pick(["", "sleep 0.001"])}\nend\n#{qs[0]}.close"
    lines = qs.map { |q| "#{q} = Queue.new" } + ["#{out} = []"]
    threads = []
    threads << "#{t}a = Thread.new do\n#{make}\nend" if (inside = @rng.rand < 0.6 || [0, 3].include?(odd))
    threads << "#{t}o = Thread.new do\n#{qs[0]} << 100\nend" if odd == 1
    qs.each_cons(2).with_index do |(a, b), i|
      threads << "#{t}m#{i} = Thread.new do\nwhile (x = #{a}.pop)\n#{b} << [x, #{i}]\n#{pick(["", "Thread.pass"])}\nend\n#{b}.close\n#{i}\nend"
    end
    last = "while (v = #{qs[-1]}.#{pick(%w[pop shift deq])})\n#{out} << v#{pick(["", ".to_s"])}\nend"
    threads << "#{t}z = Thread.new do\n#{last}\n#{n}\nend" if (taken = @rng.rand < 0.6)
    threads << "#{t}y = Thread.new do\n#{qs[-1]}.pop\nend" if odd == 2
    look = { 3 => "p #{qs[0]}.size", 4 => "p #{out}", 5 => "p #{qs[-1]}.empty?" }[odd]
    names = threads.map { _1[/\A\w+/] }
    [*lines, *threads.shuffle(random: @rng), (make unless inside), look, (last unless taken), *names.shuffle(random: @rng).map { "#{_1}.join" },
     "p #{out}, #{pick(["#{qs[0]}.size", "#{qs[-1]}.closed?", "#{qs[0]}.empty?"])}"].compact.join("\n")
  end

  # いくつものスレッドが書き込む入れ物: 番号ごとの書き込み、同じ Mutex の中の集計・収集、スレッドごとの変数。順による形も、risk の5倍の割合で混ぜる
  def shared(t)
    odd = @rng.rand < @risk * 5 ? @rng.rand(4) : nil
    n = 2 + @rng.rand(3)
    out = "out#{@n}"
    made, line, seen =
      case @rng.rand(4)
      when 0 # 番号ごと
        at = pick([0, 3].include?(odd) ? ["i / 2", "0"] : ["i", "#{n - 1} - i", "i * 1"])
        [pick(["Array.new(#{n}, 0)", "Array.new(#{n})\n#{n}.times { |i| #{out}[i] = i }", "[#{Array.new(n) { @rng.rand(5) }.join(", ")}]"]),
         "#{out}[#{at}] #{pick(["= i * step", "= [i, #{out}[#{at}]]", "+= 2"])}#{"\n#{out}[i] += 1" if odd.nil?}", odd == 1 ? "p #{out}" : nil]
      when 1 # 集計
        ["{ \"a\" => 0, \"b\" => 3 }", odd == 0 ? "#{out}[\"a\"] = #{out}[\"a\"] * 2 + i" : "lock.synchronize { #{out}[#{pick(["\"a\"", "i.odd? ? \"a\" : \"b\"".then { |k| odd == 2 ? "i" : k }])}] += i }", odd == 1 ? "p #{out}" : nil]
      when 2 # 収集
        ["[]", "lock.synchronize { #{out} << #{pick(["i", "i * step", "i % 2"])} }", odd == 1 ? "p #{out}.size" : nil]
      else # スレッドごとの変数
        ["[]", odd ? "spare = spare * 2 + i" : "2.times { i += step }", nil]
      end
    show = made == "[]" && ![0, 3].include?(odd) ? "#{out}.sort, #{out}.size, #{out}.sum" : out
    also = odd == 2 ? "other#{@n} = #{out}\n" : ""
    late = odd == 2 ? "p other#{@n}" : nil
    ["#{out} = #{made}\n#{also}#{t} = #{n}.times.map do |i|\nThread.new do\n#{pick(["", "sleep 0.001", "sleep((#{n} - i) * 0.002)"])}\n#{line}\ni\nend\nend", seen, late,
     pick([nil, "p data.sum"]), "p #{t}.map(&:value)", "p #{show}"].compact.join("\n")
  end

  def waiting(s) = "begin\n#{s}\nrescue ArgumentError, ZeroDivisionError => e\np e.class, e.message\nend"

  # main が、待つ前にすること
  def between
    Array.new(@rng.rand(3)) do
      next pick(["step += 1", "data << 9", "name << \"z\"", "p total", "total += 1", "box.push(8)", "box.mark = 3", "p box.total", "data[0] = 7", "data.sort!", "step = 5 if data.size > 2", "log.clear"]) if risky?

      pick(["spare += 1", "p spare", "p data.sum", "puts name.upcase", "p triangle(3)", "other.push(1)", "p box.weigh", "sleep 0.001", "Thread.pass", "own = []\nown << step\np own", "p data.map { |x| x + 1 }.sort", "other.mark = 4"])
    end.join("\n")
  end

  def body(k, now: false)
    @now = now
    lines = Array.new(1 + @rng.rand(4)) { statement(k) }
    ["r = #{k}", *lines, pick(["r", "[r, #{k}]", "r.to_s + name", "data.size + r", "fetch_at(data, r)", "step", "box.weigh", "{ k: r }", "r / #{pick(%w[2 k 1])}".sub("k", k)])].join("\n")
  end

  def statement(k)
    if risky? || (@now && @rng.rand < 0.4)
      return pick(["total += r", "spare += 1", "log << r", "data << r", "p r", "name << \"y\"", "step = r", "box.push(r)", "box.mark += 1", "old = total\ntotal = old + 1", "data[0] = r", "log.push(r) if r > 1",
                   "lock.synchronize do\nlog << r\nend", "lock.synchronize do\ntotal -= r\nend", "r += lock.synchronize { total }", "print r", "other.push(r)"])
    end

    case @rng.rand(12)
    when 0 then "lock.synchronize do\ntotal += #{pick(["1", "r.abs", "2", "data.size", "r * r"])}\nend"
    when 1 then "box.gain(#{pick(["1", "r * r", "step"])})"
    when 2 then "#{pick(%w[2 3])}.times do |j|\nr += j\n#{pick(["lock.synchronize do\ntotal += 1\nend", "r += step", "box.gain(1)"])}\nend"
    when 3 then "ys = data.map { |x| x + r }\nys << 1\nr += ys.sum"
    when 4 then "r += triangle(#{k})"
    when 5 then "s = +\"\"\ns << name\ns << r.to_s\nr += s.size"
    when 6 then "sleep 0.001"
    when 7 then "r += box.weigh"
    when 8 then "begin\nr += fetch_at(data, r)\nrescue ArgumentError => x\nr = x.message.size\nend"
    when 9 then "raise ArgumentError, \"bad\" if #{k} == #{pick(%w[2 9])}"
    when 10 then "h = Hash.new(0)\ndata.each do |x|\nh[x] += 1\nend\nr += h.size"
    else "mine = Box.new([r, #{k}])\nmine.mark = 2\nr = mine.weigh"
    end
  end
end

read = lambda do |path|
  JSON.generate(SpinelAst.program(File.read(path), path), max_nesting: 0)
rescue SpinelAst::Unsupported
  nil
end
fixed = loosened ? [] : Dir[File.join(ROOT, "tests", "thread_order", "*.rb")].sort
fixed.each do |path|
  json = read[path] or next
  got = run_lean(json, "cruby", timeout: 60)
  abort "thread-check: #{path.delete_prefix("#{ROOT}/")} が最後まで動きました（読めないか、対象外で止まるはず）\n#{got.show}" unless got.exc == "LeanOutOfModel"
end

rng = Random.new(seed)
sources = Array.new(count) { |i| ThreadProgram.new(rng, [0.0, 0.05, 0.2][i % 3], shared: shared).source }
build = File.join(ROOT, "build", "thread_check")
FileUtils.mkdir_p(build)
jitter = File.join(build, "jitter.rb")
File.write(jitter, JITTER)

jitters = lambda do |path, i|
  Array.new(runs) { |k| run_process([CRUBY, "-r", jitter, path], timeout: 60, env: { "THREAD_CHECK_SEED" => (seed * 1000 + i * 100 + k).to_s }) }
end
# got は意味論の結果。対象外で止まったら、そこまでの出力を比べる
differs = ->(got, r) { got.exc == "LeanOutOfModel" ? !r.stdout.start_with?(got.stdout) : r.to_h != got.to_h }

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
        # Thread のほかの理由で読めないなら、作り方の誤り
        next [i, :bad, "読めません: #{e.message}"] unless e.message.include?("Thread")

        next [i, jitters[path, i].map(&:to_h).uniq.size > 1 ? :races : :unread]
      end
      late = SpinelAst.late_read?
      got = run_lean(json, "cruby", timeout: 60)
      seen = jitters[path, i]
      bad = seen.find { differs[got, _1] }
      next [i, :bad, "意味論: #{got.show}\nCRuby: #{bad.show}"] if bad
      # 順によるので読めない `Thread.new` などを、来たら止まるものとして読んだ（docs/decisions/2026-12-28-late-calls.md）
      next [i, seen.map(&:to_h).uniq.size > 1 ? :races : :unread] if late && got.exc == "LeanOutOfModel"

      # Spinel がコンパイルできないプログラムは、CRuby だけで比べる
      first = run_spinel(path, build, timeout: 60)
      compiled = !first.exc.to_s.start_with?("SpinelCompileError")
      bad = compiled && [first, *Array.new(runs - 1) { run_spinel(path, build, timeout: 60) }].find { differs[got, _1] }
      next [i, :bad, "意味論: #{got.show}\nSpinel: #{bad.show}"] if bad

      [i, got.exc == "LeanOutOfModel" ? :cut : :same, nil, compiled]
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
  puts sources[i].delete_prefix(ThreadProgram::HEAD), why
  abort "thread-check: #{i} 本目で違う出力になりました（--seed #{seed}、違うもの #{results.count { _1[1] == :bad }} 本）"
end
n = Hash.new(0).merge(results.map { _1[1] }.tally)
abort "thread-check: 最後まで比べられたものがありません" if n[:same].zero?
abort "thread-check: 読めないプログラムの出力が1度も変わりませんでした（切り替わりを差し込めていません）" if n[:races].zero?
puts "thread-check: ok（#{count} 本を #{runs} 回ずつ。最後まで一致 #{n[:same]} 本、途中で対象外 #{n[:cut]} 本（そこまでは一致）、うち Spinel でも動かした #{results.count { _1[3] }} 本。" \
     "読めないか、Thread のところで止まる #{n[:unread] + n[:races]} 本のうち、回によって出力が変わった #{n[:races]} 本。順による手書きの #{fixed.size} 本は、どれも最後まで動かない）"
