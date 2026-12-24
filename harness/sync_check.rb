# frozen_string_literal: true

# SizedQueue・ConditionVariable・Monitor と、Queue・Mutex の代わりのクラス（harness/library_sources/sync.rb）のランダムな差分テスト
# （docs/decisions/2026-12-25-sync-classes.md）。
#
# それぞれの値を作り、メソッドをランダムな順と引数で呼ぶ。呼び出しはときどき、作ってすぐ待つスレッドの中に置く。呼び出しの値・例外の
# クラスとメッセージを、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）で比べる。ほかのスレッドを待ち続ける呼び出し
# （空の Queue の pop、いっぱいの SizedQueue の push など）は、数を数えて作らないようにする。
#
#   harness/sync_check.rb [--seed N] [--count N] [--cruby-only]

require "etc"
require_relative "runners"

seed = 1
count = 60
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/sync_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

class SyncProgram
  HEAD = <<~RUBY
    require "monitor"
    class Bag
      include MonitorMixin
      def initialize
        super()
        @xs = []
        @c = new_cond
      end
      def add(x)
        synchronize do
          @xs << x
          @c.signal
          @xs.size
        end
      end
      def wait_some(t) = synchronize { @c.wait(t) }
      def poke = @c.broadcast.class
    end
    def try
      yield
    rescue ThreadError, ArgumentError, TypeError, RangeError, ClosedQueueError => e
      [e.class, e.message]
    end
  RUBY
  # 待つ長さ。0 でない長さで待つと遅いので、短いものだけ
  WAITS = %w[0 0.001 nil 1r -1 -0.5 "a" :a true [1]].freeze
  SIZES = %w[1 2 3 0 -1 2.9 nil "3" :a true 5r [1] 9223372036854775808].freeze

  # all は、Spinel にない Monitor のメソッド（mon_synchronize・mon_check_owner）と、
  # 例外のメッセージが違う形（new_cond の wait("a")）も使う印
  def initialize(rng, all)
    @rng = rng
    @all = all
  end

  def source = HEAD + Array.new(4) { |i| "def case#{i}\n#{one.join("\n").gsub(/^(?=.)/, "  ")}\nend\ncase#{i}" }.join("\n") + "\n"

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def one = send(pick(%i[queue sized mutex monitor bag]))

  # Bignum のリテラルと ensure が一緒にあるファイルは、Spinel モードの意味論の対象外
  def size = pick(@all ? SIZES : SIZES - %w[9223372036854775808])

  # 値か例外を出す文。スレッドの中で呼ぶこともある
  def show(call, thread: true) = thread && @rng.rand(5).zero? ? "p Thread.new { try { #{call} } }.value" : "p(try { #{call} })"

  # self を返すメソッドは、同じ値かどうかを出す
  def same(name, call) = show("(v = #{call}).equal?(#{name}) ? :self : v")

  def queue
    n = @rng.rand(3)
    closed = false
    out = [pick(["q = Queue.new", "q = Thread::Queue.new([])"])]
    out = ["q = Queue.new(#{pick(["#{Array.new(n) { 7 }}", "Array.new(#{n}, 7)", "(1..#{n})"])})"] if n.positive?
    6.times do
      out << case @rng.rand(8)
             when 0, 1
               n += 1 unless closed
               same("q", "q#{pick([" << 4", ".push(4)", ".enq(nil)"])}")
             when 2
               n = [n - 1, 0].max
               "p(try { q.#{pick(%w[pop shift deq])}(true) })"
             when 3
               w = pick(WAITS)
               next_n = [n - 1, 0].max
               next if n.zero? && !closed && w == "nil"
               n = next_n if %w[0 0.001 nil 1r -1 -0.5].include?(w)
               w = "0" if w == "1r" && n.zero?
               "p(try { q.pop(timeout: #{w}) })"
             when 4 then show("[q.size, q.length, q.empty?, q.closed?, q.num_waiting]")
             when 5
               n = 0
               same("q", "q.clear")
             when 6
               closed = true
               same("q", "q.close")
             else show("[q.is_a?(Queue), q.class, Queue === q, q.is_a?(SizedQueue)]")
             end
    end
    out.compact
  end

  def sized
    made = size
    return [show("SizedQueue.new(#{made}).max")] unless %w[1 2 3 2.9 5r].include?(made)

    max = eval(made).to_i
    n = 0
    closed = false
    out = ["q = #{pick(%w[SizedQueue Thread::SizedQueue])}.new(#{made})"]
    7.times do
      out << case @rng.rand(9)
             when 0..2
               full = n >= max
               kind = pick(full && !closed ? %i[non_block timeout] : %i[plain non_block timeout])
               w = pick(WAITS - %w[1r])
               next if full && !closed && kind == :timeout && w == "nil"
               n += 1 if !full && !closed && !(kind == :timeout && %w["a" :a true [1]].include?(w))
               same("q", { plain: "q#{pick([" << 4", ".push(4)", ".enq(:b)"])}", non_block: "q.push(5, true)", timeout: "q.push(6, timeout: #{w})" }[kind])
             when 3
               n = [n - 1, 0].max
               "p(try { q.pop(true) })"
             when 4
               next if n.zero?
               n -= 1
               "p(try { q.pop(timeout: 0) })"
             when 5
               n0 = size
               max = eval(n0).to_i if %w[1 2 3 2.9 5r].include?(n0)
               show("q.max = #{n0}")
             when 6 then show("[q.size, q.max, q.empty?, q.closed?, q.class, q.is_a?(Queue)]")
             when 7
               n = 0
               same("q", "q.clear")
             else
               closed = true
               same("q", "q.close")
             end
    end
    out.compact
  end

  def mutex
    held = false
    out = ["m = Mutex.new", "c = ConditionVariable.new"]
    7.times do
      out << case @rng.rand(8)
             when 0 then held ? show("m.lock", thread: false) : (held = true) && same("m", "m.lock").sub("Thread.new { try", "[1].each { try").then { |s| s.include?("each") ? "p(try { m.lock.equal?(m) })" : s }
             when 1
               held = false
               "p(try { m.unlock.equal?(m) })"
             when 2
               held = true
               "p m.try_lock"
             when 3 then held ? "p(try { m.synchronize { 1 } })" : show("m.synchronize { [m.locked?, m.owned?] }")
             when 4 then show("[m.locked?, m.owned?]")
             when 5
               w = pick(WAITS - %w[1r nil])
               "p(try { m.sleep(#{w}).class })"
             when 6
               w = pick(%w[0 0.001 -1])
               "p(try { c.wait(m, #{w}).class })"
             else show("[c.#{pick(%w[signal broadcast])}.equal?(c), c.class, m.class, m.is_a?(Mutex)]")
             end
    end
    out << "m.unlock if m.owned?"
  end

  def monitor
    n = 0
    out = ["m = Monitor.new", "c = m.new_cond"]
    8.times do
      out << case @rng.rand(8)
             when 0
               n += 1
               "p(try { m.#{pick(%w[enter mon_enter try_enter mon_try_enter try_mon_enter])} })"
             when 1, 2
               n = [n - 1, 0].max
               "p(try { m.#{pick(%w[exit mon_exit])} })"
             when 3 then show("m.#{pick(@all ? %w[synchronize mon_synchronize] : %w[synchronize])} { m.synchronize { [m.mon_locked?, m.mon_owned?] } }", thread: n.zero?)
             when 4 then show("[m.mon_locked?, m.mon_owned?, m.class, m.is_a?(Monitor)]")
             when 5 then @all ? show("m.mon_check_owner") : next
             when 6 then "p(try { c.wait(#{pick(@all ? %w[0 0.001 -1 "a"] : %w[0 0.001 -1])}).class })"
             else show("c.#{pick(%w[signal broadcast])}.class")
             end
    end
    out.compact << "m.exit while m.mon_owned?"
  end

  def bag
    out = ["b = Bag.new"]
    5.times do
      out << case @rng.rand(5)
             when 0 then show("b.add(3)")
             when 1 then show("b.wait_some(#{pick(%w[0 0.001])}).class")
             when 2 then show("b.poke")
             when 3 then show("b.synchronize { b.mon_synchronize { [b.mon_locked?, b.mon_owned?] } }")
             else show("[b.mon_locked?, b.mon_try_enter, b.mon_exit, b.class]")
             end
    end
    out
  end
end

rng = Random.new(seed)
sources = Array.new(count) { SyncProgram.new(rng, cruby_only).source }
build = File.join(ROOT, "build", "sync_check")
FileUtils.mkdir_p(build)

jobs = [Etc.nprocessors, 4].min
pipes = Array.new(jobs) do |j|
  r, w = IO.pipe
  pid = fork do
    r.close
    out = sources.each_with_index.filter_map do |s, i|
      next unless i % jobs == j

      path = File.join(build, "#{seed}_#{i}#{"_cruby_only" if cruby_only}.rb")
      File.write(path, s)
      begin
        json = JSON.generate(SpinelAst.program(s, path), max_nesting: 0)
      rescue SpinelAst::Unsupported => e
        next [i, "読めません: #{e.message}"]
      end
      real = run_cruby(path, timeout: 60)
      got = run_lean(json, "cruby", timeout: 60)
      next [i, "CRuby: #{real.show}\n意味論: #{got.show}"] if real.to_h != got.to_h
      next [i, nil] if cruby_only

      real = run_spinel(path, build, timeout: 60)
      got = run_lean(json, "spinel", timeout: 60)
      [i, real.to_h == got.to_h ? nil : "Spinel: #{real.show}\n意味論: #{got.show}"]
    end
    w.write(Marshal.dump(out))
    w.close
    exit!(0)
  end
  w.close
  [pid, r]
end
bad = pipes.flat_map { |pid, r| Marshal.load(r.read).tap { Process.wait(pid) } }.select { _1[1] }.sort_by(&:first)
unless bad.empty?
  puts sources[bad[0][0]].delete_prefix(SyncProgram::HEAD), bad[0][1]
  abort "sync-check: #{bad.map(&:first).first(10).join("・")} 本目で違います（--seed #{seed}、違うもの #{bad.size} 本）"
end
puts "sync-check: ok（#{count} 本で、CRuby と意味論(cruby)#{"、Spinel と意味論(spinel)" unless cruby_only} が一致）"
