# Thread（docs/decisions/2026-12-24-thread.md）。どの順に切り替わっても結果が同じだと文面から言える形
Thread.report_on_exception = false

class Counter
  attr_reader :count

  def initialize
    @count = 0
    @lock = Thread::Mutex.new
  end

  def hit(n)
    @lock.synchronize { @count += n }
  end
end

# 作ってすぐに待つスレッドは、出力も外の書き換えもできる
log = []
Thread.new { log << 1; puts "in" }.join
t = Thread.new(3, 4) { |n, m| log << n; n * m }
p t.value, t.alive?, t.status, log

# 独立なスレッド
data = [5, 3, 8]
workers = 4.times.map { |i| Thread.new(i) { |k| data.map { |x| x * k }.sum } }
p workers.map(&:value)
sorted = Thread.new { sleep 0.001; data.sort }
count = Thread.new { data.size }
p count.value, sorted.value, sorted.value

# 同じ Mutex の中の足し算
total = 0
lock = Mutex.new
ts = []
3.times do |k|
  ts << Thread.new do
    5.times { lock.synchronize { total += k + 1 } }
  end
end
ts.each(&:join)
p total, lock.locked?

c = Counter.new
[1, 2, 3].map { |n| Thread.new { 4.times { c.hit(n) } } }.each(&:join)
p c.count

# 例外は join・value で届き、待つたびに同じものになる
bad = Thread.new { raise KeyError, "gone" }
2.times do
  begin
    bad.join
  rescue KeyError => e
    p e.class, e.message
  end
end
p bad.status

# スレッドごとの変数
Thread.current[:who] = "main"
names = %w[a b].map { |s| Thread.new { Thread.current[:who] = s; Thread.current[:who] + "!" } }
p names.map(&:value), Thread.current[:who], names[0][:who], Thread.current.key?(:none)

# 値を待ってから書き換える
data << 1 if workers.none?(&:alive?)
p data
begin
  Thread.new { Integer("x") }.value
rescue ArgumentError => e
  puts e.message
end
