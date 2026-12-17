# Mutex・Queue（スレッドは1本だけ。docs/decisions/2026-12-17-mutex-queue.md）
m = Mutex.new
p(m.locked?)
p(m.try_lock)
p(m.try_lock)
p(m.owned?)
m.unlock
p(m.locked?)
p(m.synchronize { 1 + 2 })
p(m.locked?)
begin
  m.unlock
rescue ThreadError => e
  p(e.message)
end
m.lock
begin
  m.lock
rescue ThreadError => e
  p(e.message)
end
m.unlock
r = m.synchronize do
  begin
    m.synchronize { 0 }
  rescue ThreadError => e
    e.message
  end
end
p(r)
p(m.locked?)
q = Queue.new
q.push(1)
q << 2
q.enq(3)
p(q.size)
p(q.pop)
p(q.shift)
p(q.length)
p(q.deq)
p(q.empty?)
p(q.num_waiting)
begin
  q.pop(true)
rescue ThreadError => e
  p(e.message)
end
q.push(4)
q.clear
p(q.empty?)
q.push(5)
q.close
p(q.closed?)
p(q.pop)
p(q.pop)
begin
  q.push(6)
rescue ClosedQueueError => e
  p(e.message)
  p(e.is_a?(StopIteration))
end
