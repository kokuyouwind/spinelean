# Queue.new(配列) の要素を最初の中身にする形（Spinel は空のまま。docs/decisions/2026-12-17-mutex-queue.md）
# spinel-bug: reports/2026-12-17-queue-new-initial-items.md
q = Queue.new([1, 2])
p(q.size)
p(q.empty?)
q.close
p(q.pop)
p(q.pop)
p(q.pop)
