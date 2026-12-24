# スレッドの値を集める。失敗は、作ったところではなく value で届く（docs/decisions/2026-12-24-thread.md）
# 仕様の証明: lean/SpinelSem/Specs/ThreadGather.lean
def gather(a, b)
  log = []
  t = Thread.new(a) { |x| [x, :first] }
  u = Thread.new { raise ArgumentError, "late" }
  v = Thread.new(b) { |y| y }
  log << :started
  begin
    u.value
  rescue ArgumentError => e
    log << e.message
  end
  log << v.value
  log << t.value[0]
  log
end

Thread.report_on_exception = false
p gather(1, 2)
p gather("a", nil)
