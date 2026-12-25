# 閉じて空になった Queue の pop。`non_block` は、閉じているかより先に見る（docs/decisions/2026-12-24-rational-operands.md）
q = Queue.new
q << 1
q.close
p q.pop(true)
p q.pop
begin
  q.pop(true)
rescue ThreadError => e
  puts e.message
end
