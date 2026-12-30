# y << v の値が本体の値の配列に入る Enumerator と、メッセージを読む rescue（docs/decisions/2026-12-30-block-and-file-stops.md）

def make(f) = f ? Enumerator.new { |y| [y.yield(1, 2), y << 3] } : 5
r = make(true).each { |a, b| [a, b] }
p r.size, r[0], r[1].nil?

log = []
e = Enumerator.new do |y|
  log << :a
  y << 1
  log << :b
  y << 2
end
back = e.each_slice(1) { |g| log << g }
p log, back.equal?(e)
begin
  e.each_slice(1) { raise "boom" }
rescue => err
  p err.message
end
