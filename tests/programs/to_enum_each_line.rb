# `to_enum(:each_line)` は、ブロックなしの each_line と同じに、1行ずつ渡す（docs/decisions/2026-12-29-blockless-enumerable.md）
s = "a\nb\n\nc"
p s.to_enum(:each_line).to_a
p s.to_enum(:each_line).with_index(1).to_a
p s.to_enum(:each_line).size
e = s.to_enum(:each_line)
p e.next, e.next, e.peek
