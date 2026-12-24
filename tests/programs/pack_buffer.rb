# pack の buffer:（docs/decisions/2026-12-24-keyword-box.md）
buffer = +"ab"
r = [65, 66].pack("CC", buffer: buffer)
p buffer, r.equal?(buffer)
p [67].pack("x2C", buffer: buffer).bytes
p [1, 2].pack("n*", buffer: nil).bytes
begin
  [1].pack("C", buffer: 5)
rescue TypeError => e
  puts e.message
end
