# String でない値の凍結と写し（docs/decisions/2027-01-01-string-sharing.md）
pr = proc { |x| x + 1 }
cp = pr.dup
pr.freeze
p pr.frozen?, cp.frozen?, cp.equal?(pr), cp.call(1)
m = Mutex.new
p m.frozen?
m.freeze
p m.frozen?, m.synchronize { 3 } rescue p $!.class

s = "ab".freeze
t = s
begin
  t << "c"
rescue => e
  p e.class, e.message
end
h = { s => 1 }
begin
  s[0] = "x"
rescue => e
  p e.message
end
p t.equal?(s), h
