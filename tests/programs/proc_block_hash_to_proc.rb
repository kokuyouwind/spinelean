# Proc の call（と別名）に渡したブロックは使われない。Hash#to_proc は引数1つの lambda で、呼ぶと h[k]
# （docs/decisions/2026-12-14-proc-block-hash-to-proc.md）
f = proc { |v| v + 1 }
l = lambda { |v| v * 3 }
p(f.call(1) { |v| v * 100 })
p(f[2] { |v| v })
p(f.yield(3) { |v| v })
p(f.===(4) { |v| v })
p(l.call(4) { |v| v })
p(proc { |a, b| [a, b] }.call(1) { 0 })
begin
  l.call(1, 2) { |v| v }
rescue ArgumentError => e
  p e.message
end
h = { 1 => 10, 2 => 20, "a" => :x }
hp = h.to_proc
p hp.call(1)
p hp.call(3)
p hp["a"]
p [hp.lambda?, hp.arity]
d = Hash.new(7)
d[1] = 2
dp = d.to_proc
p [dp.call(1), dp.call(5)]
h[3] = 30
p hp.call(3)
begin
  hp.call(1, 2)
rescue ArgumentError => e
  p e.message
end
begin
  hp.call
rescue ArgumentError => e
  p e.message
end
p((f << hp).call(1))
p((hp >> f).call(2))
p((hp >> f).lambda?)
p((f << hp).lambda?)
p hp.curry.call(2)
p hp.to_proc.call(1)
p hp == hp
p hp == h.to_proc
begin
  hp.curry(2)
rescue ArgumentError => e
  p e.message
end
