# ブロックつきの Hash#delete（docs/decisions/2026-12-24-eval-small-fixes.md）
h = { 1 => nil, 2 => 5, 3 => 6 }
p h.delete(1) { |k| k + 1 }
p h.delete(9) { |k| k + 1 }
p h.delete(2) { 7 }
p h.delete(2) { |k| "no #{k}" }
p h, h.size

def take(h, k)
  h.delete(k) { return :none }
  :taken
end
p take(h, 5), take(h, 3), h

names = { "a" => 1 }
p names.delete("b") { |k| k + "!" }, names.delete("a") { |k| k + "!" }, names

d = Hash.new(7)
d[1] = 2
p d.delete(4) { |k| k * 2 }, d.delete(4), d

begin
  { 1 => 2 }.freeze.delete(8) { puts "not called" }
rescue => e
  p e.class
end

begin
  p((...2.5).minmax)
rescue => e
  p e.class, e.message
end
begin
  p((1..).minmax)
rescue => e
  p e.class, e.message
end
p (1...4).minmax, (1.5..3).minmax
