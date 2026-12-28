# `def each(&k)` を持つクラスのあるファイルの for（docs/decisions/2026-12-28-core-reopen-rest.md）
class Box
  def each(&k)
    return 9 if k.nil?
    k.call(1)
    k.call(2, 3)
    k.call([4, 5])
    :done
  end
end
r = for b in Box.new do p b end
p r, b
for a, c in Box.new
  z = [a, c]
  next if a == 1
  p z
end
p a, c, z
p(for q in Box.new do break q * 7 if q == 2 end)
p q
xs = [7, 8]
for x in xs do w = x end
p x, w
for e in [] do u = 1 end
p e, u
for i in (1..2) do p i end
