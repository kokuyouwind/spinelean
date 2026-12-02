# 段階54: String の each_char と Integer の downto の Enumerator を next で回す。
# next の一般の仕様と、each_char・downto の Enumerator がその前提を満たすことから、どんな文字列・範囲でも
# 文字の数・和になることを証明する（lean/SpinelSem/Specs/EnumPrimNext.lean）
def char_count(s)
  e = s.each_char
  n = 0
  loop do
    e.next
    n += 1
  end
  n
end

def down_sum(hi, lo)
  e = hi.downto(lo)
  t = 0
  loop do
    t += e.next
  end
  t
end

p char_count("hello")
p char_count("")
p down_sum(5, 1)
p down_sum(2, 4)
p down_sum(3, -3)
