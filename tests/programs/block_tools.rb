# 段階35 の目標プログラム: ブロックつきの upto・downto・each_char・each_slice。
# docs/decisions/2026-12-02-block-builtins.md。仕様は lean/SpinelSem/Specs/BlockTools.lean
def sum_upto(a, b)
  s = 0
  a.upto(b) { |i| s += i }
  s
end

def sum_downto(a, b)
  s = 0
  a.downto(b) { |i| s += i }
  s
end

def count_char(str, ch)
  n = 0
  str.each_char do |c|
    n += 1 if c == ch
  end
  n
end

def count_slices(xs, k)
  n = 0
  xs.each_slice(k) { |sl| n += 1 }
  n
end

def chunk_sums(xs, k)
  out = []
  xs.each_slice(k) { |sl| out << sl.sum }
  out
end

puts sum_upto(1, 100)
puts sum_upto(5, 4)
puts sum_downto(10, 1)
puts count_char("hello world", "o")
puts count_slices([1, 2, 3, 4, 5], 2)
p chunk_sums([1, 2, 3, 4, 5, 6, 7], 3)
3.downto(1) { |i| puts "#{i}..." }
"abc".each_char { |c| print_me = c.upcase; puts print_me }
