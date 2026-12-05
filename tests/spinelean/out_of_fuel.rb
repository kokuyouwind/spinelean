# bin/spinelean check の確認用（make check の spinelean-smoke）。
# 終わるが、意味論の fuel（既定で 1000000）では足りない
def count_up(n)
  i = 0
  while i < n
    i = i + 1
  end
  i
end

puts count_up(3)
puts count_up(100000000)
