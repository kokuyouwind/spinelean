# 段階71: 組み込みの Range・Hash の take_while・drop_while と、Range の find_index(obj)。
# 一般の仕様（lean/SpinelSem/RangeHashWhileLemmas.lean）から、どんな Integer の範囲・Hash でも
# 「先頭から続く t より小さい数」「それを捨てた残り」「値が t より大きい組が続くあいだの組」「n の添字」に
# なることを証明する（lean/SpinelSem/Specs/RangeHashWhile.lean）

# lo..hi の先頭から続く t より小さい数
def below_prefix_r(lo, hi, t)
  (lo..hi).take_while { |x| x < t }
end

# lo..hi の先頭から続く t より小さい数を捨てた残り
def from_r(lo, hi, t)
  (lo..hi).drop_while { |x| x < t }
end

# 先頭から続く、値が t より大きい組
def val_over_prefix(h, t)
  h.take_while { |k, v| v > t }
end

# 先頭から続く、値が t より大きい組を捨てた残り
def after_val_over(h, t)
  h.drop_while { |k, v| v > t }
end

# lo..hi の中で n の添字
def index_of_r(lo, hi, n)
  (lo..hi).find_index(n)
end

p below_prefix_r(1, 10, 4)
p below_prefix_r(1, 3, 9)
p below_prefix_r(5, 9, 2)
p below_prefix_r(5, 1, 9)
p from_r(1, 10, 7)
p from_r(1, 3, 9)
p from_r(5, 9, 2)
h = { 1 => 10, 2 => 30, 3 => 2, 4 => 40 }
p val_over_prefix(h, 5)
p val_over_prefix(h, 50)
p val_over_prefix({}, 0)
p after_val_over(h, 5)
p after_val_over(h, 1)
p after_val_over(h, 50)
p index_of_r(3, 9, 5)
p index_of_r(3, 9, 10)
p index_of_r(3, 9, 3)
p (1...6).take_while { |x| x.odd? }
p (1...6).drop_while { |x| x.odd? }
p (1..4).find_index(2.0)
p (1..4).find_index(nil)
