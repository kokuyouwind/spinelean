# 段階58: 組み込みの Array・Range・Hash の all?・none?・find_index（ブロックつき）。
# 一般の仕様（lean/SpinelSem/PredIndexLemmas.lean）から、どんな Integer の配列・範囲・Hash でも
# 「全部 t より大きいか」「t より大きいものがないか」「t より大きい最初の要素の添字（なければ nil）」になることを証明する
# （lean/SpinelSem/Specs/AllNoneIndex.lean）
def all_over(xs, t)
  xs.all? { |x| x > t }
end

def none_over(xs, t)
  xs.none? { |x| x > t }
end

def index_over(xs, t)
  xs.find_index { |x| x > t }
end

def all_over_r(lo, hi, t)
  (lo..hi).all? { |x| x > t }
end

def index_over_r(lo, hi, t)
  (lo..hi).find_index { |x| x > t }
end

def all_val_over(h, t)
  h.all? { |k, v| v > t }
end

def none_val_over(h, t)
  h.none? { |k, v| v > t }
end

def index_val_over(h, t)
  h.find_index { |k, v| v > t }
end

p all_over([3, 8, 6], 2)
p all_over([3, 1, 6], 2)
p all_over([], 2)
p none_over([1, 2], 5)
p none_over([1, 7], 5)
p index_over([3, 8, 1, 9], 5)
p index_over([1, 2], 5)
p all_over_r(3, 10, 2)
p all_over_r(1, 10, 2)
p all_over_r(5, 1, 9)
p index_over_r(1, 10, 7)
p index_over_r(1, 5, 7)
h = { 1 => 10, 2 => 30, 3 => 20 }
p all_val_over(h, 5)
p all_val_over(h, 15)
p none_val_over(h, 40)
p none_val_over(h, 25)
p index_val_over(h, 15)
p index_val_over(h, 40)
