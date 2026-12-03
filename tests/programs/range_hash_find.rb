# 段階57: 組み込みの Range と Hash の find と any?（ブロックつき）。
# Range・Hash の find・any? の一般の仕様（lean/SpinelSem/RangeHashFindLemmas.lean）から、どんな Integer の範囲・Hash でも
# 「t より大きい最初の要素（組）（なければ nil）」「t より大きい要素（値）があるか」になることを証明する（lean/SpinelSem/Specs/RangeHashFind.lean）
def first_over_r(lo, hi, t)
  (lo..hi).find { |x| x > t }
end

def any_over_r(lo, hi, t)
  (lo..hi).any? { |x| x > t }
end

def first_val_over(h, t)
  h.find { |k, v| v > t }
end

def any_val_over(h, t)
  h.any? { |k, v| v > t }
end

p first_over_r(1, 10, 7)
p first_over_r(1, 5, 7)
p any_over_r(1, 10, 7)
p any_over_r(1, 5, 7)
h = { 1 => 10, 2 => 30, 3 => 20 }
p first_val_over(h, 15)
p first_val_over(h, 40)
p any_val_over(h, 25)
p any_val_over(h, 40)
