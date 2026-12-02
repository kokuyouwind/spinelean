# 段階54: 組み込みの Array の find と any?（ブロックつき）。
# Array の find・any? の一般の仕様（lean/SpinelSem/ArrFindLemmas.lean）から、どんな Integer の配列でも
# 「t より大きい最初の要素（なければ nil）」「t より大きい要素があるか」になることを証明する（lean/SpinelSem/Specs/ArrFindAny.lean）
def first_over(xs, t)
  xs.find { |x| x > t }
end

def any_over(xs, t)
  xs.any? { |x| x > t }
end

p first_over([3, 8, 1, 9], 5)
p first_over([1, 2], 5)
p any_over([1, 7], 5)
p any_over([], 5)
