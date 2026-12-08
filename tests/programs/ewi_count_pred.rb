# each_with_index の Enumerator の count・any?・all?・none? は、要素と添字の2つの値を分けてブロックに渡す
# （docs/decisions/2026-12-08-enumerator-two-specs.md）。引数1つのブロックは要素だけを、引数2つのブロックは要素と添字を受ける

# 正の要素の数（ブロックは要素だけを受ける）
def ewi_count_pos(xs)
  xs.each_with_index.count { |x| x > 0 }
end

# 添字と等しい要素の数
def ewi_count_fixed(xs)
  xs.each_with_index.count { |x, i| x == i }
end

# 添字と等しい要素があるか
def ewi_any_fixed(xs)
  xs.each_with_index.any? { |x, i| x == i }
end

# 要素がどれも正か（ブロックは要素だけを受ける）
def ewi_all_pos(xs)
  xs.each_with_index.all? { |x| x > 0 }
end

# 添字と等しい要素がないか
def ewi_none_fixed(xs)
  xs.each_with_index.none? { |x, i| x == i }
end

p ewi_count_pos([3, -1, 4, 0, 5])
p ewi_count_pos([])
p ewi_count_fixed([0, 5, 2, 3, 9])
p ewi_count_fixed([1, 2])
p ewi_any_fixed([4, 1, 7])
p ewi_any_fixed([1, 2, 3])
p ewi_any_fixed([])
p ewi_all_pos([3, 1, 4])
p ewi_all_pos([3, 0, 4])
p ewi_all_pos([])
p ewi_none_fixed([1, 2, 3])
p ewi_none_fixed([5, 1])
