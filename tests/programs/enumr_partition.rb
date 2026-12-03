# 段階66: Enumerator の partition・take_while
# 増えていく区切りを、2つ以上続くものとそうでないものに分ける
def split_ascents(xs)
  xs.slice_when { |a, b| b <= a }.partition { |r| r.size >= 2 }
end

# 先頭から続く正の数
def positive_prefix(xs)
  xs.each.take_while { |x| x > 0 }
end

# lo から数えて、3 の倍数の手前まで
def before_multiple_of_3(lo, hi)
  (lo..hi).each.take_while { |x| x % 3 != 0 }
end

p split_ascents([3, 1, 2, 5, 4, 6, 0])
p split_ascents([])
p positive_prefix([3, 1, 0, 5])
p positive_prefix([4, 2])
p positive_prefix([])
p before_multiple_of_3(4, 20)
p before_multiple_of_3(1, 2)
p [1, 1, 2, 3, 3].chunk_while { |a, b| a == b }.partition { |r| r.size == 1 }
p [1, 2, 3, 4].each.partition { |x| x.even? }
p [5, 6, 7].each_slice(2).take_while { |s| s.size == 2 }
