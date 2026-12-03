# spinel-bug: reports/2026-12-03-chunk-special-keys.md
# 段階72: キーが Symbol・nil の chunk の Enumerator の partition・take_while・drop_while
# 0 を捨て（キーが nil）、符号を Symbol のキーにした区切りのうち、先頭から続く正の数の区切り
def head_pos_runs(xs)
  xs.chunk { |x| x == 0 ? nil : (x > 0 ? :pos : :neg) }.take_while { |k, _v| k == :pos }
end

# 同じ区切りのうち、先頭から続く正の数の区切りを捨てた残り
def after_pos_runs(xs)
  xs.chunk { |x| x == 0 ? nil : (x > 0 ? :pos : :neg) }.drop_while { |k, _v| k == :pos }
end

# 偶奇を Symbol のキーにした区切りを、長さ2以上とそれ以外に分ける
def split_runs(xs)
  xs.chunk { |x| x.even? ? :even : :odd }.partition { |_k, v| v.size >= 2 }
end

p head_pos_runs([1, 2, 0, 3, -1, 4, 0, -2])
p head_pos_runs([-1, 2])
p head_pos_runs([0, 0])
p after_pos_runs([1, 2, 0, 3, -1, 4, 0, -2])
p after_pos_runs([1, 2])
p split_runs([1, 3, 2, 5, 7, 9, 4])
p split_runs([])
p [1, 0, 2, 3].chunk { |x| x == 0 ? :_alone : :n }.take_while { |k, _v| k != :_alone }
p [1, -1, 2, 3].chunk { |x| x < 0 ? :_separator : x.odd? }.drop_while { |k, _v| k }
