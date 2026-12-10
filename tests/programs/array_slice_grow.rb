# spinel-bug: reports/2026-12-10-array-slice-grow.md
# 配列の each_slice(k) のブロックが受け手の配列を伸ばす。CRuby の each_slice は Enumerable のもので、区切りの大きさを
# 呼んだ時点の size で抑え（limit_by_enum_size）、each で要素を集めて k 個たまるたびにブロックを呼び、each が終わってから
# 満ちていない最後の区切りを渡す。なので、要素が k 個より少ない配列では唯一の区切りが each の途中で渡り、ブロックが足した
# 要素も続けて回る。満ちていない最後の区切りのブロックが足した要素はもう回らない
# （docs/decisions/2026-12-10-array-slice-grow.md）。Spinel はどちらも区切りの大きさを抑えずに回す。

# 区切りごとに区切りの長さを記録し、配列が m 個より短ければ 0 を足す
def slice_grow(xs, k, m)
  lens = []
  xs.each_slice(k) { |s| lens << s.length; xs << 0 if xs.length < m }
  lens
end

# 要素が k 個より少ない: 区切りの大きさは呼んだ時点の長さ
a = [1, 2]
p slice_grow(a, 5, 4), a
p slice_grow([7], 3, 3)
# 満ちていない最後の区切りで足した要素はもう回らない
b = [1, 2, 3]
p slice_grow(b, 2, 5), b
# 満ちた区切りで足した要素は回る
c = [1, 2, 3, 4]
p slice_grow(c, 2, 6), c
p slice_grow([], 3, 2)

# 要素が1つの配列は区切りの大きさが 1 になるので、区切りの最初の要素を足し続けると m 個まで伸びる
def repeat_first(xs, k, m)
  xs.each_slice(k) { |s| xs << s[0] if xs.size < m }
  xs
end

p repeat_first([5], 3, 4), repeat_first([:a], 1, 3), repeat_first([7], 2, 1)
p repeat_first([1, 2, 3], 2, 5)

# 満ちていない最後の区切りで2つ足しても、続きは回らない
d = [1, 2, 3]
r = []
d.each_slice(2) { |s| r << s; (d << 8; d << 9) if s.length == 1 && d.size < 5 }
p r, d
