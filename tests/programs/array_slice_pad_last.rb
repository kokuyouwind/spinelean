# spinel-bug: reports/2026-12-10-array-slice-grow.md
# 配列の each_slice(k) で、満ちていない最後の区切りのブロックが受け手の配列に 0 を足す。最後の区切りは each が終わってから
# 渡るので、足した要素はもう回らない。区切りが満ちていたかは、渡った区切りの長さと呼んだ時点の大きさ k で見る
# （docs/decisions/2026-12-10-array-slice-pad-last.md）。

# 満ちていない区切りが来たら 0 を1つ足し、渡った区切りの数を返す
def pad_last(xs, k)
  c = 0
  xs.each_slice(k) { |s| c += 1; xs << 0 if s.length < k }
  c
end

a = [1, 2, 3, 4, 5]
p pad_last(a, 2), a
b = [1, 2, 3, 4]
p pad_last(b, 2), b
# 要素が k 個より少ない: 区切りの大きさは呼んだ時点の長さ 2 に抑えられ、唯一の区切りは each の途中で渡る。その長さは k より
# 短いので 0 を足し、足した 0 が満ちていない最後の区切りとしてもう一度渡って、また 0 を足す（Spinel は大きさを抑えない）
e = [7, 8]
p pad_last(e, 3), e
d = [1, 2, 3]
p pad_last(d, 5), d
# 要素が1つだけだと区切りの大きさは 1 で、どの区切りも満ちたまま 0 を足し続けるので終わらない（ここでは呼ばない）
f = []
p pad_last(f, 2), f
g = [1, 2, 3, 4, 5, 6, 7]
p pad_last(g, 3), g
