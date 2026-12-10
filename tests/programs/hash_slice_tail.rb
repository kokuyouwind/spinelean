# spinel-bug: reports/2026-12-10-hash-slice-cons-stale-values.md
# Hash の each_slice(k) のブロックが受け手の Hash を書き換える。each_slice は Enumerable のもので、区切りを組み立てるブロックを
# Hash の each に渡す。each は組をその都度読むので、まだ読んでいない組の書き換えは後の区切りに入る。満ちていない最後の区切りは
# each が終わってから渡るので、そのブロックは新しいキーを足してよい（docs/decisions/2026-12-10-hash-slice-mut.md）。
# Spinel は回す前の値のまま区切りを作り、回している最中に新しいキーを足しても RuntimeError にしない。

# キーが 0, 1, …, L - 1 の Hash で、満ちた区切りは次の区切りの最初の組の値を、区切りの最初の組の値に書き換える
# （次の区切りはその後に読むので、k の倍数のキーの値はみな最初の値になる）。満ちていない最後の区切りは、次の区切りの
# 最初のキーになるはずのキーに、区切りの大きさを足す
def slice_tail(h, k)
  h.each_slice(k) do |s|
    x = s[0][0] + k
    if s.length < k
      h[x] = s.length
    elsif h.key?(x)
      h[x] = s[0][1]
    end
  end
  h
end

p slice_tail({ 0 => 5, 1 => 7, 2 => 0, 3 => 0, 4 => 0 }, 2)
p slice_tail({ 0 => 5, 1 => 7, 2 => 9, 3 => 0, 4 => 1, 5 => 2, 6 => 3 }, 3)
p slice_tail({ 0 => 1, 1 => 2, 2 => 3, 3 => 4 }, 2), slice_tail({ 0 => 1 }, 1)

# 組の数が k より少ないと、区切りの大きさは組の数に抑えられ、ただ1つの区切りは満ちていて each の中で渡る。
# なので新しいキーを足すと RuntimeError になる
begin
  slice_tail({ 0 => 1 }, 2)
  p :added
rescue RuntimeError
  p :runtime_error
end
