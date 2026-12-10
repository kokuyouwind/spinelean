# spinel-bug: reports/2026-12-10-hash-slice-cons-stale-values.md
# Hash の each_slice(k) のブロックが、次の区切りの最初のキーになるはずのキー s[0][0] + k に、区切りの最初の組の値を書く。
# Hash の each は組をその都度読むので、既にあるキーへの書き換えは後の区切りに入る。満ちた区切りがまだないキーを足そうとすると、
# Hash が回っている最中なので RuntimeError（can't add a new key into hash during iteration）になる。満ちていない最後の区切りは
# each が終わってから渡るので、そこでは足せる（docs/decisions/2026-12-10-hash-slice-full-add.md）。
# rescue で受けたあとは「動いている each の数」が戻っているので、Hash に新しいキーを足せる。

# キーが 0, 1, …, L - 1 の Hash で、組の数が k で割り切れれば最後の満ちた区切りが L を足そうとして RuntimeError、
# 割り切れなければ最後の区切りが新しいキーを足す
def slice_full_add(h, k)
  r = :done
  begin
    h.each_slice(k) { |s| h[s[0][0] + k] = s[0][1] }
  rescue RuntimeError
    r = :runtime_error
  end
  r
end

h = { 0 => 5, 1 => 7, 2 => 0, 3 => 0, 4 => 0, 5 => 0 }
p slice_full_add(h, 2), h
h[-1] = 1
p h
g = { 0 => 5, 1 => 7, 2 => 9, 3 => 0, 4 => 1, 5 => 2, 6 => 3 }
p slice_full_add(g, 3), g
p slice_full_add({ 0 => 1, 1 => 2 }, 2), slice_full_add({ 0 => 1, 1 => 2 }, 3)
e = { 0 => 4 }
p slice_full_add(e, 1), e
