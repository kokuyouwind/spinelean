# 配列の each_slice の区切りで、内の each が値つきの break で抜ける形（要素は組でない）（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-cons-break-val.md で、Hash の `each_cons` の窓を `w.each { |kv| break v if cond; t += ge }` で回す形を
一般の補題 `pairs_each_add_untilG` で示した。次の候補として、同じ補題を組でない要素の配列（配列や Range の `each_slice`）に
当てはめることを挙げていた。

## 決めたこと

意味論は変えず、補題を一般にして、配列の `each_slice` に直接ブロックをつけて呼ぶ形に当てはめた。

### 一般の補題

- `elems_each_add_untilN`（`lean/SpinelSem/HashSliceConsDirectLemmas.lean`）: `ps.each { |y| break w if cond; t += ge }` の形。
  `pairs_each_add_untilG` の内のブロックの引数の名前 `kv` を、`t` でない一般の名前 `y` にした。`pairs_each_add_untilG` は主張を
  変えずに `y := "kv"` の系として証明し直した。補題の前提はもともと要素が組であることを求めていない
- `untilStN`: `untilSt` の引数の名前を一般にしたもの（`untilSt` はそのまま残した。既存の仕様が `simp only [untilSt]` で開くため）
- `restore_name_set`（`lean/SpinelSem/HashSliceConsEachLemmas.lean`）: `restore_kv_set` の名前を一般にしたもの。
  `restore_kv_set` は主張を変えずにその系にした

### 仕様の例

- `tests/programs/arr_slice_break_val.rb` の `arr_slice_break_neg(a, k)`:
  `a.each_slice(k) { |s| x = s.each { |y| break y * 2 if y < 0; t += y }; t += x if x.is_a?(Integer) }`
- `Specs/ArrSliceBreakVal.lean` の `arr_slice_break_neg_call`: 区切り（`j * K` 番目から `min K (L - j * K)` 個）ごとに、前から
  0 以上で続く要素の和と、そのあとに負の要素があればその2倍を足したもの（`sliceBreakNegSum`）の和を返す
- 外は組み込みの配列の `each_slice` の一般の補題 `each_slice_stops`（これまで仕様の証明から使われていなかった）。Hash の
  `each_slice` と違い、組み込みの配列のメソッドはブロックを frames に積まずに直接呼ぶので、外の不変条件は環境・出力・frames と
  受け手の配列だけでよい。区切りの配列はヒープの末尾に足される（`arrGet_append_self`）
- `break` の値は要素の2倍（`y * 2`）で、整数のモードに収まることを前提に足した

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内のブロックの本体を「足す」以外の状態の書き換え（ほかの変数・配列への `<<`）にした形
- 同じ形を Range の `each_slice`（`range_each_slice_stopsGEF`）や配列の `each_cons` に当てはめた例
