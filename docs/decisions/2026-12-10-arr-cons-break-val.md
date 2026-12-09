# 配列の each_cons と Range の each_slice の窓・区切りで、内の each が値つきの break で抜ける形（2026-12-10）

## 背景

docs/decisions/2026-12-10-arr-slice-break-val.md で、配列の `each_slice` の区切りを `s.each { |y| break y * 2 if y < 0; t += y }`
で回す形を、一般の補題 `elems_each_add_untilN` で示した。次の候補として、同じ形を配列の `each_cons` や Range の `each_slice` に
当てはめることを挙げていた。

## 決めたこと

意味論も補題も変えず、仕様の例を2つ足した。

- `tests/programs/arr_cons_break_val.rb` の `arr_cons_break_neg(a, k)`:
  `a.each_cons(k) { |w| x = w.each { |y| break y * 2 if y < 0; t += y }; t += x if x.is_a?(Integer) }`。
  外は Enumerable の Ruby の本体で回る配列の `each_cons`（`arr_each_cons_stopsGEF`、`ChunkStopsE`）で、ブロックは frames に積まれる。
  窓の配列は呼び出しの後に作った番地にあり、中身は `(a.drop j).take k`（`eachConsR`）
- 同じファイルの `range_slice_break_neg(lo, hi, k)`: `(lo..hi).each_slice(k) { |s| ... }` で、内は同じ。外は
  `range_each_slice_stopsGEF`（`ChunkStopsE`）、区切りの中身は `sliceAt (rangeVals lo hi false) k j`（`eachSliceR`）
- 内の `each` はどちらも `elems_each_add_untilN`（ブロックの引数は `y`）

どちらも外のブロックの不変条件は出力と frames（先頭がメソッドのローカル変数）だけで、ヒープは窓・区切りの配列が後ろに
足されるだけ（ブロックは書き換えない）。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内のブロックの本体を「足す」以外の状態の書き換え（ほかの変数・配列への `<<`）にした形
- Range の `each_cons` に当てはめた例
