# 配列と Hash の each_slice・each_cons の Enumerator の all?・none? を利用者の break で抜ける例（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-hash-slice-cons-any-break.md で、配列・Hash の `each_slice`・`each_cons` の `any?` を利用者の
`break` で抜ける例を足した。次の候補に、同じ Enumerator の `all?`・`none?` を利用者の `break` で抜ける形を残していた
（Range の版は range_slice_cons_all_none_break.rb）。`enumr_pred_TXB` は `all?`・`none?` も `b0`・`stopT` を変えるだけで扱えるので、
既存の補題の組み合わせで書ける。

## 決めたこと

意味論は変えていない。新しい補題のファイルもない。

- 仕様の例 `tests/programs/arr_hash_slice_cons_all_none_break.rb` を足した
  - `arr_cons_all_lt(a, n, t, u)`: `a.each_cons(n).all? { |w| break w[0] if w[0] > t; w[0] < u }`。
    `arr_cons_enumr_chunkStopsE` を `enumr_pred_TXB`（`b0 := true`・`stopT := false`）に重ねる（`arr_cons_all_lt_call`）
  - `arr_slice_none_eq(a, n, t, u)`: `a.each_slice(n).none? { |s| break s[0] if s[0] > t; s[0] == u }`。
    `arr_slice_enumr_chunkStopsE` を `enumr_pred_TXB`（`b0 := true`・`stopT := true`）に重ねる（`arr_slice_none_eq_call`）
  - `hash_slice_none_break_add(h, n, u)`: `r = h.each_slice(n).none? { |s| break nil if s[0][1] < 0; s[0][1] == u }` のあと `h[u] = 0`。
    `hash_slice_enumr_chunkStopsETX`（`B` を真にする）を `enumr_pred_TXB` に重ねる（`hash_slice_none_break_add_call`）
  - `hash_cons_all_break_add(h, n, k)`: `r = h.each_cons(n).all? { |w| break nil if w[0][1] < 0; w[0][1] > k }` のあと `h[k] = 0`。
    `hash_cons_enumr_chunkStopsETX`（`B` を真にする）を `enumr_pred_TXB` に重ねる（`hash_cons_all_break_add_call`）
- 値は「最初に止まる位置の値」（`firstStopVal`）で書く。止まる位置がなければ true（`gtBrkVal`・`negNilVal`）
- Hash の 2つは、`break` で抜けても Hash の「動いている `each` の数」が 0 に戻るので、そのあとの新しいキーの追加は RuntimeError にならない
  （`hash_slice_none_break_add` の例の1つは、`u` がもうキーなので値の書き換えになる。仕様は `hashInsert` で両方を含む）

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- Hash の `each_with_object(k)` の `all?`・`none?` で `k` がもう Hash のキーになっている形（回している途中で値を書き換える）
- Hash の `each_slice` の `any?` と、配列の `each_slice`・`each_cons` の `find` 以外の値を返すメソッド（`count`・`find_index`）を `break` で抜ける形
