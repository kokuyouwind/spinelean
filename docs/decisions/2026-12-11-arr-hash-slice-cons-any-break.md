# 配列と Hash の each_slice・each_cons の Enumerator の any? と、Hash の each_slice の find を利用者の break で抜ける例（2026-12-11）

## 背景

docs/decisions/2026-12-11-arr-hash-slice-cons-find-break.md で、配列の `each_slice`・`each_cons` と Hash の `each_cons` の `find` を
利用者の `break` で抜ける例を足した。次の候補に、Hash の `each_slice` の `find` と、配列・Hash の `each_slice`・`each_cons` の
`any?` を利用者の `break` で抜ける形を残していた。どれも既存の補題の組み合わせで書ける。

## 決めたこと

意味論は変えていない。新しい補題のファイルもない。

- 仕様の例 `tests/programs/arr_hash_slice_cons_any_break.rb` を足した
  - `arr_cons_any_eq(a, n, t, u)`: `a.each_cons(n).any? { |w| break w[0] if w[0] > t; w[0] == u }`。
    `arr_cons_enumr_chunkStopsE` を `enumr_pred_TXB` に重ねる（`arr_cons_any_eq_call`）
  - `arr_slice_any_eq(a, n, t, u)`: `a.each_slice(n).any? { |s| break s[0] if s[0] > t; s[0] == u }`。
    `arr_slice_enumr_chunkStopsE` を `enumr_pred_TXB` に重ねる（`arr_slice_any_eq_call`）
  - `hash_slice_find_break_add(h, n, k)`: `r = h.each_slice(n).find { |s| break nil if s[0][1] < 0; s[0][1] > k }` のあと `h[k] = 0`。
    `hash_slice_enumr_chunkStopsETX`（`B` を真にする）を `enumr_find_TXB` に重ねる（`hash_slice_find_break_add_call`）
  - `hash_cons_any_break_add(h, n, u)`: `r = h.each_cons(n).any? { |w| break false if w[0][1] < 0; w[0][1] == u }` のあと `h[u] = 0`。
    `hash_cons_enumr_chunkStopsETX`（`B` を真にする）を `enumr_pred_TXB` に重ねる（`hash_cons_any_break_add_call`）
- `any?` の値は「最初に止まる位置の値」（`firstStopVal`）で書く（`gtEqVal`・`negEqVal`）。`find` の値は配列なので、前の段と同じく
  「nil か、ヒープ上の区切りへの参照か」を場合ごとに述べる。Hash の区切りが `h[k] = 0` のあとも同じ形で残ることは
  `assocSliceR_upd`（`assocConsR_upd` の `each_slice` 版）で示す
- Hash の 2つは、`break` で抜けても Hash の「動いている `each` の数」が 0 に戻るので、そのあとの新しいキーの追加は RuntimeError にならない

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- Hash の `each_with_object(k)` の `all?`・`none?` で `k` がもう Hash のキーになっている形（回している途中で値を書き換える）
- 配列・Hash の `each_slice`・`each_cons` の `all?`・`none?` を利用者の `break` で抜ける形（Range の版は range_slice_cons_all_none_break.rb）
- Hash の `each_slice` の `any?`（同じ組み合わせで書ける）
