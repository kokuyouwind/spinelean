# 配列と Hash の each_slice・each_cons の Enumerator の find を利用者の break で抜ける例（2026-12-11）

## 背景

docs/decisions/2026-12-11-range-slice-cons-any-find-break.md で、`%each_pack` が `ChunkStopsETX` の形で値を渡す Enumerator の
`find` の一般の補題 `enumr_find_TXB` を足し、Range の `each_slice` の `find` に当てはめた。次の候補に、同じ補題を配列や Hash の
`each_slice`・`each_cons` の `find` に当てはめることを残していた。

## 決めたこと

意味論は変えていない。新しい補題のファイルもない。

- 仕様の例 `tests/programs/arr_hash_slice_cons_find_break.rb` を足した
  - `arr_cons_find_gt(a, n, t)`: `a.each_cons(n).find { |w| break nil if w[0] < 0; w[0] > t }`。
    `arr_cons_enumr_chunkStopsE` を `enumr_find_TXB` に重ねる（`arr_cons_find_gt_call`）
  - `arr_slice_find_eq(a, n, u)`: `a.each_slice(n).find { |s| break nil if s[0] < 0; s[0] == u }`。
    `arr_slice_enumr_chunkStopsE` を `enumr_find_TXB` に重ねる（`arr_slice_find_eq_call`）
  - `hash_cons_find_break_add(h, n, k)`: `r = h.each_cons(n).find { |w| break nil if w[0][1] < 0; w[0][1] > k }` のあと `h[k] = 0`。
    `hash_cons_enumr_chunkStopsETX`（`B` を真にする）を `enumr_find_TXB` に重ねる（`hash_cons_find_break_add_call`）。`break` で
    抜けても Hash の「動いている `each` の数」が 0 に戻るので、そのあとの新しいキーの追加は RuntimeError にならない
- 配列の要素・Hash の値は整数の列 `vf` で表す（`ys[j] = .int (vf j)`、`es[j].2 = .int (vf j)`）
- 見つけた窓・区切りは配列なので、値を `Value` の関数で書かず、「nil か、ヒープ上の窓・区切りの配列への参照か」を場合ごとに述べる。
  Hash の窓は組の配列を並べた配列（`assocConsR`）で、どの番地も呼び出しの前のヒープより後ろにあるので、`h[k] = 0`（番地 `h` の
  書き換え）のあとも同じ形で残る（同じファイルの `assocConsR_upd`）

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- Hash の `each_with_object(k)` の `all?`・`none?` で `k` がもう Hash のキーになっている形（回している途中で値を書き換える）
- Hash の `each_slice` の `find`、配列・Hash の `each_slice`・`each_cons` の `any?` を利用者の `break` で抜ける形（同じ組み合わせで書ける）
