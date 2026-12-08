# Hash の each_slice・each_cons の区切り・窓をブロックの中で each で回して組を全部読む仕様

docs/decisions/2026-12-08-hash-slice-cons-each.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`pairs_each_add`** | 組の配列を `ps.each { \|kv\| t += kv[sel] }` で回すと、外の変数 `t` が組の `sel` 番目の和 `rangeSum` だけ進む（入れ子のブロックの不変条件。`HashSliceConsEachLemmas.lean`） |
| **`restore_kv_set`** | ブロックの変数 `kv` を外したあとの環境 |
| **`rangeSum`**・**`assocSliceR_get`**・**`assocConsR_get`** | 前から `u` 個の和と、区切り・窓の配列の中身（長さと `ps[t]` の組） |
| **`Specs.HashSliceConsEach.hash_slice_all_vals_call`** | `h.each_slice(k).with_index(1).reverse_each` のブロックの中で区切りを `each` で回して組の値を全部足す（例外で抜ける） |
| **`Specs.HashSliceConsEach.hash_cons_all_keys_call`** | `h.each_cons(k).with_index(1).reverse_each` のブロックの中で窓を `each` で回して組のキーを全部足す（`break` で抜ける） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_each.rb`（CRuby と意味論が一致する。Spinel はコンパイル時に
断る）を足した。

## 信頼する基盤

変えていない。
