# Hash の each_slice・each_cons を直接ブロックつきで呼び、内の each が break で抜けてよい仕様

docs/decisions/2026-12-08-hash-slice-cons-direct.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`pairs_each_add_upto`** | 組の配列を `ps.each { \|kv\| break if kv[bsel] > m; t += kv[sel] }` で回すと、`kv[bsel]` が `m` を超える最初の組の手前までの `sel` 番目を足す（内の `break` は内の `each` だけを抜ける。`each_arr_stops` の当てはめ。`HashSliceConsDirectLemmas.lean`） |
| **`leadCount`**・**`leadCount_le`**・**`leadCount_spec`** | 前から続けて成り立つ個数と、その性質 |
| **`sumEnv`**・**`sumEnv_cases`**・**`sumEnv_lookup_t`**・**`sumEnv_lookup_ne`** | `u` 個足したあとの環境 |
| **`Specs.HashSliceConsDirect.hash_slice_vals_upto_call`** | `h.each_slice(k) { \|s\| s.each { \|kv\| break if kv[0] > m; t += kv[1] } }` は、区切りごとにキーが `m` 以下で続く組の値を足したものの和を返す（`hash_each_slice_stopsET` を直接使う） |
| **`Specs.HashSliceConsDirect.hash_cons_keys_first_call`** | `h.each_cons(k) { \|w\| break if c >= m; c += 1; w.each { \|kv\| t += kv[0] } }` は、前から `min S m` 個の窓の組のキーの和を返す（外の `break` で抜ける） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_direct.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変えていない。
