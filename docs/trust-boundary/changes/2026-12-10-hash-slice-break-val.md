# 段階172: 内の each の break が値を持ち、抜ける条件が一般の式の形

docs/decisions/2026-12-10-hash-slice-break-val.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`pairs_each_add_until`** | 組の配列を `ps.each { \|kv\| break w if cond; t += kv[sel] }` で回すと、条件が成り立つ最初の組の手前までの `sel` 番目を足し、回し切れば配列、`break` したら `w` を返す。条件と `break` の部分は一般の式で、状態を変えないことだけを前提にする（`HashSliceConsDirectLemmas.lean`） |
| **`untilSt`** | 上の補題の、`u` 個足した環境に `kv` を束ねた状態 |
| **`Specs.HashSliceBreakVal.hash_slice_break_key_call`** | `h.each_slice(k) { \|s\| x = s.each { \|kv\| break kv[0] if kv[0] > kv[1]; t += kv[1] }; t += x if x.is_a?(Integer) }` は、区切りごとに、前からキーが値以下で続く組の値と、次の組（あれば）のキーを足したものの和を返す（`tests/programs/hash_slice_break_val.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`pairs_each_add_upto` は主張を変えずに `pairs_each_add_until` の系として証明し直した。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_break_val.rb`（CRuby・Spinel・意味論が一致する）を足した。
