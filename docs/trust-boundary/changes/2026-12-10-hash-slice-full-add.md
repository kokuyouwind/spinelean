# 段階194: Hash の each_slice の補題の整理と、満ちた区切りが新しいキーを足す仕様

docs/decisions/2026-12-10-hash-slice-full-add.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hash_each_slice_mutL`** | `hash_each_slice_mut` の一般形。満ちていない最後の区切りのブロックが `break`・例外で抜けたときの性質を別の述語 `Ql` で受け、結論を「`Q` の状態の `each` の数を戻したもの」と「`Ql` の状態そのもの」に分けた（`HashSliceConsWiRevLemmas`） |
| `hash_each_slice_mut` | `hash_each_slice_mutL` の `Ql := Q` の系に書き直した（主張は変えない） |
| `hash_each_slice_stopsETXI_lim` | `hash_each_slice_mutL` の系として証明し直した（主張は変えない。証明は約 220 行から約 100 行） |
| **`Specs.HashSliceFullAdd.slice_full_add_call`** | キーが `0, 1, …, L - 1` の Hash で、`slice_full_add(h, k)`（`h.each_slice(k) { \|s\| h[s[0][0] + k] = s[0][1] }` を `rescue RuntimeError` で囲む）は、`0 < k ≤ L` なら `k` の倍数のキーの値を最初の値にし、`L` が `k` で割り切れれば `:runtime_error`（最後の満ちた区切りがキー `L` を足そうとする）、割り切れなければキー `(L / k + 1) * k` に最初の値を足して `:done` を返す。どちらでも `each` の数は 0 に戻る（`tests/programs/hash_slice_full_add.rb`） |

## 主張の変更

凍結した主張は変えていない。既存の補題の主張も変えていない（`hash_each_slice_mut` と `hash_each_slice_stopsETXI_lim` は証明だけを
書き直した）。`hash_each_slice_mutL` は `hash_each_slice_mut` を系として含む一般化。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_full_add.rb` を足した（CRuby と意味論が一致。Spinel は回す前の値で
組を作り、回している最中に新しいキーを足しても例外にしないので `# spinel-bug:` の注釈つき）。

## 信頼する基盤

変更なし。
