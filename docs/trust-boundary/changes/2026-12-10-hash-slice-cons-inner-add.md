# Hash の each_slice・each_cons の内の each が受け手の Hash に新しいキーを足そうとして例外になる形

docs/decisions/2026-12-10-hash-slice-cons-inner-add.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hash_each_slice_stopsETXI`** | Hash の `each_slice(n) { ... }` の約束（`ChunkStopsETX`）で、区切りを渡すときに Hash の組と既定値が変わらず、満ちた区切り（`j < es.length / n`）では動いている `each` の数が 0 でない（`HashIterAt`）。`hash_each_slice_stopsETXH` はその系 |
| **`hash_each_cons_stopsETXI`** | Hash の `each_cons(n) { ... }` の同じ形。どの窓でも数が 0 でない。`hash_each_cons_stopsETXH` はその系 |
| `HashIterAt`・`HashIterAt.has` | 回している最中の受け手の Hash と、`HashHas` への忘れ方 |
| **`Specs.HashSliceConsInnerAdd.hash_slice_inner_add_call`** | `h.each_slice(k) { \|w\| w.each { \|kv\| break if kv[1] < 0; h[:last] = kv[0] } }` を `rescue RuntimeError` で囲んだメソッドは、どれかの区切りの最初の組の値が 0 以上なら false、なければ true を返し、Hash は `:last` に 0 を足したものになる（`tests/programs/hash_slice_cons_inner_add.rb`）。前提に、満ちていない最後の区切りの最初の組の値が負 |
| **`Specs.HashSliceConsInnerAdd.hash_cons_inner_add_call`** | `each_cons(k)` 版（`h[:last] = kv[1]`）。前提は組の数だけ |
| `Specs.HashSliceConsInnerAdd.win_first_add`・`hash_set_busy`・`hashLookup_sym_none`・`busy_of_slice`・`runtimeError_catches`・`headNonneg` | 区切り・窓の1回分（最初の組で `break` か RuntimeError）、回している最中の Hash に新しいキーを足すと RuntimeError、ほか |

## 主張の変更

凍結した主張は変えていない。`hash_each_slice_stopsETXH`・`hash_each_cons_stopsETXH` は主張を変えずに、強めた `*_stopsETXI` の系として
証明し直した（一般化・強化）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_inner_add.rb` を足した（CRuby と意味論は一致。Spinel は例外に
しないので `# spinel-bug: reports/2026-12-01-hash-map-add-key.md`）。

## 信頼する基盤

変更なし。
