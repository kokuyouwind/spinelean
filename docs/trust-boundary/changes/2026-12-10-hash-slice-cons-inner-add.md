# Hash の each_slice・each_cons の内の each が受け手の Hash に新しいキーを足そうとして例外になる形

docs/decisions/2026-12-10-hash-slice-cons-inner-add.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hash_each_slice_stopsETXI`** | Hash の `each_slice(n) { ... }` の約束（`ChunkStopsETX`）で、区切りを渡すときに Hash の組と既定値が変わらず、満ちた区切り（`j < es.length / n`）と組が `n` 個より少ないときの唯一の区切りでは動いている `each` の数が 0 でない（`HashIterAt`）。`hash_each_slice_stopsETXH` はその系 |
| `hash_each_slice_stopsETXI_lim`・`hashSliceLimit_run`・`chunkStopsETX_mono_R_lt`・`sliceLen_one` | 区切りの大きさを受け手の数で抑えたあとの形の約束と、抑える部分の評価、ほか |
| **`hash_each_cons_stopsETXI`** | Hash の `each_cons(n) { ... }` の同じ形。どの窓でも数が 0 でない。`hash_each_cons_stopsETXH` はその系 |
| `HashIterAt`・`HashIterAt.has` | 回している最中の受け手の Hash と、`HashHas` への忘れ方 |
| **`Specs.HashSliceConsInnerAdd.hash_slice_inner_add_call`** | `h.each_slice(k) { \|w\| w.each { \|kv\| break if kv[1] < 0; h[:last] = kv[0] } }` を `rescue RuntimeError` で囲んだメソッドは、どれかの区切りの最初の組の値が 0 以上なら false、なければ true を返し、Hash は `:last` に 0 を足したものになる（`tests/programs/hash_slice_cons_inner_add.rb`）。前提に、組が `k` 個以上あって満ちていない最後の区切りがあればその最初の組の値が負 |
| **`Specs.HashSliceConsInnerAdd.hash_cons_inner_add_call`** | `each_cons(k)` 版（`h[:last] = kv[1]`）。前提は組の数だけ |
| `Specs.HashSliceConsInnerAdd.win_first_add`・`hash_set_busy`・`hashLookup_sym_none`・`busy_of_slice`・`runtimeError_catches`・`headNonneg` | 区切り・窓の1回分（最初の組で `break` か RuntimeError）、回している最中の Hash に新しいキーを足すと RuntimeError、ほか |

## 主張の変更

凍結した主張は変えていない。`hash_each_slice_stopsETXH`・`hash_each_cons_stopsETXH` は主張を変えずに、強めた `*_stopsETXI` の系として
証明し直した（一般化・強化）。意味論の修正で Hash の `each_slice` の本体（`hashEachSliceBody`）の定義は変わったが、それを使う補題の主張は変わらない。

## 意味論の範囲

意味論の誤りを直した: Hash の `each_slice(n)` は、組が `n` 個より少ないとき区切りの大きさを組の数にして、唯一の区切りを Hash の
`each` の中で渡す（CRuby の `limit_by_enum_size`。`hashSliceLimitE`）。それまではその区切りを `each` の後で渡していたので、ブロックが
新しいキーを足すと CRuby は RuntimeError、意味論は足していた。テストプログラム `tests/programs/hash_slice_cons_inner_add.rb` を足した（CRuby と意味論は一致。Spinel は例外に
しないので `# spinel-bug: reports/2026-12-01-hash-map-add-key.md`）。

## 信頼する基盤

変更なし。
