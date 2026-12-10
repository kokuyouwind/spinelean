# 段階190: 配列の each_slice の区切りを受け手の大きさで抑え、満ちていない最後の区切りで終える

docs/decisions/2026-12-10-array-slice-grow.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`sliceLoop_stops`** | 組み込みの `Array#each_slice` の繰り返しの、ブロックが失敗で抜けてよい形を `catchBrkO` を通した形で言ったもの。配列を書き換えなければ、満ちていない最後の区切りのあとに終わっても受け手を返す（`BlockBuiltinLemmas`） |
| `sliceCap_spec` | 配列を書き換えなければ、区切りの大きさを呼んだ時点の長さで抑えても、区切りの数と中身は同じ |
| `eachSliceO_stops` | 上の2つを `eachSliceO` に当てた形。`each_slice_inv`・`each_slice_stops` はこれから主張を変えずに証明し直した |
| **`sliceLoop_grow`**・**`eachSliceO_grow`** | ブロックが受け手の配列を伸ばしてよい形: どの回でも満ちた区切りが取れ、`N` 回目のあとに配列が `N` 個の区切りに収まっていれば、`N` 回で受け手を返す（`ArrSliceGrowLemmas`） |
| `sliceCap_single` | 要素1つの配列の区切りの大きさは 1 |
| **`Specs.ArraySliceGrow.repeat_first_call`** | `xs.each_slice(k) { \|s\| xs << s[0] if xs.size < m }; xs` は、要素1つの配列 `[x]` を `x` が `m` 個の配列に伸ばして返す（`tests/programs/array_slice_grow.rb`。以前の意味論では `k ≥ 2` のとき要素2つで止まっていた） |

## 主張の変更

凍結した主張は変えていない。`each_slice_inv`・`each_slice_stops`・`DenoteProof` の `eachSliceO_congr`・`eachSliceO_eventually` の
主張は変わらない。`sliceBlk` に受け手の引数が増えたので、`blockLoop` の段の `blockLoop_slice_inv`・`blockLoop_slice_stops`
（使っていたのはこの2つの系だけ）は同じ形で言えず、`catchBrkO` を通した `sliceLoop_stops` に置き換えた。`sliceBlk_congr`・
`sliceBlk_eventually` は引数 `recv` が増えただけ。

## 意味論の範囲

意味論の誤りを直した: 組み込みの `Array#each_slice`（`eachSliceO`）は、区切りの大きさを呼んだ時点の長さで抑え（`sliceCap`。
CRuby の `limit_by_enum_size`）、満ちていない区切りのブロックが成功したら `break` と同じ形で終える（`sliceBlk`。CRuby はその区切りを
`each` が終わってから渡す）。ブロックが配列を伸ばしたときだけ以前と違う。テストプログラム `tests/programs/array_slice_grow.rb` を
足した（CRuby と意味論は一致。Spinel は以前の意味論と同じ動きなので `# spinel-bug: reports/2026-12-10-array-slice-grow.md`）。

## 信頼する基盤

変更なし。
