# Hash の each_slice・each_cons の外のブロックが受け手の Hash を読んで別の Hash に書く形

docs/decisions/2026-12-10-hash-slice-cons-lookup-hash.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceConsLookupHash.hash_slice_lookup_hash_call`** | `g = {}; h.each_slice(k) { \|w\| g[w[0][0]] = h[w[-1][0]] }; g` は新しい Hash を返し、その組は、区切りごとに最初の組のキーから、最後の組のキーで受け手の Hash を引いた値への対応を前から `hashInsert` で書いたもの（`sliceFirstLast`）、既定値は nil（`tests/programs/hash_slice_cons_lookup_hash.rb`）。前提に受け手の Hash のキーが重ならないこと。外は `hash_each_slice_stopsETH` |
| **`Specs.HashSliceConsLookupHash.hash_cons_lookup_hash_call`** | `h.each_cons(k) { \|w\| g[w[-1][0]] = h[w[0][0]] }` は、窓ごとに最後の組のキーから、最初の組のキーで受け手の Hash を引いた値への対応を書いた Hash を返す（`consLastFirst`）。外は `hash_each_cons_stopsETH` |
| `Specs.HashSliceConsLookupHash.hash_slice_lookup_hash_call_list`・`hash_cons_lookup_hash_call_list` | 上の2つの系: `g` の組は対応を区切り・窓の順に並べたもの。キーが違うことは前提に足さず `hnd` から出す（`kf_inj`） |
| `Specs.HashSliceConsLookupHash.arrIndex_neg_one`・`hash_lookup_run`・`kf_inj` | 空でない配列の `-1` 番目は最後の要素、組の列にある整数のキーで Hash を引く、キーが重ならない組の列のキーの関数は単射 |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_lookup_hash.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
