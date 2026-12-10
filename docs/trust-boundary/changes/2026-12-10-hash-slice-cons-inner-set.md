# Hash の each_slice・each_cons の内の each の本体が Hash#[]= で書く形

docs/decisions/2026-12-10-hash-slice-cons-inner-set.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`elems_each_hset_untilN`** | 番地 `q` の配列を `ps.each { \|y\| break w if cond; g[ke] = ge }` で回すと、条件が成り立つ最初の要素の手前までの `kg` から `vg` への対応を、`g` が指す番地 `ga` の Hash に前から順に書く（`setL`）。`break` したら `w`、回し切れば配列を返す。環境・出力・frames は変えない（`ElemsEachSetLemmas`） |
| `setL`・`setL_succ`・`hashGet_lt_length`・`hashGet_set_same`・`heap_set_hashGet`・`HeapUpd.hashGet_of_not` | 対応を順に書いた組の列と、Hash の番地の読み書きの補題（`ElemsEachSetLemmas`） |
| **`Specs.HashSliceConsInnerSet.hash_slice_inner_set_call`** | `g = {}; h.each_slice(k) { \|w\| w.each { \|kv\| break if kv[1] < 0; g[kv[0]] = kv[1] } }; g` は新しい Hash を返し、その組は、区切りごとに前から値が 0 以上で続く組のキーから値への対応を前から書いたもの（`sliceInner`）、既定値は nil（`tests/programs/hash_slice_cons_inner_set.rb`）。外は `hash_each_slice_stopsET` |
| **`Specs.HashSliceConsInnerSet.hash_cons_inner_set_call`** | `h.each_cons(k)` で、窓ごとに前から値が 0 以上で続く組の値からキーへの対応を書いた Hash を返す（`consInner`）。外は `hash_each_cons_stopsET` |
| `Specs.HashSliceConsInnerSet.win_set_kv`・`kv_get0`・`kv_get1` | 区切り・窓の1回分（キーと値の式を組の2つの整数の関数で受ける）と、`kv[0]`・`kv[1]` |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_inner_set.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
