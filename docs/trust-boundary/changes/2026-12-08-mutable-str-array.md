# 書き換えできる String を含む配列の sort・min・max・include?

docs/decisions/2026-12-08-mutable-str-array.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`arr_sort_strPairs_run`** | 書き換えできる String を含む String の配列の `sort` は、中身の小さい順に要素（参照）を並べた新しい配列をヒープの末尾に置く（`MutStrArrayLemmas.lean`） |
| **`arr_min_strPairs_run`**・**`arr_max_strPairs_run`** | 同じ配列の `min`・`max` は `strPairsMin`・`strPairsMax`（同） |
| `keySort_perm`・`keyInsert_perm` | `sort` の結果は要素の並べ替え（同） |
| `strPairsMin_mem`・`strPairsMax_mem` | 空でない配列の `min`・`max` は要素のどれか（参照そのもの。同） |
| `strPairsH?_vals`・`numsOk_of_strPairs` | 中身と要素の組の列の要素は元の配列の要素、こうした配列は数の配列の手順に当たらない（同） |
| `delEqE_strRef_str` | 書き換えできる String の要素と文字列の値は中身で比べる（同） |
| `Specs.MutStrArray.program_output` | `tests/programs/mutable_str_array.rb` 全体の出力（生成） |

## 主張の変更

変えていない。`countEqE_ints`・`countEqE_strs`（BuiltinLemmas）と `deleteEqE_ints`（ArrayIndexLemmas）は、比べる前に `strDeref` を当てるように
なったので証明だけ直した。

## 意味論の範囲

- `Array#sort`・`min`・`max`: 要素がどれも String（文字列の値か書き換えできる String）で、書き換えできる String を含む配列は、中身で比べて
  要素そのものを返す（`strRefPickO`・`strRefSortO`）。`sort` で中身が等しく区別できる要素があるものは意味論の対象外
- `include?`・`count(x)`・`delete(x)`: 片方だけが書き換えできる String の組は中身で比べる（これまでは意味論の対象外）
- テストプログラム `tests/programs/mutable_str_array.rb`（CRuby・Spinel・意味論で一致）
