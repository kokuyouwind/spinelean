# String の比較と、Symbol の比較・Symbol の配列の sort・min・max

docs/decisions/2026-12-08-str-sym-compare.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`arr_sort_syms_spec`** | Symbol の配列の `sort` は、名前の並べ替えで名前の辞書順の新しい配列をヒープの末尾に置く（`StrSymCompareLemmas.lean`） |
| **`arr_min_syms_spec`**・**`arr_max_syms_spec`** | Symbol の配列の `min`・`max` は要素のどれかで、名前が最小・最大（同） |
| `arr_sort_syms_run`・`arr_min_syms_run`・`arr_max_syms_run` | 上の3つを `strSort`・`strsMin`・`strsMax` の形で書いたもの（同） |
| `evalBinOp_lt_str` ほか8つ | String どうし・Symbol どうしの `< <= > >=` は `strBefore` の辞書順（同） |
| `evalBinOp_lt_str_nonstr` | String と String でもオブジェクトでもない値の `<` は ArgumentError（同） |
| `srange_count_arg` | String の Range の `count(v)` は、要素の列のうち `v` と等しいものの数（同） |
| `symPairs?_map`・`keySort_syms`・`keyInsert_syms`・`strPairsMin_syms`・`strPairsMax_syms`・`syms_not_other` | Symbol の配列を String の配列の手順に写す補題（同） |
| `Specs.StrSymCompare.program_output` | `tests/programs/str_sym_compare.rb` 全体の出力（生成） |

## 主張の変更

変えていない（凍結した主張も、既存の補題の主張も）。

## 意味論の範囲

- String の `<`・`<=`・`>`・`>=`: 右辺が String なら辞書順。右辺が String でもオブジェクトでもなければ ArgumentError。右辺がオブジェクトは対象外のまま
- Symbol の `<`・`<=`・`>`・`>=`: 右辺が Symbol なら名前の辞書順、ほかは ArgumentError（これまでは対象外）
- Symbol だけの配列の `sort`・`min`・`max`（これまでは対象外）
- String の Range の `count(v)`（端のある Range で、`v` がオブジェクトでないとき）
- テストプログラム `tests/programs/str_sym_compare.rb`（CRuby・Spinel・意味論で一致）
