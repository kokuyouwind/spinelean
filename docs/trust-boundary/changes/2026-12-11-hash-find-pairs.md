# 書き換えのない Hash の find が返す組を組の列として読む

docs/decisions/2026-12-11-hash-find-pairs.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArrHashSliceConsFindBreak.hash_cons_find_break_add_pairs`** | `hash_cons_find_break_add_call` で見つけた `i` 番目の窓を組の列に読み戻すと（`readPairs`）`(es.drop i).take n`（arr_hash_slice_cons_find_break.rb） |
| **`Specs.ArrHashSliceConsAnyBreak.hash_slice_find_break_add_pairs`** | `hash_slice_find_break_add_call` で見つけた `i` 番目の区切りは `(es.drop (i * n)).take n`（arr_hash_slice_cons_any_break.rb） |
| **`Specs.RangeHashFind.first_val_over_pair`** | `first_val_over_call` の戻り値を `readPair` で読むと、値が `t` より大きい最初の組（`ps.find?` を値に写したもの、なければ `none`）（range_hash_find.rb） |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

変えていない。凍結した主張も既存の補題・仕様の主張もそのままで、`*_pairs`・`*_pair` は既存の `*_call` の系として足した。
