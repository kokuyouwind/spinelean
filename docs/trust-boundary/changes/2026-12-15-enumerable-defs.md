# 段階281: Spinel の Enumerable の Ruby 定義と組み込みのメソッドの一致

docs/decisions/2026-12-15-enumerable-defs.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`program_output`** | tests/programs/enumerable_defs.rb 全体の出力（CRuby モードと Spinel モードで同じ） |
| **`any_call`**・**`all_call`**・**`none_call`**・**`find_call`**・**`find_index_call`**・**`take_while_call`**・**`drop_while_call`**・**`count_call`** | 状態を変えないブロックで、Spinel の定義の結果を具体的に書いたもの |
| **`min_by_call`**・**`max_by_call`**・**`arr_min_by_call`**・**`arr_max_by_call`** | ブロックの値が Integer のとき、Spinel の定義と組み込みの `Array#min_by`・`max_by` の結果（`byVal`） |
| **`*_eq_builtin`**（`any?`・`all?`・`none?`・`find`・`find_index`・`take_while`・`drop_while`・`count`・`min_by`・`max_by`） | 組み込みのメソッドと結果がちょうど一致する |
| **`partition_call`**・**`arr_partition_call`**・**`partition_vs_builtin`** | `partition` は返す組の中身が同じで、新しい配列を作る順だけが違う |

補題: `takeWhile_of_all`・`takeWhile_of_take_all`・`dropWhile_snoc`・`dropWhile_nil_of_all`・`set_last`・`set_two_fst`・`set_two_snd`・
`arrGet_two_fst`・`arrGet_two_snd`・`filter_take_succ'`・`countP_take_succ`、組み込みの本体の `builtinEnumTarget_arrMinBy`・
`builtinEnumTarget_arrMaxBy`・`builtinEnumTarget_arrPartition`（いずれも `Specs/EnumerableDefs.lean`）。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

意味論（Lean の評価器）は変えていない。Ruby の AST の読み方を2つ足した（次の節）。

## 信頼する基盤

harness/ast.rb（Ruby ソース → 意味論の AST）に次を足した。

- `r[k] ||= v`・`r[k] &&= v`: `r`・`k` を1回だけ評価して `r[k] || (r[k] = v)`（`&&` も同様）に読む
- 式展開の値の位置（条件式の枝・括弧の中も）の `x.class`: 組み込みの値のクラスとそのファイルで定義したクラスを `is_a?` で順に
  調べて、クラスの名前の String に読む。どれでもない値は意味論の対象外

どちらも CRuby・Spinel・意味論の差分テスト（tests/programs/enumerable_defs.rb と手元の試し書き）で確かめた。
