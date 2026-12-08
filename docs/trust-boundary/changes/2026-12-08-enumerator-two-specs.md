# 値を2つ渡す Enumerator の count・any?・all?・none? の仕様と、まとめて渡すメソッドの &:sym

docs/decisions/2026-12-08-enumerator-two-specs.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_count_two`** | 値を2つ渡す Enumerator（`ValsTwo`）の `count { ... }` の一般の仕様。`%each_pack` が `ChunkStopsE` の形で2要素の配列を渡すとき、ブロックが分けた2つの値 `[x0, x1]` を受けて値を返せば truthy の数を返し、例外で抜ければ同じ例外で止まる（`EnumrTwoCountLemmas.lean`） |
| **`enumr_pred_two`** | 値を2つ渡す Enumerator の `any?`・`all?`・`none?` の一般の仕様。本体の形 `enumrPredBody f b0 stopT` で1つにまとめ、ブロックの値の truthy が `stopT` になったら `!b0`、最後まで回れば `b0` を返す（`EnumrTwoPredLemmas.lean`。`builtinEnumTarget_enumrAny`・`_enumrAll`・`_enumrNone`） |
| `Specs.EwiCountPred.ewi_count_pos_call`・`ewi_count_fixed_call`・`ewi_any_fixed_call`・`ewi_none_fixed_call`・`ewi_all_pos_call` | tests/programs/ewi_count_pred.rb の5つのメソッドの仕様（each_with_index の Enumerator に、引数1つ・2つのブロック） |

ブロックの前提は分けた2つの値を受けたときの形で書くので、`enumr_map_stopsE_two` の `hsplit` と違い、引数が1つのブロックにも使える。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。テストプログラム `ewi_count_pred.rb`（定理の対象）と `enumerator_sym_packed.rb` を足した。

## 信頼する基盤

- `harness/ast.rb` の `&:sym` の読み替え: 値をまとめてブロックに渡すメソッド（`SYM_BLOCK_PACKED`: `select`・`filter`・`find_all`・`reject`・
  `find`・`detect`・`sort_by`・`group_by`・`partition`・`min_by`・`max_by`・`sum`・`drop_while`）では、レシーバの Enumerator に `%sym_ok`
  を確かめない（`x.m(args) { |__sym_x| __sym_x.sym }` に読むだけ）。値を2つ渡す Enumerator でも、CRuby はこれらのメソッドに2つの値を
  配列1つにまとめて渡し、`&:sym` はその配列に sym を呼ぶので、読み替えたブロックと同じになる
