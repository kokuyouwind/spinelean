# クラスの値に、ブロックを渡して関数を呼ぶ・`k[...]`・`k.members`（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-class-value-calls.md](../../decisions/2026-12-25-class-value-calls.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.TurnedShapes.program_output` | `tests/programs/turned_shapes.rb` 全体の出力（2つのモードで同じ） |
| `rect_turned`・`tile_turned` | `turned_width(k, w, h)` は、k が `Rect`（Struct）でも `Tile`（Data）でも、どんな値の w・h でも h を返す |

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

変えていない。前提も足していない。

## 意味論の範囲

前は意味論の対象外で止まり、いまは値か例外になる形。一覧は決定の記録の 2 にある。
`classCallO`（`Eval.lean`）は、メソッド表・組み込みのどれも当たらなかった呼び出しだけを受けるので、前から値が決まっていた形は変わらない。

## 信頼する基盤

- `harness/source_rewrite_class_values.rb`: クラスの値への呼び出しを振り分ける文の最後の枝が、対象外の印ではなく元の呼び出しになった。
  どのクラスが来るかの判断は、書き換えから意味論に移った
- `harness/ast.rb`: `def self.frozen?` か `def self.freeze` のあるファイルの `x.frozen?`・`x.freeze` は読まない（変数に入ったクラスの値では、
  組み込みのメソッドでなくその定義を呼ぶため）
- `harness/ast.rb`・`source_rewrite_hidden_class.rb`・`source_rewrite_dispatch.rb`・`source_rewrite_struct_bases.rb`・`source_rewrite_to_ary.rb`・`source_rewrite_last_match.rb`・`source_rewrite_error_fields.rb`: 読み方の誤り9つの直し（決定の記録の 5）
