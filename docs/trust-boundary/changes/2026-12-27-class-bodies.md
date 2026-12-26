# クラス・モジュールの本体の残りを読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-class-bodies.md](../../decisions/2026-12-27-class-bodies.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ZoneFees.per_kilo_call`** | `zone::PER_KG` は、`Zone` を渡しても、定数を自分では持たない `Island` を渡しても、`Zone` の `PER_KG` を返す（tests/programs/zone_fees.rb） |
| `ZoneFees.base_call`・`ZoneFees.per_kilo_abroad` | `zone::BASE` は渡したクラス自身の定数を返すこと、定数のないクラスでは NameError になること |

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、値にしたクラスの定数、どこにもない定数、クラスの本体の文の中で定義する定数、each のない Enumerable、
`<=>` のない Comparable に広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、`harness/source_rewrite_value_constants.rb`・`source_rewrite_missing_constants.rb`・
`source_rewrite_body_constants.rb`・`source_rewrite_mixin_defaults.rb` が加わる。信頼するのは次の判定。

- 定数の持ち主。クラスを開く文と混ぜる文の並びの写しを、読む側の CRuby で動かして答えさせる
- 定数の名前が、このファイルにも CRuby 4.0.4 にも、組み込みのクラスの中にもないこと
- 本体の文が、終わるまでにその定数を読まないこと（このファイルのメソッドを呼ばないこと）
- クラスとその上のクラス・モジュールが、each・`<=>` を持たないこと

確かめているのは `harness/class_body_check.rb`・`harness/source_rewrite_check.rb`・`harness/changed_programs.rb`。
