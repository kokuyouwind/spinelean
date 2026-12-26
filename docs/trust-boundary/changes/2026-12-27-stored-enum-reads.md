# ブロックなしの map などの書き換えで、読めなくなっていた形を戻す（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-stored-enum-reads.md](../../decisions/2026-12-27-stored-enum-reads.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

`harness/ast.rb` は、`r % 2` の r が Range だと決めるときに、同じ def の中の代入だけを見る。前は、ファイル全体の同じ名前の変数を見ていた。
`harness/source_rewrite_stored_enums.rb` も、変数に入る値を同じように調べる。`tests/programs/stored_enum_scopes.rb` と
`stored_enum_each_symbol.rb` で、CRuby・Spinel・意味論を比べる。
