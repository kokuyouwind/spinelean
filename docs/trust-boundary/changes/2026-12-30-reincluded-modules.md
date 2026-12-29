# 上のクラスが混ぜたモジュールを、もう1度 include する形（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-reincluded-modules.md](../../decisions/2026-12-30-reincluded-modules.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

- `source_rewrite_top_names.rb`: 上のクラスが前に混ぜたモジュールは、下のクラスの include で入らないこと
- `ast.rb` の `check_include_order`: 下のクラスより後に上のクラスが同じモジュールを混ぜる形を、すべて断ること
- `ast_implicit.rb`: `count`・`delete`・`squeeze` に2つ以上の集合を渡す形で、2つ目が変換を持つ値なら止めること
