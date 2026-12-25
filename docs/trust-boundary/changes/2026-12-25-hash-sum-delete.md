# Hash の sum のブロックの中で組を消す形（2026-12-25）

docs/decisions/2026-12-25-hash-sum-delete.md

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

変更なし。`Eval.lean` は変えていない。

## 信頼する基盤

- `harness/source_rewrite_value_ops.rb` の `sum` の関数が、Hash を配列に写さずに回す
- `harness/source_rewrite_coerce.rb` の `sum` の関数が、数でない値が出たところで誤差の補正を捨て、Array でないものは `-0.0` から始めても 0.0 を返す
