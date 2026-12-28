# 組み込みのメソッドが、ブロックと lambda に値を渡すときの渡し方

docs/decisions/2026-12-28-block-delivery.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `sumStopO_of_blockLoop` | 最後まで回った繰り返しの値を足せたなら、ブロックつきの `sum` は、集めた値の和になる（SumLoopLemmas.lean） |

## 主張の変更

主要定理の主張は変えていない。Hash のブロックつきの `sum` が、足せない値で止まるようになったのに合わせて、次の3つの補題に前提を足した。

- **`hashSumIterO_eq`**
  - 足した前提: `∀ m, (hashIterO W bound a k st).1 ≠ .error (.outOfModel m)`（集めた値を足した結果が対象外でない）
- **`sum_hash_key_acc`・`sum_assoc_hash_key_acc`**
  - 結論の等式に足した前提: `∀ m, (blockSumO mode (.int 0) acc s').1 ≠ .error (.outOfModel m)`
- 理由（3つとも同じ）: 足せない値が途中にあると、前の意味論は `blockSumO` の対象外をそのまま結果にしていた。いまは CRuby と同じ例外になるので、
  対象外のときの等式は成り立たない。値か例外になるときの等式は前と同じ

`sum_hash_pure` と Specs/HashMapDelete の定理は、主張を変えずに証明だけ直した。

## 意味論の範囲

- 数に配列・Hash を足す `sum` は TypeError になる（`sumObjErr`）
- Float から始めるブロックつきの `sum` と、Hash のブロックつきの `sum` は、足せない値が出たところで止まる

## 信頼する基盤

- `harness/source_rewrite_block_delivery.rb`: 値を配列1つにまとめて lambda に渡すメソッドの表。CRuby 4.0.4 の動きを、受け手16通り・呼び出し45通り・
  引数の形14通り・渡し方9通りの組み合わせで確かめた。`make check` では `block-delivery-check` が一部を流す
- `harness/source_rewrite_proc_values.rb`・`harness/source_rewrite_unfrozen_literals.rb`
- 3つの段は、書き換えを使わない読み方（ast.rb の `none`）でも使う
- `harness/ast_block_pass.rb`: 同じ名前のメソッドを自分で定義したクラスには、渡した Proc をそのまま渡す読み方に分ける
