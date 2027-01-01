# 関係のないクラスに同じ名前のメソッドがあるときの誤りと、undef の後の remove_method（2027-01-01）

決定の記録は [docs/decisions/2027-01-01-same-name-elsewhere.md](../../decisions/2027-01-01-same-name-elsewhere.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

読む側（`harness/`）で、main で違う値になっていた形を直した。

- `source_rewrite_block_delivery.rb`: 同じ名前の定義がほかの自作のクラスにだけあれば、値を2つ渡す each を持つクラスのオブジェクトへの呼び出しを、組み込みのものとして読む
- `source_rewrite_procs.rb`: 値を2つ渡す Enumerator を返しうる名前のメソッドを自作しているとき、その呼び出しの結果を、渡す値の数がわからない受け手として扱う
- `source_rewrite_method_table.rb`: `remove_method` は、同じクラスの前の `undef` も取り消す。取り消すものがない `remove_method` は書き換えない
- `source_rewrite_missing.rb`: `each_slice`・`each_cons` のあるファイルでは、Enumerable のクラスの method_missing から `size` の def を作らない
- `source_rewrite_core_ivars.rb`: 前の段が置いた `@__sr_…` への `instance_variable_get`・`instance_variable_set` は書き換えない
- `source_rewrite_proc_jumps.rb`: `Hash.new { … }` のような組み込みのクラスの呼び出しのブロックは、ほかのクラスに同じ名前の関数があっても、後まで残るものとして扱う

確かめているのは `harness/rewrite_mix_check.rb`（使わない同じ名前の定義を足す書き変えも含む）・`harness/block_delivery_check.rb`・`harness/rewrite_found.rb`。
