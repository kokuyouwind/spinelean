# 定義し直した include?・Struct の each_pair・Time の名前の誤りを直す（2027-01-01）

決定の記録は [docs/decisions/2027-01-01-own-find-and-pairs.md](../../decisions/2027-01-01-own-find-and-pairs.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

読む側（`harness/`）で、main で違う値になっていた形を直した。

- `source_rewrite_implicit.rb`・`source_rewrite_core.rb`: `==` と一緒に `include?`・`member?`・`index` も定義し直していても、組み込みの配列への呼び出しは、足した `==` を呼ぶ関数に書き出す
- `source_rewrite_block_delivery.rb`: Struct のブロックなしの `each_pair` があるファイルで、必須の引数が2つの lambda を、受け手のわからない `find`・`detect`・`map`・`collect` に渡すとき、受け手が Enumerator なら止める
- `source_rewrite_namespaces.rb`: 名前の `__sr_` を `::` に戻すとき、代わりのクラスの名前（`Time__sr_v` など）を残す
- `source_rewrite_mixin_inspect.rb`: モジュールの inspect を include したクラスを、後で開き直して inspect を足すときも、足すまではモジュールのものを呼ぶ

確かめているのは `harness/core_base_check.rb`・`harness/block_delivery_check.rb`・`harness/rewrite_mix_check.rb`・`harness/rewrite_found.rb`。
