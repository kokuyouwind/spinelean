# 書き換えに隠れた誤りを探して直す（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-hidden-mistakes.md](../../decisions/2026-12-25-hidden-mistakes.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

変更なし（`Eval.lean` は同じ）。

## 信頼する基盤

読む前の書き換えと `harness/ast.rb` の、値が違う誤りを直した。形ごとの表は決定の記録にある。基盤に加わるものは次の3つ。

- `AliasCopyPass`（`harness/source_rewrite_alias_copies.rb`）: 組み込みと同じ名前を付ける `alias` を、中身を写した `def` にする
- `HiddenSelf`（`harness/source_rewrite_hidden_self.rb`）: 組み込みのクラスのオブジェクトが self のまま呼ばれる関数があれば、どの段も使わない。書き換えを減らすだけ
- `late_top_const`（`harness/ast.rb`）: クラスの中の def が、代入より前に読みうるトップレベルの定数 X を、`Holder::X` という名前の写しで読む。
  写しは X に代入したすぐ後に作るので、代入の前なら、CRuby と同じ文の NameError になる。`rescue` のあるファイルだけ

確かめているのは `harness/rewrite_mix_check.rb`（`make check` の `rewrite-mix-check`）。テストを書き変えたものと、見つけた形を、CRuby と意味論で直接比べる。
