# 例外の receiver・args・key と、ないメソッドの呼び出し（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-error-fields.md](../../decisions/2026-12-25-error-fields.md)。

## 補題と定理

`lean/SpinelSem/Specs/RingBell.lean`（`tests/programs/ring_bell.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。

- `ready_ok`: トップレベルはメソッドの定義まで例外なく動き、そのときのメソッド表は `methods`
- `stone_or_other`: 受け手が `ring` を持たなければ、渡しておいた値が返る（どんな値でも）
- `bell_or_rings`: 持っていれば、`ring` の値が返る（どんな値でも）
- `stone_arg_kept`: `e.args` の要素は、呼び出しに渡した引数そのもの（どんな値でも）
- `stone_weight_kept`: `e.receiver` は、呼び出しの受け手そのもの（どんな値でも）
- `program_output`: ファイル全体の出力

前提は、メソッドの定義まで動かした状態から呼ぶことと、呼び出しの深さとくり返しの上限が 29 以上であること。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`NameError`・`NoMethodError`・`KeyError`・`FrozenError` の `receiver`、`NoMethodError#args`、
`KeyError#key` と、ふつうのクラス・Struct・Data のオブジェクトにないメソッドの呼び出しに広がった。

## 信頼する基盤

`harness/source_rewrite_error_fields.rb`・`harness/source_rewrite_lacks.rb` が、Ruby ソースから意味論の AST への変換に加わる。
`harness/ast.rb` は、読めないときに `LacksPass` を外してもう一度読む。ここに誤りがあると、元と違うプログラムについての証明になる。

- 控えた受け手と名前から作り直した message が例外の message と同じなら、その例外を起こしたのはその呼び出しであること。
  同じ message の例外を起こす、受け手か引数だけが違う呼び出しが続くときは、後の呼び出しを控えること
- クラスごとのメソッドの一覧が、ファイルの文面から読んだとおりであること（docs/trust-boundary/changes/2026-12-24-respond-to.md と同じ前提）
- どのクラスにもない名前の表（`respond_names.rb`）が固定した CRuby と同じこと。`tables-check` が毎回作り直して比べる
- 受け手と引数を一時変数に入れても、評価の順と値が変わらないこと
