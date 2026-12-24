# オブジェクトの dup・clone と initialize_copy（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-object-copies.md](../../decisions/2026-12-24-object-copies.md)。

## 補題と定理

`lean/SpinelSem/Specs/TicketCopy.lean`（`tests/programs/ticket_copy.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。

- `ready_ok`: トップレベルはメソッドの定義まで例外なく動き、そのときのメソッド表は `methods`
- `old_seat_kept`: 写しの席を変えても、もとの切符の席は変わらない（どんな値でも）
- `new_seat_set`: 写しの席は、変えた後の値になる（どんな値でも）
- `copies_counted`: 写すときに `initialize_copy` が1回だけ動く（どんな値でも）
- `program_output`: ファイル全体の出力

前提は、メソッドの定義まで動かした状態から呼ぶことと、呼び出しの深さとくり返しの上限が 19 以上であること。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、ふつうのクラス・Struct・Data のオブジェクトの `dup`・`clone` と、
`initialize_copy`・`initialize_dup`・`initialize_clone` の定義に広がった。

## 信頼する基盤

`harness/source_rewrite_copies.rb` と、`source_rewrite_own_new.rb` の `allocate` を作る部分に足した所が、Ruby ソースから意味論の AST への変換に加わる。
この段は、そのままで読めるファイルにも使う（意味論は `dup` を読んでから対象外で止まるため）。ここに誤りがあると、元と違うプログラムについての証明になる。

- オブジェクトが持ちうるインスタンス変数の名前が、クラスの本体の文面と `instance_variable_set` の引数で尽きること
- まだ値のない変数と nil の違いが、`defined?` と `instance_variable_defined?` でしか見えないこと。`instance_variables` のあるファイルは書き換えない
- 特異メソッドを持ちうるオブジェクトのあるファイル（`def o.f`・`extend` など）は書き換えないこと
- `initialize` を飛ばす印 `$__sr_bare` が、`new` の間だけ立つこと（docs/decisions/2026-12-24-own-new.md と同じ仕組み）
