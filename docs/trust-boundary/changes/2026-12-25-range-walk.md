# `Range#each` の定義し直しと、開き直した組み込みのクラスの残りを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-range-walk.md](../../decisions/2026-12-25-range-walk.md)。

## 補題と定理

`lean/SpinelSem/Specs/RangeEndsEach.lean`（`tests/programs/range_ends_each.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `width_before`・`width_after`: 2回定義した `Range#width` の、先の定義は `b - a`、後の定義は `b - a + 1` を返す。差と和が Integer のモードに収まることが前提。
- `program_output`: each を定義し直す前と後の `sum`・`each`・`to_a`・`width` を呼ぶ、ファイル全体の出力。

定理が述べているのは、書き換えた後の関数とクラスについて。元の Ruby と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録の表の形に広がった。

## 信頼する基盤

次のファイルが、Ruby ソースから意味論の AST への変換に加わった。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/source_rewrite_range_walk.rb`: 中で `Range#each` を呼ぶ操作の表 `IMPLICIT_CALLERS` に抜けがないことと、組み込みの each のままの答えを
  両端から出す式
- `harness/source_rewrite_range_new.rb`: `Range.new` をリテラルの形にする
- `harness/source_rewrite_send_names.rb`: `send` の名前が、文面に書いたリテラルのどれかに決まることの判定
- `harness/source_rewrite_core_ivars.rb`・`harness/source_rewrite_core_view.rb`: 組み込みのクラスの本体の `@x` と、Enumerable に届く super
- `harness/source_rewrite_core.rb`: 引数の数が合わない呼び出しの例外と、定義し直したメソッドの、どの定義が効いているかの判定

`harness/ast.rb` は、書き換えが足した関数のうち、呼ばれず、中身を読めないものを捨てるようになった。
