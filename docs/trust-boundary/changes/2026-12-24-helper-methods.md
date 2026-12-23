# 多重代入・組み込みのメソッド・`Hash.new` のブロックなどの書き換え（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-helper-methods.md](../../decisions/2026-12-24-helper-methods.md)。

## 補題と定理

`lean/SpinelSem/Specs/SwapItems.lean`（`tests/programs/swap_items.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `swap_call`: `xs` が配列で、i・j が 0 以上で長さより小さければ、`swap(xs, i, j)`（本体は `xs[i], xs[j] = xs[j], xs[i]`）は `xs` を返し、
  中身を i 番目と j 番目を入れ替えたもの（`swapSpec`）にする。ほかの配列・オブジェクト、ローカル変数、出力は変わらない。要素の値は何でもよい。
- `swapSpec_left`・`swapSpec_right`・`swapSpec_other`・`swapSpec_length`: `swapSpec` の i 番目は元の j 番目、j 番目は元の i 番目で、ほかの要素と長さは同じ。
- `program_output`: ファイル全体の出力。

定理が述べているのは、右辺を配列に入れてから1つずつ代入する、書き換えた後の `swap` について。元の多重代入と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、左辺に添字・属性・入れ子がある多重代入、クラスなどのパターンの `case`、ブロックを渡す `fetch`・`merge`・`C.new`、
`Hash.new` のブロック、`public_send`、`method(:f)`、モジュールの関数へのブロックなどに広がった。書き換えない条件は決定の記録にある。

## 信頼する基盤

`harness/source_rewrite_forms.rb` と `harness/source_rewrite_dispatch.rb` が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- `HelperPass` の `DEFS` に Ruby で書いた、組み込みのメソッドの定義。CRuby と同じ値・同じ例外を返すこと
- 多重代入の、左辺の受け手と添字、右辺、代入の順
- `Hash.new` のブロックを使うファイルで、既定値を読む書き方が `h[k]` だけであることの判定（`DefaultProcPass::HIDDEN`）
- `public_send` で呼べない private のメソッドの一覧。書き換えを動かす CRuby から読む（`DispatchPass::PRIVATE`）

`harness/ast.rb` は、並べて書いた文字列リテラル（`"a" "b"`）を1つのリテラルとして読むようになった。
