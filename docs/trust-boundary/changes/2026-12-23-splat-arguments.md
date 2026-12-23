# 引数の `*xs` の書き換え（2026-12-23）

決定の記録は [docs/decisions/2026-12-23-splat-arguments.md](../../decisions/2026-12-23-splat-arguments.md)。

## 補題と定理

`lean/SpinelSem/Specs/SplatClamp.lean`（`tests/programs/splat_clamp.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `clamp_run`: `clamp(x, lo, hi)` は、x を lo 以上 hi 以下に収めた値。
- `clamp_in_run`: `limits` が2つの整数の配列 `[lo, hi]` なら、`clamp_in(x, limits)`（本体は `clamp(x, *limits)`）は同じ値を返し、状態を変えない。
- `program_output`: ファイル全体の出力。

定理が述べているのは、要素の数で場合分けした、書き換えた後の `clamp_in` について。元の `clamp(x, *limits)` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、呼び出しの `*xs`、`*r` を持つメソッドへのブロック、`*r` の後ろの必須の引数、`when *xs`、
条件だけの `case`、受け取った `&b` を組み込みのメソッドに渡す形に広がった。書き換えない条件は決定の記録にある。

引数が2つ以上でブロックのない `permutation` は、読まないことにした。CRuby は Enumerator を動かすときに ArgumentError にするが、意味論はその場で出していた。

## 信頼する基盤

`harness/source_rewrite_splat.rb` が、Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- 引数の評価の順と、配列を写す時点。`*xs` の後ろの引数が `xs` を書き換えるときに違いが出る
- `*r` を1つの配列で受け取る形に変えるとき、そのメソッドを呼ぶ文面を全部見つけること。ライブラリやクラスが呼ぶ名前の表（`OUTSIDE`）と、
  組み込みのクラス自身のメソッドの調べ方に抜けがあると、その呼び出しだけ引数の形が合わなくなる
- ブロックに渡る値の数の表（`ONE`・`TWO`）

確かめているのは `harness/source_rewrite_check.rb` と `harness/splat_check.rb`（どちらも書き換えの前後を CRuby で動かして比べる）。
