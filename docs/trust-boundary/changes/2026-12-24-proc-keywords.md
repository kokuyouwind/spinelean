# ブロックと proc のキーワード引数の書き換え（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-proc-keywords.md](../../decisions/2026-12-24-proc-keywords.md)。

## 補題と定理

`lean/SpinelSem/Specs/ProcKeywordQuote.lean`（`tests/programs/proc_keyword_quote.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `cut_call`: `cut.call(base)` と `cut.call(base, rate: r)` は、`base * rate / 100`（`rate` を渡さなければ 10）を返し、状態を変えない。
- `quote_run`: `quote(price, percent)` は、`price` から 10% の額と `percent`% の額を引いた値を返す。`price` と `percent` は任意の Integer で、
  Spinel モードでは途中の値が Integer の範囲に収まること。ヒープの末尾に lambda と2つの Hash を足す。
- `quote_example`: 500 円と 20% で 350 円。
- `program_output`: ファイル全体の出力。

定理が述べているのは、キーワードの Hash を最後の引数で受け取る、書き換えた後の lambda について。元の `->(base, rate: 10)` と同じに動くことは、
下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、ブロック・proc・lambda のキーワード引数、クラスの関数と `C.new` の `&b`、`def` の後ろの必須の引数
（`def m(a, b = 1, *r, z)`）と分解する引数（`def m((a, b))`）に広がった。書き換えない条件は決定の記録にある。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/source_rewrite_procs.rb`: キーワードの渡し方を、proc が呼ばれうる所の全部から決めること。位置の引数の数・必須のキーワード・
  知らないキーワードの検査の順と、`ArgumentError` のメッセージ
- `harness/source_rewrite_params.rb`: 同じ名前の `def` と呼び出しを全部見つけてから `&b` をふつうの引数にすること、`def m(*t)` の代入の順

確かめているのは `harness/source_rewrite_check.rb` と `harness/proc_check.rb`（どちらも書き換えの前後を CRuby で動かして比べる）。
