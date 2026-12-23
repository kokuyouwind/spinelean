# 組み込みのメソッドに渡すキーワード引数の書き換え（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-builtin-keywords.md](../../decisions/2026-12-24-builtin-keywords.md)。

## 補題と定理

`lean/SpinelSem/Specs/BankersRound.lean`（`tests/programs/bankers_round.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `settle_run`: `settle(amount)`（本体は `amount.round(-2, half: :even)`）は `bankersRound amount` を返し、状態を変えない。amount は任意の Integer。
  Spinel モードでは、100の倍数に四捨五入した値が int64 に収まること。
- `bankersRound_spec`: `bankersRound n` は100の倍数で、n との差は50以下。差がちょうど50なら百の位は偶数。
- `bankersRound_unique`: その3つを満たす値はほかにない。
- `exact_run`・`half_run`: 書き換えが足した関数 `__sr_round_exact`・`__sr_half` の、この引数での値。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後の `settle` について。元の `round(-2, half: :even)` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`round(half:)`・`chomp:`・`offset:`・`exception:`・`freeze:`・`symbolize_names:`、書式の `%<a>d`、
最後の引数の Hash になるキーワード、Struct の `keyword_init:` に広がった。

## 信頼する基盤

`harness/source_rewrite_builtin_keywords.rb` と `harness/source_rewrite_struct_keywords.rb` が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- `HELPERS` に Ruby で書いた関数。CRuby と同じ値・同じ例外を返すこと（Float の丸めは CRuby の `numeric.c` の手順を写している）
- キーワードをまとめた Hash を、最後の引数の値として扱うメソッドの表 `HASHES`
- 受け手がこのファイルのクラスのオブジェクトでないことの判定（同じ名前の定義がファイルにないこと）
