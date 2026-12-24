# int64 の外の整数リテラルと `rescue`、MatchData の添字、`default_proc=`（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-big-integer-rescue.md](../../decisions/2026-12-24-big-integer-rescue.md)。

## 補題と定理

`lean/SpinelSem/Specs/ShareBig.lean`（`tests/programs/share_big.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `share_call`: `total` が int64 に収まらないとき、`share(total, holders)` は、`holders` が 0 なら 0、そうでなければ切り捨ての商。
  ZeroDivisionError は `rescue` が受け止める。CRuby モードと Spinel モードで同じ
- `share_fair`: 正の `holders` で割った商 q は `holders * q ≤ total < holders * (q + 1)` を満たす
- `program_output`: ファイル全体の出力。int64 の外のリテラルと `rescue` があっても、両方のモードで成り立つ

## 主張の変更

文面の変更はなし。定義の中身が次のように変わる。

- `Expr.hasHandler`（と `Program.hasHandler`）: 前は `rescue` か `ensure` を含むとき true、いまは `ensure` を含むときだけ true。
  前提に `p.hasHandler = false` を持つ定理（`RunResult.adjust_of_ok`・`adjust_of_safe`・`runProgram_of_noWhile` など）は、
  `rescue` を含むプログラムにも使えるようになる。前に示せた前提はいまも示せるので、強める変更
- `RunResult.adjust`（`runProgram` の最後の段）: Spinel モードで結果ごと対象外にするのは、前は「int64 の外のリテラルと、`rescue` か `ensure`」、
  いまは「int64 の外のリテラルと `ensure`」を含むプログラム

## 意味論の範囲

- int64 の外の整数リテラルと `rescue` の両方を含むプログラム（Spinel モード）。あふれの RangeError を捕まえるものは対象外のまま
- MatchData の `[]`（Range・位置と長さ・Float）、`values_at`（引数はいくつでも）、`deconstruct_keys`
- `Hash#default_proc=`。`Hash.new { … }` と同じ書き換えで読む
- 64 ビットに収まらない数の `chr` のメッセージ、Rational の添字

## 信頼する基盤

- `harness/source_rewrite_dispatch.rb` の `DefaultProcPass`: `default_proc=` と、`default`・`default_proc` の読み出しの代わりに入れる定義。
  `default_proc=` のある文面は、そのままで読めても書き換える。`helper-check` と `source-rewrite-check` が、書き換えの前と後を CRuby で比べる
- `harness/source_rewrite_fill.rb`・`harness/ast.rb`（PR #527 のレビューで見つかった誤りの修正）: include したモジュールが `deconstruct_keys`・`deconstruct` を定義する
  Struct・Data に、組み込みと同じ定義を足して隠していた。いまは足さない。NUL を含む文字列の `Rational()` は対象外で止まる。
  同一性を比べるプログラムで `K = C.new` の `initialize` が `K` を読む形は読まない
- わかっている誤りを `docs/trust-boundary.md` に足した: int64 に収まらない添字は、CRuby と Spinel では RangeError、意味論では nil
