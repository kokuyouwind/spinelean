# 名前を渡す inject と、ブロックなしの find・sort_by など（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-inject-names.md](../../decisions/2026-12-24-inject-names.md)。

## 補題と定理

`lean/SpinelSem/Specs/CommonDivisor.lean`（`tests/programs/common_divisor.rb`）

- `common_divisor_call`: `xs.inject(0, :gcd)` を返すメソッドは、`xs` の全部の最大公約数 `gcdAll xs` を返し、状態を変えない
- `dvd_gcdAll`: `d` が `gcdAll xs` を割り切るのは、`xs` の要素をどれも割り切るとき、そのときに限る

## 主張の変更

なし。

## 意味論の範囲

変更なし（`Eval.lean` は同じ）。

## 信頼する基盤

読む前の書き換えに2つの段を足した。

- `InjectPass`（`harness/source_rewrite_inject.rb`）: 名前を渡す `inject`・`reduce` を、ブロックつきの形にする
- `BlocklessPass`（`harness/source_rewrite_enum_blockless.rb`）: ブロックなしの `find`・`sort_by` などを、そのメソッドを呼ぶ `each` を持つクラスの Enumerator にする

元の文面が読めるファイルでも使い、書き換えた文面が読めなければ元の文面で読む。
確かめているのは `harness/enum_name_check.rb`（`make check` の `enum-name-check`）。書き換えの前後を CRuby で比べ、続けて CRuby と意味論を比べる。
