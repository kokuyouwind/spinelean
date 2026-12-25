# 大きい Rational・無限大や NaN の Complex・数でない相手（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-rational-operands.md](../../decisions/2026-12-24-rational-operands.md)。

## 補題と定理

`lean/SpinelSem/Specs/RatioOf.lean`（`tests/programs/ratio_of.rb`）

- `ratio_spec`: `ratio n w` の分子・分母は、割った数を掛け戻すと `n`・`w` になる。分母は正で、分子と分母は互いに素
- `ratOpE_div`・`rational_new`: 意味論の `Rational(n, w)`（`w ≠ 0`）は `ratio n w` を返す
- `ratio_of_call`: `ratio_of(n, whole)` は `ratio n whole` を返し、状態を変えない。
  CRuby モードでは大きさの前提がなく、Spinel モードでは約分した分子・分母が 2^63 未満であることが前提（`RatFits`）
- `rat_numerator`・`rat_denominator`: 組み込みの `numerator`・`denominator` の呼び出しは、分子・分母を返す

## 主張の変更

主要定理の主張は変えていない。次の補題に、引数に書き換えできる String がないという前提（`strArgRefs f vs = false`）を足した。
前は、そのような引数を中身を読まずに渡し、対象外で止めていた。今は中身を読んで渡すので、前提がないと等式が成り立たない。
ふつうの引数では、前提は `simp` が自分で示す（`reduceStrArgRefs`）。

- `dispatchO_str`・`dispatchO_str_alloc`・`dispatch_of_noObj`・`dispatch_str`・`dispatch_str_gsub`・`dispatch_str_alloc`・`dispatch_cmp`

## 意味論の範囲

- Spinel モードの Rational の範囲を、分子・分母が 2^31 未満から 2^63 未満に広げた。計算は `ratOpE`
- `Rational#div`・`divmod`・`remainder`・`fdiv` の Float の相手、`===`、数でない相手の TypeError、`Math` の関数の Rational の引数を足した
- 無限大か NaN の部分を持つ Complex を作れるようにした。`*`・`/`・`**`・`arg` は対象外で止める
- 凍結したオブジェクトの `defined?(@a)` を値に入れた
- 閉じて空になった Queue の `pop(true)` を、nil から ThreadError に直した
- 凍結した値に、そのクラスにないメソッドをブロックつきで呼んだときの例外を、FrozenError から NoMethodError に直した。`harness/ast.rb` の `freeze_mark` が、メソッドを持つクラスの印をつける。凍結していない組み込みの値でも、ないメソッドのブロックつきの呼び出しは NoMethodError にした
- `[1].to_set(5)`・`[1].each_entry(5)`・`[1].each_with_index(5)`・`"a".each_line(1, 2)`・`[1].detect(1, 2)` を対象外にした。前は引数の数の ArgumentError にしていて、CRuby と違った
- `(-Float::INFINITY).rationalize`（引数なし）の例外の文を、`-Infinity` から `Infinity` に直した
- 書き換えできない String の組み込みのメソッドに渡した、書き換えできる String の中身を読むようにした。ブロックなしの `gsub(pat)` は、pat を覚える Enumerator なので除く
- Spinel モードで、終わりが 2^63 - 1 の Range を渡す `fill` と `slice!`、引数が2つとも変換できない `s[x, y] = v` の結果を、Spinel と同じにした。[boundary-ints](2026-12-24-boundary-ints.md) の決定では、`fill` を CRuby と同じ結果に、ほかを対象外にしていた
- `Integer(x, b)` の基数が C の `int` に収まらないときの RangeError と、`b` が -2^31 のときの例外の文を直した
- `s.slice!(re, n)` と `s[re, n] = v` の組の番号が C の `long` か `int` に収まらないときの RangeError を足した（`groupArgErr?`）。
  `s[re, -2**31] = v` は、CRuby が配列の外を読んで落ちることがあるので、対象外にした
- 終わりのない Range にブロックつきの `max(n)`・`min(n)` を呼んだときは、`n` が負でも RangeError にした
- CRuby にない `Rational#pow` を消した

## 信頼する基盤

読む前の書き換えの `FillPass` と `BuiltinKeywordPass` が足す `Rational()`・`Complex()` の定義に、数でない値の例外を足した。
`to_r` などの変換か、`class`・`is_a?`・`method_missing` などをファイルが定義していれば（`define_singleton_method` を含む。`own_conversions?`）、
その値をどう変換するかを決めず、対象外で止める。
`Time` と、`Time` を継承したクラスの値も、対象外で止める（`with_time_subclasses`。確かめているのは `time_class_check.rb`）。
確かめているのは `harness/rational_operands_check.rb`・`fill_check.rb`・`builtin_keyword_check.rb`。
