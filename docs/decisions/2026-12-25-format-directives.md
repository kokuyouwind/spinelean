# 意味論の `format` が持たない書式と値を読む（2026-12-25）

## 決めたこと

意味論の `format`（`lean/SpinelSem/FormatOps.lean`）は、`%d`・`%x`・`%f`・`%s` などの基本の形だけを持つ。ほかの書式や値を使う
`format`・`sprintf`・`printf`・`String#%` を、spinelean の Ruby で書いた関数（`harness/library_sources/format.rb`、CRuby 4.0.4 の
sprintf.c の順のとおり）の呼び出しに書き換える。`Eval.lean` と定理の主張は変えない。

| 元の形 | 書き換えた形 |
| --- | --- |
| `format("%-5c\|%.3g", c, x)` | `__sr_format("%-5c\|%.3g", [c, x])` |
| `printf("%#x\n", n)` | `print(__sr_format("%#x\n", [n]))` |
| `f % x` | f が String なら `__sr_format(f, x が配列なら x、ほかは [x])`、ほかの値なら元の `f % x` |

読めるようになる書式と値:

- `%e`・`%E`・`%g`・`%G`・`%a`・`%A`・`%c`・`%p`、`#` のフラグ、負の数の2の補数の `%x`・`%o`・`%b`
- `%1$s`・`%<a>d`・`%{a}`・`%*d`・`%.*f`
- 無限大と NaN、Rational の `%f`（分子と分母の整数だけで計算する）、文字列から数への変換、オブジェクトの `%s`
- 書式の誤りと引数の過不足の例外の文

`%e`・`%f`・`%g` の10進の桁は、Float の仮数と指数から整数だけで作り、ちょうど半分のときは偶数に丸める。

意味論がそのまま読む書式と値だけの呼び出しは書き換えない（生成物が変わらない）。書式が動くまで決まらないときは、ファイルに書いた
文字列のどれかが持たない書式のときだけ書き換える。`%x`・`%o`・`%b` に渡す値の符号が文面からわからないときは、ファイルの変数や配列に
負の整数を書いてあるときだけ書き換える（前からある仕様の証明が、意味論の `format` の補題を使うため）。前からあった、オブジェクトを渡す `format` の書き換え（`source_rewrite_value_ops.rb`）は、
この段に置き換えて消した。

## 対象外で止めるもの

幅か精度が 100000 を超える形、オブジェクトの `%d`（`to_int`）、バイト列の書式の `%c` に 128 以上の整数、分母が 2**59 を超える Rational の `%f`、
非正規化数の一部。

## 書き換えないもの

- `to_ary`・`to_str`・`to_hash`・`coerce` を定義したファイル（前の3つは、書いてあるだけでも）、`$VERBOSE`・`$DEBUG` に代入するファイル
- `rescue => e` の `e.key`・`e.receiver` を読むファイル（足りない名前の `KeyError` がそれを持たない）
- `format(f, **h)`、`format(...)`

## 見つけた誤り

意味論の `format("%f", 9007199254740993)` は 9007199254740992.0 になる。2**53 を超える整数を先に Float にするためで、CRuby と Spinel は
整数のまま計算する。値の誤りなので、`Eval.lean` を変える次のまとめで直す。

## 効果

main（dd9f407d）に、先に作った書き換え（docs/decisions/2026-12-25-splat-and-super.md）を載せた木と比べた。
読み方が変わった Spinel のテストは 112 本（Marshal と pack の変更に当たるものを除く）で、CRuby と一致するものが 52 本から 87 本になった。
違う出力と、一致でなくなったものはない。`format_float_ruby_dtoa_rounding.rb` は、桁の計算が多くて時間切れになる。

## 確かめ方

- `harness/format_directives_check.rb`（`make format-directives-check`）: 関数と CRuby の `format` を、ランダムな書式と値で直接比べる
  （1回 40,000 組。作る途中では 300,000 組を3つの種で比べた）。プログラムにして CRuby と意味論も比べる
- `tests/programs/format_directives.rb`
- `lean/SpinelSem/Specs/MeterReport.lean`: `%#06x` を使うプログラムの全体の出力と、表示する値の範囲の仕様
