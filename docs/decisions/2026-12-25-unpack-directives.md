# 意味論の `unpack` が持たない書式と値を読む（2026-12-25）

## 決めたこと

意味論の `String#unpack`・`unpack1` は、整数の書式と、ASCII だけの文字列を扱う。ほかの呼び出しを、spinelean の Ruby で書いた関数
（`harness/library_sources/pack.rb` の `__sr_unpack_all`、CRuby 4.0.4 の pack.c の順のとおり）に書き換える
（docs/decisions/2026-12-24-array-pack.md の続き）。`Eval.lean` と定理の主張は変えない。

- ASCII でないバイトを取り出す `a`・`A`・`Z`・`m`・`M`・`u`・`b`・`h`、2**63 以上になる整数、Float の書式、`w`（BER）と `U`
- `unpack(f, offset: i)`、書式を変数で渡す形、受け手が String とわからない形（動かすときに確かめる）
- 知らない書式・修飾子・位置の外の例外の文

整数だけの書式がリテラルなら、前と同じに意味論がそのまま読む。文字列の書式がリテラルのときは、受け手が ASCII だけなら意味論の unpack を、
ほかなら足した関数を、動かすときに選ぶ。

`pack` も3つ広げた: 2**63 以上の Float を整数の書式に渡す形、4バイトの NaN、使わないブロックを渡す形。配列でない受け手は NoMethodError にする。

## 対象外で止めるもの

- `p`・`P`（番地）、8バイトの NaN の pack（符号が決まらない）、100 万を超える数、ASCII だけの `buffer:` に ASCII でないバイトを足す形
- `to_str`・`to_int`・`to_f`・`method_missing` などを定義したファイルで、変換が要る値
- `unpack("M")` が途中でやめたときの残りに ASCII でないバイトがある形（CRuby は、ASCII だけという誤った印をつける）

## 効果

main（dd9f407d）に、先に作った書き換え（docs/decisions/2026-12-25-splat-and-super.md）を載せた木と比べた。
`pack`・`unpack` を使う 104 本で、CRuby と一致するものが 46 本から 57 本になった。違う出力と、一致でなくなったものはない。

## 確かめ方

- `harness/pack_check.rb`（`make pack-check`）を unpack の全部の書式と `offset:` に広げた。作る途中では、240,000 組を比べて違いなし
- `tests/programs/unpack_directives.rb`
