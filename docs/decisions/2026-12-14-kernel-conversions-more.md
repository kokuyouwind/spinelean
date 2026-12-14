# Kernel の変換関数の続き: Float の文字列、exception: false、ユーザーのオブジェクト（2026-12-14）

docs/decisions/2026-12-14-kernel-conversions.md で入れなかったもののうち、Rational・Complex を作らないものを足した。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| 書き方 | 読み方・意味論 | CRuby 4.0.4 |
| --- | --- | --- |
| `Float(s)` | `cstrToDbl`（badcheck）。全体が数でなければ ArgumentError `invalid value for Float(): "…"`、NUL を含むと ArgumentError `string for Float contains null byte` | object.c の `rb_cstr_to_dbl_raise`、missing/dtoa.c の `ruby_strtod` |
| `s.to_f` | `cstrToDbl`（badcheck なし）。読めるところまで読み、先頭が `0x` なら 0.0。NUL で終わる | `rb_str_to_dbl(str, FALSE)` |
| `Integer(x, exception: false)`・`Float(x, exception: false)` | ast.rb が `nil.%conv("Integer?", x)`・`nil.%conv("Float?", x)` に読む。変換できない値・読めない文字列は nil | `rb_convert_to_integer`・`rb_convert_to_float` の `raise_exception` |
| ユーザーのオブジェクトの `Integer(o)` | `to_int`（Integer を返したときだけ。例外は捕まえて先へ）、`to_str`（String なら読む）、`to_i`（ないと TypeError `can't convert C into Integer`、Integer でなければ TypeError `can't convert C to Integer (C#to_i gives X)`）。基数を渡すと `to_str` だけ | `rb_convert_to_integer` |
| `Float(o)` | `to_f`（ないと TypeError、Float でなければ TypeError） | `rb_convert_type_with_id(val, T_FLOAT, "Float", id_to_f)` |
| `String(o)` | `to_str`（nil なら次へ）、`to_s` | `rb_String` |
| `Array(o)` | `to_ary`（nil なら次へ）、`to_a`（nil かなければ `[o]`） | `rb_Array` |

## 文字列から倍精度への読み取り

`ruby_strtod` と、その前後の処理を lean/SpinelSem/FloatParseOps.lean に写した。10進の数は、読んだ数字の並び m と指数 e から
m × 10^e を正しく丸める（既存の `floatLit`。Float のリテラルと同じ）。写すときに分かった CRuby の挙動で、そのまま写したもの:

- 有効数字が 60 桁（`DBL_DIG * 4`）を越えた後ろの小数部の数字は、丸めずに捨てる
- 指数の大きさは 19999 で頭打ち（`0.000…01e30000` のように小数点の後ろに 0 がとても多いと値が変わる）
- 最初の `strtod` が途中で止まった（`_`・後ろの空白・読めない文字がある）ときは、`_` を除いた写しを作って読み直す。
  写しは 60 文字（指数の文字の後は 69 文字）までしか持たないので、`Float("1" * 70 + " ")` は 1.11e59 になる
  （空白のない `Float("1" * 70)` は 1.11e69）
- `"1."`・`".5"`・`"1.e5"` は読める。`"0x1."` も読める（16進の小数点の後ろに何もなくても小数点までは読む）
- `to_f` は先頭が `0x` なら 0.0 だが、符号つきの `"-0x1"` は 16進として読んで -1.0、`"-0x1_0"` は -16.0

16進（`0x1.8p1`）は `ruby_strtod` が数字を倍精度の足し算で積むので、有効なビットが 53 を越えると途中で丸めが入る。53 ビット以内なら
値はちょうどで、`ldexp` の丸めは正しい丸めと同じなので、そのときだけ扱い、越えたら意味論の対象外にした。

写したあと、ランダムな文字列 12000 件（数らしい形・16進・長い数字の並び・`_`・空白・混ぜた文字）で `Float(s)` と `s.to_f` を
CRuby と比べ、16進で 53 ビットを越えるもの（意味論の対象外）を除いて全部一致した。harness/kernel_conv_check.rb が固定のシードで
同じ比べ方を続ける。

## ユーザーのオブジェクトのメソッドを探す

CRuby の変換関数は `respond_to?` でメソッドがあるかを調べてから呼ぶ。意味論のメソッドの表にはメソッドがあるかを問う仕組みが
ないので、`C#to_int` を呼んで `missingMethod`（メソッドの表にない）になったら「ない」とみなす（`convCallO`）。同じ名前の
メソッドがあれば、その本体がこの誤りを出すことはない。Ruby の Object・Kernel・Comparable は変換のメソッドのうち `to_s` だけを
持つので、ユーザーのクラスで表にない `to_int`・`to_str`・`to_i`・`to_f`・`to_ary`・`to_a` は Ruby でもない。`to_s` は Object#to_s
（アドレスを含む）があるので、表になければ意味論の対象外にした。対象はユーザーのクラス（Struct・Data・include Enumerable の
クラスを含む）で、意味論が組み込みのクラスを表すのに使う名前（Set・Enumerator・Regexp・MatchData など）は対象外のまま。

spinelean の Ruby はクラスに `to_int`・`to_str`・`to_ary`・`to_s` を定義させない（`reservedMethodNames`。Ruby が暗黙に呼ぶので）ので、
いま書けるのは `to_i`・`to_f`・`to_a` を定義したクラスだけ。それでも CRuby の手順をそのまま写しておき、ほかの名前はメソッドの表に
ないので「ない」に進む（いつか定義させるようになっても手順は正しい）。

メソッドを順に呼ぶ手順は `convChain`（メソッドの名前と、結果で終わるか進むかを決める関数の並び）にまとめ、評価器と翻訳の一致
（DenoteProof）の `convChain_congr`・`convChain_eventually` を1度だけ証明した。

`to_int` の中の例外は捕まえて先へ進む（`rb_protect`）。出力などの副作用は残る。`exception: false` では `to_i`・`to_f` の
例外・定義がない・型が違うも nil になるが、`to_str` が String でない値を返したときの TypeError は起きる（`rb_check_string_type` は
`rb_protect` の外）。

## exception: false の細かいところ

- `Integer(s, b, exception: false)` で基数が 2〜36 でなければ、ArgumentError `invalid radix` はそのまま起きる
- Spinel モードで int64 に収まらない文字列は nil（Spinel の固定版と同じ）。収まらない Float は、Spinel の固定版が int64 の最小値を
  返すので意味論の対象外

## 入れなかったもの

- 16進で有効なビットが 53 を越える `Float(s)`・`to_f`（上）
- `Integer(o, exception: false)` 以外のキーワード引数、`exception:` に変数を渡す形
- 組み込みのクラスのうち、意味論がフィールドのオブジェクトで表すもの（Set・Enumerator・Regexp・MatchData）を渡す変換
- `rationalize`・`to_r`・`to_c`・`Rational()`・`Complex()`

## Spinel との差

非公開の Artifact「Spinel バグ報告の下書き」の T55（Kernel の変換関数）に足した（tests/programs/kernel_conv_spinel_bugs.rb）:

- `Float("0x1.")`: CRuby は 1.0、Spinel は ArgumentError
- `Integer("", 99, exception: false)`: CRuby は ArgumentError `invalid radix 99`、Spinel は nil
- `Integer(1.0e30, exception: false)`: Spinel は int64 の最小値
- `Array(o)` で `to_a` が nil を返す: CRuby は `[o]`、Spinel は nil
- `Array(o)` で `to_a` が配列でない値を返す: CRuby は TypeError、Spinel はそのまま返す
- `Float(x, exception: true)` を、ほかの型の値を返すブロックと同じメソッドに渡すと、Spinel の生成した C がコンパイルできない

spinelean の Ruby の外の形（クラスに `to_s`・`to_ary` を定義する）でも、`String(o)` で `to_s` が String でない値を返すと CRuby は
TypeError で Spinel は `#<G:0x…>`、`to_ary` が nil を返すと Spinel は nil を返す（CRuby は `to_a` を呼ぶ）。

CRuby の読み直しの写しの長さの癖（`Float("1" * 70 + " ")`）と、符号つきの16進の `to_f` は CRuby に固有の挙動なので下書きにしない。
