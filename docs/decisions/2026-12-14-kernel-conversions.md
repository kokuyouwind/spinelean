# Kernel の変換関数と nil の to_a・to_h・nil?（2026-12-14）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md で対応率が低かった NilClass（56.2%）と Kernel（43.8%）の残りのうち、Rational・Complex を作らないものを足した。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| 書き方 | 読み方・意味論 | CRuby 4.0.4 |
| --- | --- | --- |
| `x.nil?` | ast.rb が `x.is_a?(NilClass)` に読む。ファイルのどのクラスも `nil?` を定義していないときだけ | `rb_false`・`rb_true` |
| `nil.to_a`・`nil.to_h` | 新しい空の配列・Hash | `nil_to_a`・`nil_to_h` |
| `Integer(x)`・`Integer(s, base)` | ast.rb が `nil.%conv("Integer", x, …)` に読む。Integer は自分、Float は `to_i`（NaN・無限大は FloatDomainError）、String は厳しい読み取り（`strictInum`）。nil・true・false・Symbol・Array・Hash・Range・Proc・組み込みの例外は TypeError（`can't convert C into Integer`）。base を渡して x が String でなければ ArgumentError | `rb_convert_to_integer`・bignum.c の `rb_int_parse_cstr` |
| `Float(x)` | Integer は `to_f`、Float は自分、ほかは `Integer` と同じ TypeError | `rb_convert_to_float` |
| `String(x)` | 書き換えできる String は自分（同じオブジェクト）。ほかは式展開と同じ `to_s` | `rb_String` |
| `Array(x)` | nil は `[]`、配列は自分、Hash と Integer の Range は `to_a`、`to_a` を持たない組み込みの値は `[x]` | `rb_Array` |
| `Symbol#intern` | 自分（`to_sym` と同じ） | `sym_to_sym` |

`Integer(s)` の文字列の読み取りは `String#to_i`（`parseInum`。読めないところで止まる）と違い、全体が数でなければ ArgumentError に
なる。`rb_int_parse_cstr` の手順（先頭の空白、符号、接頭辞 `0x`・`0b`・`0o`・`0d`・`0`、基数の検査、先頭の `0` と `_` の読み飛ばし、
数字の間の1つずつの `_`、後ろの空白）を lean/SpinelSem/KernelConvOps.lean に写した。どの手順の後ろにも文字がなければ読めない
（`"+"`・`"0x"`）。基数が 2〜36 でなければ `invalid radix n` で、これは接頭辞を読んだ後に調べる（`Integer("+", 1)` は
`invalid value`、`Integer("", 1)` は `invalid radix 1`）。写すときに、ランダムな文字列 4000 件（基数も負・0・範囲外を混ぜた）で
CRuby と一致することを確かめた。harness/kernel_conv_check.rb（`make check` の kernel-conv-check）が固定のシードで同じ比べ方を続ける。

`Integer`・`Float`・`String`・`Array` を `nil` を受け手にした内部のメソッドにしたのは、`nil.%exc_new` と同じ理由（Ruby の
プログラムからは書けない名前で、受け手の型でメソッドを選ぶ評価器の仕組みに乗る）。大文字で始まる名前は spinelean の Ruby で
メソッドとして定義できないので、ユーザーの定義と取り違えない。`Array(x)` の Hash・Range は、それぞれの `to_a` と同じ本体の表の
メソッドを呼ぶ（`dispatchO` の nil の場合が `inv` を呼ぶ）。

## 入れなかったもの

- `Float(s)` の文字列: 10進の文字列から倍精度への正しい丸めがまだ意味論にない（`String#to_f` も同じ理由で対象外）
- `Integer(x, exception: false)`: キーワード引数はまだ読まない
- NUL を含む文字列の `Integer(s)`: CRuby は `_` を含むかどうかで NUL を終わりとみなすかが変わる（`"9_1\0 x"` は読め、`"91\0"` は読めない）
- ユーザーのクラスのオブジェクトを渡す形: `to_i`・`to_s`・`to_a` を定義できるので対象外
- `Array(x)` の Float の Range・端のない Range、Struct・Enumerator・MatchData（`to_a` を持つ）: 対象外
- `rationalize`・`to_r`・`to_c`・`Rational()`・`Complex()`: Rational・Complex が意味論にない
- `nil?` を定義したクラスがあるファイルの `x.nil?`: これまでどおり、ふつうのメソッドの呼び出し（組み込みの値への `nil?` は対象外）

## Spinel との差

- 読めない文字列の ArgumentError のメッセージ: CRuby は文字列を inspect して埋める（`"1\t2"`）が、Spinel はそのまま埋める（タブがそのまま出る）
- `Integer("+", 1)`: CRuby は符号の後ろに何もないので `invalid value`、Spinel は `invalid radix 1`

非公開の Artifact「Spinel バグ報告の下書き」に足した（tests/programs/kernel_conv_spinel_bugs.rb）。
