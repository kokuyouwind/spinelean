# 段階49: print と format・sprintf・printf・String#%（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階48 の「次の候補」のうち、ふつうの Ruby の
プログラムでよく使い（段階33 の調査で、機能を足さないと書けない最後の1本が `format`）、Enumerator のような大きな仕組みを要らない
`print` と `format` を入れる。`chunk_while` の一般の仕様・Enumerator・`chunk`・Integer と Float がまざった `min`・`max`・`Array#each` の `EachStops` は次に回す。

手順は CRuby 4.0.4（sprintf.c の `rb_str_format` と、`%f` の数字を作る `BSD__dtoa`）と Spinel（固定したタグの `lib/sp_poly_cold.c`・`lib/sp_core.c`）の
実行で確かめ、CRuby と Spinel が同じ出力を出す範囲を入れた（ランダムな差分テストでは食い違いは見つからなかった）。

## 入れたもの

- `Syntax.lean`: `Expr.printOut`（`print(a, ...)`）。`DenoteProof.lean` に `printOut` の場合（`eval_printOut`・`denote_printOut` と3つの帰納法の場合）を足した
- `Eval.lean`:
  - **状態の `out` を「行の列」から「書き出した文字列の列」に変えた**。`print` は改行を書かないので、行の列では表せない。`St.stdout` は `out` を
    （逆順を戻して）つなげるだけになり、`putsO`・`pO` は1行ごとに改行つきの文字列を書く。`puts` の行の決め方（`Value.putsLine`・`putsLinesTop?`）は変えていない
  - `printO`: それぞれの `to_s`（式展開と同じ。配列と Hash は `inspect`、値オブジェクトなどは意味論の対象外）を改行なしで書き、nil を返す
  - `formatE`（と `fmtIntArg`・`fmtFloatArg`・`fmtOne`・`fmtPieces`）: 書式に引数を左から当てはめる。足りなければ ArgumentError（`too few arguments`）、
    余った引数は使わない（CRuby は `$DEBUG` のときだけ例外）。`%d` には Integer と Float（0 の方へ切り捨て）、`%f` には Float と Integer、
    `%s` にはオブジェクトでない値の `to_s`。nil を数の指示子に渡すと TypeError
  - `evalSend` の `.str s, "%format"`（`builtinMethodNames "String"` にも足した）と、`strBinOp` の `.mod`（`fmt % v`。`v` がオブジェクトなら意味論の対象外）
- `FormatOps.lean`: 書式の読み方（`parseFmt`）、欄の並べ方（`padField`）、整数（`fmtInt`）・`%f`（`fmtFixed`）・`%s`（`fmtStr`）
- `harness/ast.rb`: レシーバなしの `print(...)`・`format(...)`・`sprintf(...)`・`printf(...)` と、文字列のリテラル `% 配列のリテラル`（下記）
- `harness/format_check.rb`（`make format-check`）: ランダムな書式と値の CRuby・Spinel・意味論の差分テスト
- 定理（`FormatLemmas.lean`）: `printM_run`・`printM_stdout`・`puts_stdout`・`St.stdout_append`、`formatE_one`・`fmtInt_nonneg`・`fmtInt_d_plain`
  （フラグのない `%d` は `Integer#to_s`）・`padField_length`・`fmtStr_length`・`fixedDigits_frac_length`
- 定理の対象: `tests/programs/format_print.rb`（`Specs/FormatPrint.lean`。全体の出力の定理と、`hex(n)` の仕様 `hex_call`）

## 決めたこと

- **`%f` の数字は CRuby の `BSD__dtoa`（モード3）の手順をそのまま写す**。C の printf は倍精度の値そのものを丸める（`2.675` は 2.67499999999999982… なので
  `%.2f` は 2.67）が、CRuby は桁が 14 以下なら倍精度の計算で数字を作る近道に入り、最後の余りが 1/2 から誤差の幅 `eps` の中なら「ちょうど半分」とみなして
  偶数に寄せる（2.68）。Spinel も同じ手順を写している（`sp_float_round_ruby`）。意味論では近道の倍精度の計算（`k` の見積もり、`tens`・`bigtens` での拡大縮小、
  `eps` の指数を 52 下げる操作、1 桁ずつの `(long)d`）を `Float.Model` の演算でそのまま書いた（`dtoaQuick`）。近道に入らないとき（桁が 15 以上・0 以下）と
  非正規化数は、値そのものを正確に丸める（ちょうど半分なら偶数）。非正規化数を 300 桁以上で出すもの（CRuby が近道に入りうる）は意味論の対象外
- **`format(fmt, a, ...)` は `fmt.%format(a, ...)` に読む**（`%` を含む名前は Ruby では定義できない内部の名前）。評価の順（`fmt`、`a`、…）は同じ。
  `printf(fmt, ...)` は `print(fmt.%format(...))`（値はどちらも nil）。同じ名前のメソッドをファイルの中で定義していれば、Ruby と同じくそちらを呼ぶ
  （トップレベルの `def` は Object の private メソッドで、Kernel より先に見つかる）。引数のない `print`（`$_` を出す）・`format`・`printf` は読まない
- **`"..." % [a, b]`（左辺が文字列のリテラル、右辺が配列のリテラル）は `"...".%format(a, b)` に読む**。配列を作らないことだけが違い、配列の割り当ては
  観測できない。左辺がリテラルでなければ（`s % x`）二項演算のままで、`x` が配列ならヒープを読む必要があるので意味論の対象外（純粋な `evalBinOp` はヒープを見ない）。
  値を1つ渡す `s % x`（`x` が配列でない）は読む
- **書式の指示子は、CRuby と Spinel が同じ出力を出し、意味論で手順を書き切れるものに絞る**: `%d`・`%i`・`%u`・`%x`・`%X`・`%o`・`%b`・`%f`・`%s`・`%%`、
  フラグ `-`・`0`・`+`・空白、数字の幅と精度。精度 0 で 0 を出すと数字を書かない（`%.0d` の 0 は空）。負の数を符号のフラグなしで `%x`・`%o`・`%b` に出す形
  （CRuby は `..f01` のような2の補数の表記）、`%e`・`%g`（`%f` と同じ近道に加えて指数表記の切り替えがある）、`%c`・`%p`・`#`・`*`・`%<name>`・`%{name}`・`1$` は
  意味論の対象外。`%d` に文字列（CRuby は `Integer("12")` と同じ読み方）と `%f` に文字列も対象外
- `out` の形を変えたので、凍結していない補題のうち `out` を述べるもの（`putsO_of_noObj`・`puts_run`・`pM_run` など、`trust-boundary.md` に一覧）は
  同じ出力を新しい形で書き直した。前提は足していないので、弱める変更ではない。`Correct.lean` の主張と凍結した `DenoteCorrect`・`RunDenoteCorrect` は変えていない

## Spinel との差

見つからなかった（ランダムな差分テストのシード 1〜26、4 万行以上）。

## 次の候補

`chunk_while` の一般の仕様、Enumerator（`each_slice(2).to_a`・`each_with_index.map` など）、`chunk`、Integer と Float がまざった配列の `min`・`max`、
`Array#each` の `EachStops`、`%e`・`%g`、`Integer#to_s(base)`、左辺がリテラルでない `s % [a, b]`、`*` の多重代入・`A::B`。
