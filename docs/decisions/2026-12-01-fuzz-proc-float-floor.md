# 2026-12-01 ランダム差分テストに Proc を入れ、Float#floor(n) / ceil(n) を足す（BalasRuby 段階13）

段階12（return、PR #26）までで残った次の候補のうち、「ランダム差分テストでの Proc の生成」と「Float の `floor(n)` / `ceil(n)`」を
まとめて進める。着手は 2026-12-01 に黒曜さんの「マージしたので次お願い」（段階12の PR が挙げた次の候補の最初の2つ）。
`return` はランダム差分テストに段階12で入っている（メソッドの本体の `return (e) if c`）ので、今回は Proc の本体（lambda）の `return` を足した。

## A. ランダム差分テストの Proc（`harness/fuzz_gen.rb`・`harness/fuzz.rb`）

### 作るもの

Proc を作るかどうかは、プログラムの乱数とは別の乱数（シード `seed ^ 0x5eed13`）で決める（約 35%）。Proc を作らないプログラムは
段階12までとまったく同じになる（`fuzz-smoke` の固定シードの中身が変わらない）。`--procs` で全部のプログラムに Proc を作る。

- `q = proc { |r1, r2| 文...; 式 }` / `lambda { ... }`（引数 0〜2 個、値は Integer）。本体は外の Integer の変数への代入・複合代入と `puts`、
  `next (e) if c`、lambda だけ `return (e) if c`、最後に Integer の式。式は外の変数（Float・真偽値の変数を含む）と Proc の引数を使う。
  外の変数は参照でとらえるので、Proc を作った後のトップレベルの代入（ブロックの中の代入・複合代入を含む）も Proc から見え、Proc の中の代入も外から見える
- 呼び出し `q.call(e, ...)`（引数の数は合わせる）。外の変数を書き換えるか `puts` する Proc（「副作用のある Proc」）の呼び出しは、文の直下（代入の右辺か `puts` の引数）にだけ置く。
  ほかの Proc の呼び出しは Integer の式のどこにでも置く（Proc の本体の中を含むので、Proc がほかの Proc をとらえる）
- `&b` を受け取るメソッド `def m(p0, &b)`: 本体の式で `b.call(e)` を使い、再帰は `m(p0 - 1, ..., &b)`。トップレベルから `m(e) { |y| ... }`（ブロックの本体は上の Proc と同じ作り方）と
  `m(e, &q)`（引数1つの Proc）で呼ぶ（どちらも文の直下）。ブロックなしの呼び出しは作らない（`nil.call` は意味論の対象外）
- メソッドの本体の中でも Proc を作って呼ぶ（メソッドの引数と変数をとらえる。Proc の中からメソッドの引数に代入もする）

### プログラム生成器の AST → JSON

`harness/ast.rb` の「Proc にとらえられる変数」の解析（Prism の depth から決める）と同じことを、プログラム生成器の側で
スコープ（トップレベルかメソッドの本体）の JSON ごとに行う（`Fuzz.cellify`）: Proc の本体が参照する外の変数を出てきた順に `captures` にし、
スコープの中のその変数の読み書きをすべて `cvar` / `cassign` にする。プログラム生成器は名前を重ねない（Proc の引数・ブロックの引数は通し番号）ので、
名前だけで決めてよい。Prism で読み直した JSON との一致は毎回確かめている（一致しないと `harness` に分類される）。

### 分類の強化

Proc を含むプログラムは、Spinel の昇格の後処理を当てるため（`hasWhile`。段階8）、Integer があふれると Lean(spinel) が対象外になる（`spinel-out-of-model`）。
これまでは Spinel が `RangeError` なら出力を見ずに既知にしていたので、**`RangeError` までの Spinel の出力が CRuby の出力の先頭と一致する**ことを条件に足した。

### 結果（2026-12-01、Spinel 2026.10.25 / 2814693f6）

`--procs` でシード 201〜203（深さ3、各 300 本）とシード 204（深さ4、200 本）、計 1100 本（全部 Proc を含む）と、ふつうのシード 301 の 300 本
（どちらも縮小なし。最終版のプログラム生成器で流し直したもの）。

| シード | 本数 | 一致 | 既知 | 未分類 |
|---|---|---|---|---|
| 201（`--procs`） | 300 | 241 | 59 | 0 |
| 202（`--procs`） | 300 | 247 | 53 | 0 |
| 203（`--procs`） | 300 | 216 | 83 | 1（`spinel-order-like`） |
| 204（`--procs`、深さ4） | 200 | 152 | 47 | 1（`spinel-order-like`） |
| 301（ふつう） | 300 | 242 | 58 | 0 |

**新しい種類の不一致は出なかった**。既知のものは int64 のあふれ、`spinel-out-of-model`、既知のバグ `blockless-yield-untyped`・`const-divisor-wraps`。
Spinel は Proc を含むプログラムで Integer があふれると、いつも `RangeError` にした（昇格は観測していない）。

未分類の2本（203:175、204:162）は、どちらも既知の引数の評価順のバグ（`reports/2026-11-29-call-argument-evaluation-order.md`）だった。
`m(a, b)` の引数を Spinel は右から評価するので、CRuby・Lean では左の引数の 0 除算（`ZeroDivisionError`）が先に起き、Spinel では右の引数のあふれ（`RangeError`）が先に起きる。
ふつうは分類が「右から評価した場合の Lean(spinel)」と比べて `spinel-order-like` を既知にするが、Proc を含むプログラムではあふれが Lean(spinel) の対象外になるので
その比較ができず、未分類に残る。分類は変えず、このメモに記録だけ残す。

途中の実行では、`semantics-cruby` が2本出たが、実行中に `lake build` で意味論の実行ファイルを置き換えたため（終了ステータス 127）で、
`--replay` でやり直すとどちらも一致した。また、再帰するメソッドの中の Proc がメソッドの引数 `p0` に代入して再帰が止まらなくなる（`SystemStackError`）プログラムを
作っていたので、メソッドの中の Proc は `p0` に代入しないようにした（プログラム生成器の誤りで、`inconclusive` に分類されていた）。

## B. `Float#floor(ndigits)` / `Float#ceil(ndigits)`

CRuby の挙動は CRuby 4.0.4 の `numeric.c`（`rb_float_floor`・`rb_float_ceil`・`rb_int_floor`・`rb_int_ceil`・`float_round_overflow`・`float_round_underflow`）を読み、
実機で確かめた。Spinel は `lib/sp_core.c` の `sp_float_prec_op` と `src/codegen_call_recv.c`（桁数がリテラルかどうかの分かれ道）を読み、固定したバイナリで確かめた。

### 決めたこと（`floatFloorCeilN`・`Eval.lean`、`floatFloorCeilDigits`・`FloatOps.lean`）

1. 桁数が C の `int` に収まらないもの: 対象外（`round(n)` と同じ）
2. 値が 0: `nd > 0` なら値そのもの（`-0.0` を保つ）、それ以外は Integer の 0
3. `nd = 0`: 引数なしの `floor` / `ceil`
4. `nd < 0`: floor / ceil で Integer にしてから、Integer として `10^(-nd)` の倍数に切り捨て / 切り上げる（`intFloorPow10` / `intCeilPow10`。正確な整数の計算）。
   NaN・無限大は FloatDomainError。**Spinel モードでは対象外**（Spinel は `floor(x / 10^k) * 10^k` を倍精度で計算するので、2^53 を超える値で違う値になり、
   `10^400` は無限大になって RangeError。`round(n)` と同じ経路なので `reports/2026-11-30-float-round-negative-digits.md` に追記した）。
   `-nd > 400` も対象外（CRuby の `10 ** k` の計算に頼る桁数は読んでいない）
5. `nd > 0`: `round(n)` と同じ `frexp` の判定のあと
   - `float_round_overflow` なら値そのもの。`float_round_underflow` なら `0.0`。ただし floor は正の値だけ、ceil は負の値だけ（反対の符号の値はそのまま計算に進み、`-0.001.floor(2)` は `-0.01`）
   - `s = 10^nd` として、floor は `mul = floor(x · s)`、`res = (mul + 1) / s` が `x` を超えるなら `mul / s`、超えなければ `res`
     （`x · s` の丸めで1つ下にずれた `mul` を上に直す。`4.35.floor(2)` は、`4.35 * 100.0` が `434.99999999999994` なので補正がなければ `4.34` だが、`4.35`）。
     ceil は `ceil(x · s) / s`（直さない）
   - CRuby は `10^nd` を C の `pow` で求める。`10^nd` が倍精度で正確な `nd ≤ 22` だけを扱い、それより大きい桁数（上の判定に当たらないもの）は**両モードで対象外**。
     実際、`1.0e-300.floor(320)` は CRuby では `10^320` が無限大になって `NaN`、Spinel は値そのもの（`!isfinite(s)` で打ち切る）で違う（どちらも対象外の範囲）
   - NaN・無限大はそのまま（CRuby は `frexp` の指数が 0 として同じ計算をして同じ値になる。Spinel は先に返す）
   - **Spinel も同じ式**（`sp_float_prec_op`）。`round(n)` と違って、桁数がリテラルでも `-0.0` を `0.0` に直さない（`-0.04.ceil(1)` は両方 `-0.0`）。
     桁数がリテラルでない式なら、Spinel は結果を poly にする別の経路だが、正の桁数では同じ関数を呼ぶ（差分テストで両方を作って一致）

### 外したもの

- `Integer#floor(n)` / `Integer#ceil(n)`（必要になったら足す。Spinel は `sp_int_floor` が `10^p` の上限で 0 を返すなど、桁数が大きいと CRuby と違う）、
  `Float#truncate(n)`、`floor(half: ...)`
- 23 以上の桁数（上の 5）、Spinel モードの負の桁数（上の 4）

## 目標プログラムと定理（`FloorCeilExamples.lean`、補題は `FloorCeilLemmas.lean`）

`tests/programs/floor_ceil.rb`: `floor_to(x, n) = x.floor(n)`、`ceil_to(x, n) = x.ceil(n)`、`bracket(x, n) = "#{x.floor(n)} <= #{x} <= #{x.ceil(n)}"`、
金額の切り上げ `total_ceil(price, qty) = (price * qty).ceil(2)`。

- `floatFloorCeilN_pos`: **1 ≦ n ≦ 22 なら、どのモード・どの Float でも `floor(n)` / `ceil(n)` は例外にならず Float を返す**
- `intFloorPow10_spec` / `intCeilPow10_spec`: 負の桁数の切り捨て / 切り上げの結果は `10^k` の倍数で、元の値以下 / 以上、差は `10^k` 未満
- `floatFloor_neg_cruby` / `floatCeil_neg_cruby`: CRuby モードの負の桁数（-400 ≦ n < 0）は、floor / ceil で Integer にしてから上の切り捨て / 切り上げ
- `floor_to_call` / `ceil_to_call`: 値 `v` を返すなら、メソッドも `v` を返し状態を変えない
- `bracket_call`: 1 ≦ n ≦ 22 なら `x.floor(n)` の値 `lo` と `x.ceil(n)` の値 `hi` があって、`"lo <= x <= hi"` を返す
- `total_ceil_call`: `(price * qty.to_f).ceil(2)` の Float を返す（どの Float・Integer でも）
- 具体的な値（`decide +kernel`）: `floor_435`（`4.35.floor(2)` は `4.35`）と `floor_435_naive`（補正がなければ `4.34`）、
  `total_ceil_01_3`（`0.1 * 3` の小数点以下2桁の切り上げは `0.31`）、`ceil_neg_004`（`-0.04.ceil(1)` は `-0.0`）
- `floor_ceil_rb_program`: ファイル全体の出力（両モード）

## 差分テスト

- `harness/float_check.rb`: `floor(n)` / `ceil(n)`（1 ≦ n ≦ 22、境目 k / 10^d とその前後の値、桁数の半分は `(n + 0)` の式）と、23 以上で判定に当たるもの。
  負の桁数の `floor` / `ceil` は CRuby と Lean(cruby) だけで比べる。2026-12-01 にシード 1〜3 で各 11,250 行、全一致
- `harness/fuzz_gen.rb`: Float の式で `(e).floor(n)` / `(e).ceil(n)`（1 ≦ n ≦ 22）を作る
- テストプログラム: `float_floor_ceil_digits.rb`、`float_floor_ceil_domain.rb`、`float_floor_ceil_neg_digits.rb`（known-diff・Spinel モードは対象外）と目標プログラム `floor_ceil.rb`

## 凍結済みの主張への影響

`Correct.lean` は一行も変えていない。評価器が変わったのは、これまで `outOfModel` だった組（Float の `floor` / `ceil` に Integer を1つ渡す形）だけで、
ほかのプログラムの振る舞いは同じ。`DenoteCorrect` / `RunDenoteCorrect` の証明は変更なしで通った。凍結していない補題の主張も変えていない。
