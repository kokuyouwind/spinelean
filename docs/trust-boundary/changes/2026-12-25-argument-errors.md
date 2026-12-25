# 引数の数や型が合わない呼び出しの例外と、受け手を書き換える scan（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-argument-errors.md](../../decisions/2026-12-25-argument-errors.md)。

## 補題と定理

`lean/SpinelSem/ArgErrorLemmas.lean`:

- `argErr?_exc`: 引数の表を引いた答えは、いつも Ruby の例外（`Error.exc`）
- `argMiss_cases`: `argMiss` は、Ruby の例外か、渡した理由の意味論の対象外

`lean/SpinelSem/DenoteProof.lean`: `scanLiveO`・`refScanO`・`strRelockBlk` の `_congr` と `_eventually`（`denote_correct` が使う）。
`intToO`（`Integer#upto`・`downto` の Integer でない端）の `_congr` と `_eventually` も同じ。

`lean/SpinelSem/RangeSliceConsEnumrLemmas.lean`: `denote_rangeBuf`（Integer の Range の `each_slice`・`each_cons` は、個数の上限の検査をしても
本体の値が変わらない）と `rangeBuf_hasProcRet`。

仕様（`lean/SpinelSem/Specs/`）:

- `ArgumentErrors.letters_in_other`: `text.count(set)` を TypeError の rescue で包んだメソッドは、`set` が数・nil・true・false・Symbol・Range なら、
  どの `text` でも 0 を返し、状態を変えない
- `ArgumentErrors.letters_in_text`: `set` が String（逆斜線がなく、書き方が正しいもの）なら、`text` の中の `set` に入る文字の数を返す
- `ArgumentErrors.program_output`・`ScanChangesReceiver.program_output`: テストプログラムの全体の出力

## 主張の変更

仕様に使う定理と補題は、主張も前提もそのままで、証明だけを直した。

組み込みの本体を名指しする補題 `builtinEnumTarget_rangeEachConsB` は、本体の名前を `arrEachConsBody` から `rangeEachConsBody` に変えた。Range の本体に
個数の検査を足して、配列の本体と違う式になったため。前提は足していない。`range_each_cons_stopsGEF` などの、これを使う補題の主張は同じ。

## 意味論の範囲

- 組み込みのメソッドの引数の数と型が合わないときの ArgumentError・TypeError を、表 `ArgErrorData.lean` で決める。前に意味論の対象外で
  止まっていた場所だけで引く
- `String#scan` のブロックが受け手を書き換える形。長さが変われば RuntimeError、同じ長さなら ASCII だけの 14 バイトまでの文字列で続ける
- 大文字・小文字の指定（`:ascii` など）、`tr` などの逆斜線、文字列のパターンの置き換えの逆斜線、`Integer#div`・`remainder`・`ceildiv` の
  Float と Rational の相手
- `Integer#upto`・`downto` の Integer でない端、`Integer#fdiv` の 2^53 を超える整数、数と nil・true・false が混ざった配列の `max`・`min`・`sort`、
  Float を返す `sort` のブロック、`zip` の Range と Hash、Integer でない桁数の丸め
- 前に値を出していた形の誤りを直した
  - `Hash#reverse_each`・`Set#reverse_each`・`[].find(1, 2)` に、ブロックなしで多すぎる引数を渡す形を対象外にした。前は ArgumentError にしていたが、
    CRuby は Enumerator を返す
  - 最後の引数が Symbol のキーだけの Hash の Enumerator の `inspect` を対象外にした。CRuby はキーワード引数の形で書く
  - RuntimeError でない例外の、空の文の `detailed_message` を、`unhandled exception` からクラスの名前に直した
  - 値を2つ渡す Enumerator の `any?`・`all?`・`none?` のパターンを、2つの値をまとめた配列に当てる
  - `Marshal.load` が、ASCII だけの ASCII-8BIT の String を ASCII-8BIT で読む
  - Bignum と Complex の積の虚部、`format` の `%f` に渡した 2^53 を超える整数の桁
  - `size` のない受け手の `each_slice`・`each_cons` の、2^30 を超える個数
  - ブロックつきとブロックなしで違う、引数の数の例外の文（`inject` の `expected 0..2` と `expected 1..2` など）を分けた

## 信頼する基盤

- `lean/SpinelSem/ArgErrorData.lean`: 固定した CRuby から作った、引数の数と型の表。`make check` の `arg-error-tables` が作り直して照合する。
  表の規則は 17 種類の値の総当たりで見つけたもので、すべての値で成り立つことの証明ではない。`harness/arg_error_check.rb` のランダムな差分テストが
  支える
- `scan` が 14 バイトまでの ASCII の文字列で `string modified` にならないこと。CRuby で、文字列の作り方と書き換え方を総当たりして確かめた
- `harness/ast.rb`: `Array.new([1, 2])` のように配列リテラルを1つ渡す形を、そのリテラルとして読む。`deconstruct_keys` にブロックを渡す形と、
  `to_set` に引数とブロックを渡す形は読まない
