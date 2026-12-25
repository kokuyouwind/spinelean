# 引数の数や型が合わない呼び出しの例外と、受け手を書き換える scan（2026-12-25）

## 決めたこと

組み込みのメソッドに、数や型の合わない引数を渡したときの ArgumentError・TypeError を、意味論の値にする。前は、個別に写したもの以外は
意味論の対象外で止まっていた。あわせて、String の残り（受け手を書き換える `scan`、大文字・小文字の指定、`tr` の逆斜線）と、
Integer の `div`・`remainder`・`ceildiv` に Float や Rational を渡す形を足す。

### 例外の表

CRuby の例外の文は、メソッドごとに C のコードの中で決まる。手で写すと数が多く、写し間違いに気づきにくいので、固定した CRuby に聞いて表を作る
（`harness/arg_error_tables.rb` → `lean/SpinelSem/ArgErrorData.lean`。`make check` の `arg-error-tables` が作り直して照合する）。18 個のクラスの
メソッド 1247 個について、次の2つを測る。

- 引数の数: 0〜6 個で呼び、`wrong number of arguments (given n, expected X)` の X と、通る個数の範囲。ブロックがあると変わるものは別の表
- 引数の型: 1〜3 個の引数を 17 種類の値の総当たりで渡し、「位置 p の引数がクラス C なら、ほかの引数と受け手が何でも、必ず同じ形の例外になる」という
  規則を順に見つける。見つけた順が、CRuby が引数を調べる順になる

受け手やほかの引数の値で答えが変わるものは、表に載せない（例: `"".delete(1)` は空の文字列なので例外にならない）。自作のクラスの値は
`to_str` などを持ちうるので、表の対象にしない。

### 表を使う場所

表は、意味論がこれまで対象外で止まっていた場所（`argMiss`・`argErrE`・`coreMissE`・`arityError`）だけで引く。前に値を出していた呼び出しは
表を通らないので、答えは変わらない。

次のものは、表に答えがあっても対象外のままにする。

- 書き換えのない値の文字列に、書き換えるメソッドを型の合わない引数で呼ぶ形（`"a" << 1.5`）。Spinel は文字列リテラルを凍結するので、先に FrozenError に
  なる。引数の数の例外は両方で先に出るので決める
- ブロックなしで Enumerator を返すメソッド（`Hash#reverse_each`・`Array#find` など）に、多すぎる引数を渡す形。CRuby は引数を調べずに Enumerator を返す

### 受け手を書き換える scan

CRuby の `String#scan` は、ブロックを呼んだ後に、受け手の長さか中身の置き場所が変わっていれば `string modified` の RuntimeError にし、
どちらも同じなら、いまの中身を続きの位置から探す（`str_mod_check`・`rb_str_scan`）。

置き場所は意味論にない。CRuby で測ると、ASCII だけの 14 バイトまでの文字列では、作り方（リテラル・`dup`・`+`・`*` など）と、長さを変えない
書き換え方のどの組でも、置き場所は変わらなかった。15 バイトからは変わる組がある。そこで次のとおり決める。

| ブロックの後の受け手 | 意味論 |
| --- | --- |
| 長さが変わった | RuntimeError |
| 長さが同じで、ASCII だけの 14 バイトまで | いまの中身で続ける |
| 長さが同じで、ほかの文字列 | 意味論の対象外 |

### 足したメソッドの形

- `upcase`・`downcase`・`capitalize`・`swapcase` とその `!`、Symbol の同じメソッドに、`:ascii`・`:turkic`・`:lithuanian`・`:fold`
- `tr`・`tr_s`・`count`・`delete`・`squeeze` の `\-`・`\^`・`\\`
- 文字列のパターンの `sub`・`gsub` の置き換えの `\0`・`\&`・`\\`。固定した Spinel が読まない `` \` ``・`\'`・`\+`・`\k<…>` は対象外
- `Integer#div(Float)`・`Integer#remainder(Float)`・`Integer#ceildiv(Rational)`・`Integer#remainder(Rational)`

### 直した意味論の誤り

- `Rational#pow`（CRuby にない）は NoMethodError。前は対象外だった Rational・Complex・Set にも、CRuby にないメソッドの表を広げた
- メッセージが空の例外の `detailed_message` は、RuntimeError ならば `unhandled exception`、ほかはクラスの名前。前はどれも RuntimeError の文だった
- ブロックなしの `[].find(1, 2)` は対象外。前は引数の数の例外にしていたが、CRuby は Enumerator を返す

## 確かめ方

- `harness/arg_error_tables.rb`: 表の照合
- `harness/arg_error_check.rb`（`make check` の `arg-error-check`）: 組み込みのメソッドを、引数の数と型を選ばずに呼ぶランダムなプログラムを
  CRuby・Spinel・意味論で比べる
- 1度だけ流した総当たり: 21 個のクラスのメソッドを、14 種類の引数の0〜6個の組で呼び、空の値（`""`・`[]`・`{}`・0 など）を受け手にしたものも含めて
  CRuby と比べた
- `tests/programs/argument_errors.rb`・`scan_changes_receiver.rb`

## 読まないもの

- `split(x)` の x が実行時に nil になる形、バイト列の文字列の `split`・`sub`
- `lines`・`join`・`clamp`・`Range#last`・`Proc#curry`・`unicode_normalize` の、受け手やほかの引数の値で決まる例外
- `"abc".count(1) { … }` のように、使わないブロックを渡した呼び出しの、引数の型の例外
- `to_set` に引数とブロックを渡す形、`deconstruct_keys(nil) { … }`（`harness/ast.rb` が断る）
