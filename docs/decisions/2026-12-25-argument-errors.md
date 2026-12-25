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

`scan` が終わった後の `$~` は、CRuby では、最後に渡したところを探し始めた位置から、書き換えた後の中身で探し直したもの。`harness/ast.rb` は、
終わった後の中身をはじめから探して最後に当たったところを入れる。2つが違う形（ブロックが、当たったところ自身を消したときなど）は、
意味論の対象外で止まる（`scanEndOk`）。

### 足したメソッドの形

- `upcase`・`downcase`・`capitalize`・`swapcase` とその `!`、Symbol の同じメソッドに、`:ascii`・`:turkic`・`:lithuanian`・`:fold`
- `tr`・`tr_s`・`count`・`delete`・`squeeze` の `\-`・`\^`・`\\`
- 文字列のパターンの `sub`・`gsub` の置き換えの `\0`・`\&`・`\\`。固定した Spinel が読まない `` \` ``・`\'`・`\+`・`\k<…>` は対象外
- `Integer#div(Float)`・`Integer#remainder(Float)`・`Integer#ceildiv(Rational)`・`Integer#remainder(Rational)`

### 直した意味論の誤り

- `Rational#pow`（CRuby にない）は NoMethodError。前は対象外だった Rational・Complex・Set にも、CRuby にないメソッドの表を広げた
- メッセージが空の例外の `detailed_message` は、RuntimeError ならば `unhandled exception`、ほかはクラスの名前。前はどれも RuntimeError の文だった
- ブロックなしの `[].find(1, 2)` は対象外。前は引数の数の例外にしていたが、CRuby は Enumerator を返す
- 値を2つ渡す Enumerator の `any?`・`all?`・`none?` のパターンは、2つの値をまとめた配列に当てる（`[1, 2].each_with_index.any?([2, 1])` は true）。
  前は1つめの値だけに当てていた（`Expr.splitYield`）
- `Marshal.load` は、エンコーディングの印のない String をいつも ASCII-8BIT で読む。前は ASCII だけなら UTF-8 の String にしていた
- Bignum と Complex の積は、`Complex(左辺, 0)` にしてから掛ける（`rb_big_mul` は `coerce` を通る）。前は Fixnum と同じ計算をしたので、
  実部が Float で虚部が Integer の Complex を掛けた虚部が Integer のままだった
- `format` の `%f` は、Integer を Float にせずに桁を出す（`fmtFixedInt`）。前は 2^53 を超えると丸まった
- `size` のない受け手（自作の Enumerable、終わりが数でない Range）の `each_slice(n)`・`each_cons(n)` は、n が 2^60 以上なら ArgumentError
  （`array size too big`）、2^30 を超えれば対象外（場所が取れるかが環境で変わる）。Spinel は場所を取らないので値を返す（`enumBufOfE`）
- 正しくない UTF-8 の文字列の `lstrip(set)` は、集合の文字を除いた次の文字が正しくなければ ArgumentError。前は、そこで止まって残りを返していた。
  `rstrip(set)`・`strip(set)` の例外と、`count`・`delete`・`squeeze`・`tr`・`tr_s` の範囲の誤り（`"c-a"`）が先に出ることも、同じところで決める
  （`byteSetErr?`）
- NaN の要素から NaN を探す `index`・`find_index`・`member?` と、Enumerator・Struct・自作の Enumerable の `include?`・`count` は対象外
  （`nanSearchE`）。CRuby の `rb_equal` は、同じオブジェクトなら `==` を呼ばずに等しいとするので、`[Float::NAN].index(Float::NAN)` は 0。
  別の NaN なら nil になり、2つの NaN が同じオブジェクトかは意味論にない。前はいつも等しくないとしていた。配列の `include?`・`count`・`delete`・
  `rindex`・`==` は、前から対象外で止まる
  - NaN に「どのオブジェクトか」を持たせて値を決める案も調べた。新しく一致する Spinel のテストは 5 本だけで、`Eval.lean` に 200〜300 行と補題
    10〜20 ファイルの変更が要る見積もり。NaN を普通の Float に戻す処理を1か所でも忘れると、黙って違う値を出す。別々に作った NaN は CRuby と
    Spinel でも結果が違うので、補題の前提も消えない。このため対象外にした（ユーザーが決定）
- 開いた Integer・Float に足したメソッドをブロックつきで呼ぶ形（`4.walk { }`）は、足したメソッドを呼ぶ。ブロックつきの呼び出しの評価器は、
  数の受け手では組み込みのメソッドしか見ない。CRuby にない名前を NoMethodError にしたので、足したメソッドまで「ない」になっていた。
  評価器は変えず、`harness/ast_block_pass.rb` の `opened_block_call` が、受け手がそのクラスの値のときにクラスのメソッドを直接呼ぶ形に読む。
  書き換えのない String の受け手（前は対象外）も同じに読むので、Spinel のテスト 4 本が新しく一致した
- `Rational#coerce` に数でない値を渡す形は、CRuby と同じ TypeError にする。固定版の Spinel は「メソッドがない」という例外を出すが、数を渡せば
  CRuby と同じ値を返すので、Spinel のバグとして扱い、`rational-operands-check` の Spinel との比較から外した

### each_slice・each_cons の大きい個数の線引き

CRuby の `enum_each_slice`・`enum_each_cons` は、要素を回す前に長さ n の配列の場所を取る。`size` のある受け手は n を要素の数まで縮めるが、
`size` のない受け手は n のまま取るので、結果が n の大きさで3つに分かれる。

| n（`size` のない受け手、CRuby モード） | CRuby | 意味論 |
| --- | --- | --- |
| 2^30 まで | 値を返す（8 GiB まで） | 値を返す |
| 2^30 を超え、2^60 より小さい | 場所が取れれば値、取れなければ NoMemoryError。境目は、メモリの大きさと OS の割り当て方（overcommit）で変わる | 対象外 |
| 2^60 以上 | 配列の長さの上限（`ARY_MAX_SIZE`、2^60 − 1）を超えるので、どの環境でも ArgumentError | ArgumentError |

真ん中の範囲は、同じ CRuby でも環境で答えが違うので、どちらかに決めると別の環境で誤りになる。2^30 は、`ljust` や `1 << n` などの、入れ物を先に作る
ほかの呼び出しと同じ線（docs/trust-boundary.md の「64ビットの境界とメモリの大きさ」）。2^30 以下でもメモリの小さい環境では NoMemoryError に
なりうるが、意味論はメモリが足りることを前提にしている。

### 足した Integer・Array・zip の形

- `Integer#upto`・`downto` の、Integer でない端。Float なら比べながら進み、比べられなければブロックを呼ぶ前に ArgumentError
- `Integer#fdiv` の 2^53 を超える整数。最大公約数で割った分子が Fixnum で、分母が 2^53 より小さいときだけ決める。ほかは CRuby が Bignum の割り算を
  するので対象外
- 数・nil・true・false が混ざった配列の `max`・`min` と、長さ 2 までの `sort`。長さ 3 以上の `sort` の例外は、比べる順が `qsort_r` で決まるので対象外
- ブロックつきの `sort` の、Float を返すブロック
- `Array#zip` の Range と Hash の引数、Hash と Integer の Range の `zip` の Range の引数
- `round`・`floor`・`ceil`・`truncate` の、Float と Rational の桁数（受け手が Integer のとき）と、NaN・無限大の桁数の RangeError

## 確かめ方

- `harness/arg_error_tables.rb`: 表の照合
- `harness/arg_error_check.rb`（`make check` の `arg-error-check`）: 組み込みのメソッドを、引数の数と型を選ばずに呼ぶランダムなプログラムを
  CRuby・Spinel・意味論で比べる
- 1度だけ流した総当たり: 21 個のクラスのメソッドを、14 種類の引数の0〜6個の組で呼び、空の値（`""`・`[]`・`{}`・0 など）を受け手にしたものも含めて
  CRuby と比べた
- `tests/programs/argument_errors.rb`・`scan_changes_receiver.rb`・`exact_builtin_values.rb`・`bignum_times_complex.rb`・`slice_buffer_too_big.rb`

## 読まないもの

- `split(x)` の x が実行時に nil になる形、バイト列の文字列の `split`・`sub`
- Bignum どうしの `fdiv`、`max(n)`・`min(n)` の混ざった配列、`zip` の Enumerator と自作のオブジェクト、Integer などへの `dig`
- `format` の `%f` に渡す Rational（Spinel は Float にするので、桁が違うことがある）
- `lines`・`join`・`clamp`・`Range#last`・`Proc#curry`・`unicode_normalize` の、受け手やほかの引数の値で決まる例外
- `"abc".count(1) { … }` のように、使わないブロックを渡した呼び出しの、引数の型の例外
- `to_set` に引数とブロックを渡す形、`deconstruct_keys(nil) { … }`（`harness/ast.rb` が断る）
