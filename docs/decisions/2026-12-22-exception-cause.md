# 例外の `cause`・`$!`・引数のない `raise` と、`x.class` の値（2026-12-22）

docs/coverage/features.md の Exception の「未」（`cause`・`full_message`・`backtrace`・`backtrace_locations`）のうち、決まった値になるものを
意味論に入れた。合わせて、Spinel が動くのに `harness/ast.rb` が読めなかった `$!`・引数のない `raise`・`raise ..., cause: x` を読むようにした。

## 足したもの

| 書き方 | 意味論 |
| --- | --- |
| `e.cause` | `raise` したときの `$!`。`cause:` を書けばその値（例外か nil。ほかは TypeError） |
| `$!` | いま扱っている例外。なければ nil |
| 引数のない `raise` | `$!` をもう一度起こす。`$!` が nil なら、メッセージが空の RuntimeError |
| `raise C, m, cause: x`・`raise C.new(m), cause: x`・`raise "m", cause: x` | cause を指定する |
| `backtrace`・`backtrace_locations` | まだ `raise` していない例外なら nil。`raise` した例外のものは対象外 |
| `x.class` | クラスの値。`p`・`puts`・式展開・`name`・`to_s`・`inspect`・`==`・`eql?` が使える（以前は式展開の中だけ、名前の String に読んでいた） |

## 例外が cause を運ぶ方法

例外の値 `Value.exc c m r` の形は変えない（変えると、例外を起こす全部の式と補題に響く）。3つ目の `r` は `StopIteration` の `result` を
置くところで、ここに印 `excMark cause raised result` を入れる。印のない例外の `cause`・`backtrace` は対象外なので、印をつけ忘れた
道があっても、誤った値にはならず対象外になる。

## `$!` の読み方

`$!` は評価器の状態に足さず、`harness/ast.rb` が読み替える。読み方は2通りある。

- **節の変数で済むとき**: `$!` と引数のない `raise` が rescue の節に直接書いてあれば、その節が捕まえた例外なので、節の変数に読む。
  トップレベルで、どの節の中でもなければ nil。このときは余分な文を足さない
- **グローバル変数に持つとき**: `cause`・`backtrace` を呼ぶか、メソッド・ブロック・ensure の中に `$!`・引数のない `raise` があるとき。
  プログラム全体で `$!` を隠れた定数 `$!`（要素が1つの配列）に持ち、rescue の節に入るときに例外と印を入れ、正常に、または
  `break`・`next`・`return`・`throw`・`retry` で抜けるときに元へ戻す。例外で抜けるときは戻さないので、外側で捕まえたところの `$!` が
  `raise` したときの `$!` になる。組み込みのメソッドが起こす例外の `cause` も同じ仕組みで決まる。`loop` は StopIteration を受けたら戻す

評価器の状態に `$!` を足す案は採らなかった。状態の形が変わり、状態を書き下した補題のほとんどを直すことになるため。読み替えは
信頼する基盤なので、`harness/exc_cause_check.rb` が rescue・ensure・`throw`・`loop`・メソッド・ブロックを組み合わせたランダムな
プログラムで CRuby・Spinel・意味論を比べる（`make check` の `exc-cause-check`）。

## 入れなかったもの

- `raise` した例外の `backtrace`・`backtrace_locations` と `full_message`: ファイル名・行番号・呼び出しの並びで決まり、置き場所によって
  出力が変わる。Spinel の `full_message` は CRuby と違う出力でもある
- `set_backtrace`: 上と同じ理由
- `raise e, cause: x`（e は例外のオブジェクト）、`$!` があるときに前に作った例外のオブジェクトを `raise` する形: CRuby では同じ
  オブジェクトを指すほかの変数から見た `cause` も変わる。意味論は例外のオブジェクトの同一性を持たない。捕まえておいた例外も、
  `cause` が nil なら同じ理由で対象外。例外はいま扱っている `$!` そのものの `raise`（`raise $!` と、`rescue => e` の節に直接
  書いた `raise e`）で、これは `cause` が変わらない
- `cause` などを使うプログラムで、proc の `break`・`return` が ensure のある begin の本体を通り抜ける形: ensure の節の中の `$!` が、
  受け止める呼び出しが残っているかどうかで変わる。rescue の節の中からの `return` は読む
- Enumerator の `class`: CRuby では `Enumerator::Lazy` などのこともあり、意味論は区別しない
- クラスの名前を書いた定数（`e.class == TypeError`）: これまでどおり値として読まない
- `UncaughtThrowError` どうしの `==`: CRuby は書式を入れる前のメッセージを比べる。以前は誤って false を返すことがあった

## 直した意味論の誤り

数でない値との演算・比較のメッセージが、`nil`・`true`・`false`・Float をクラス名で書いていた（`nil can't be coerced into Float` が
`NilClass can't be ...` になる）。`cmpRepr` に揃えた。

## Spinel との差

非公開の Artifact「Spinel バグ報告の下書き」に3件足した（束 T72）。

- rescue の節を `throw`・`loop` の中の `raise StopIteration`・ensure の `return` で抜けると `$!` が残り、次の例外の `cause` にもなる
  （tests/programs/exception_errinfo_spinel_bugs.rb）
- クラスの合わない rescue の節を通り抜けた例外の `cause` が nil になる（tests/programs/exception_unmatched_cause_spinel_bugs.rb）
- `loop` の中の ensure の節で `raise ..., cause: nil` をした例外の `cause` に、元の例外が入る
  （tests/programs/exception_loop_cause_nil_spinel_bugs.rb）
