# `initialize` の中の self と、読めても動かない組み込みのメソッドを補う（2026-12-24）

[意味論の対象外で止まる形を減らす](2026-12-24-out-of-model.md)の続き。残った 1,944 本のうち、`Eval.lean` を変えずに値を決められるものを足した。
基準は CRuby 4.0.4。

## 足したもの

| 形 | 前 | いま | 方法 |
| --- | --- | --- | --- |
| `initialize` の中から自分のメソッドを呼ぶ、self を渡す、proc を作る | 対象外 | 値になる | オブジェクトをヒープに置く |
| `initialize` で `super` を呼ばないクラスが、祖先のメソッドで `@x` を書き換える | 対象外 | 値になる | 同上 |
| `a.equal?(b)`、`C.new` を入れた変数や self の `==`・`!=`（自分では `==` を定義しないクラス） | 対象外 | 同じオブジェクトかどうか | 同上 |
| Struct・Data の `deconstruct_keys`、Data の `deconstruct` | 対象外 | 値になる。`case x in { a:, b: }` でも使う | 定義を足す書き換え |
| `Rational("1/3")`・`Rational(0.5)`・`Rational(nil)`・`Complex("1+2i")` など | 対象外 | 値か、CRuby と同じ例外 | 同上 |
| `in { k: 1, **rest }` の `rest` | 既定値がなくなる | 元の Hash の既定値を引きつぐ | `except` でなく `dup` と `delete` に読む |

最後の1つは、対象外ではなく、CRuby と違う値になる誤りだった。

### ヒープに置くクラスの選び方

意味論のオブジェクトには、値のまま持つもの（`.obj`）とヒープに置くもの（`.ref`）がある。値のほうは仕様が短く書けるかわりに、
`initialize` が終わるまで self がなく、同じオブジェクトかどうかも決まらない。前は、インスタンス変数を書き換えるクラスだけをヒープに置いていた。

`harness/ast.rb` の `heap_classes` が、上の表の形を使うクラスを文面から選び、`freeze` のときと同じ印（`%frozen` の書き込みメソッド）を足す。
意味論は、この印があるクラスを `initialize` の先頭でヒープに置く。ほかのクラスは変えないので、今ある仕様の Lean のコードは変わらない。

### 定義を足す書き換え

`harness/source_rewrite_fill.rb` の `FillPass` が、意味論が中身を持たないメソッドを Ruby で書いた定義で補う。ほかの書き換えは、そのままでは
読めないファイルにだけ使う。`FillPass` は、読めるが動かすと止まる形を直すので、読めるファイルにも使う。足した文面が読めなければ、足さずに読む。

CRuby と同じ結果になると言い切れない引数は、対象外のままにした。`"1."` のように後ろに数字のない小数点を含む文字列と、分母が 0 で始まり後ろに余分な文字がある
`"1/0x"` がそれにあたる（後者は ZeroDivisionError になりうる）。

### 選ばなかったやり方

- クラスを全部ヒープに置く。対象外はもっと減るが、値のまま持つクラスの仕様と `FromRuby` の生成物が全部変わる
- `Eval.lean` に変換と `deconstruct_keys` を足す。Ruby で書ける定義なので、意味論を大きくする理由がない

## 件数

| 形 | はじめに止まった本数 | 一致した |
| --- | --: | --: |
| メソッドの外の self（`Rational()`・`Complex()` の変換も、止まる理由はこれになる） | 40 | 21（うち変換 4） |
| `initialize` の中の proc | 23 | 16 |
| `equal?` | 43 | 6 |
| 祖先のメソッドによる `@x` の書き換え | 4 | 4 |
| オブジェクトどうしの `==` | 12 | 1 |
| `deconstruct_keys`・`deconstruct` | — | 19 |

合わせて 67 本が、対象外から一致になった。前に一致していた 5,096 本（時間切れと、CRuby と Spinel の仕様差を含む）は、どれも前と同じ結果のまま。
`to_enum` と `instance_exec` の書き換えが入った main（`3dd8bfe9`）の上で同じ 1,944 本を数え直すと、対象外から一致になったのは 71 本。

## 確かめ方

- `harness/fill_check.rb`（`make check` の `fill-check`）: 変換・`deconstruct_keys`・パターンを並べたランダムなプログラムを、書き換えの前と後で
  CRuby で動かして比べる。作る途中で、最初の文を書き換えると足した定義が消える誤りと、`Rational("1/0x")` の例外の違いを見つけて直した
- `harness/source_rewrite_check.rb` を引数なしで流し、書き換えで文面が変わるプログラムの前と後を全部比べた
- `tests/programs/object_self_in_initialize.rb`・`record_deconstruct_keys.rb`・`number_conversions.rb`: CRuby・Spinel・意味論で一致
- `tests/programs/span_width.rb`: 仕様 `span_new` を証明した

## 残したもの

- `initialize` の既定引数から自分のメソッドを呼ぶ形。意味論は、既定引数を計算した後でオブジェクトをヒープに置く。直すには `Eval.lean` の変更が要る
- `K = C.new` の `C` の `initialize` が `K` を読む形。まだ代入していない定数の NameError のメッセージが CRuby と違う
- `equal?` の残り。組み込みの値（String・Float など）の同一性で、オブジェクトの置き方では決まらない
- 文面からオブジェクトとわからない値どうしの `==`
- `Hash#default_proc=` に Proc を渡す形 11 本、値としての `Symbol#to_proc` 14 本、`MatchData` の `deconstruct_keys` 5 本
- int64 の外の整数リテラルと `rescue` の両方があるプログラム 93 本。`Eval.lean` を変えるので、別の PR で扱う
