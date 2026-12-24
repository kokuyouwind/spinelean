# `undef`・`prepend`・`method_missing`・メソッドの一覧・開き直したクラスを読む（2026-12-24）

## 決めたこと

クラスのメソッドの表を、実行の途中で変えるか、値として見る形を読む。意味論（`Eval.lean`）は変えない。
意味論のメソッドの表は、クラスの定義（`ClassDef`）を置いた時点のメンバーで決まり、取り消しも、割り込みも、「ない名前を受ける」規則も持たない。
どれも、同じに動くふつうの定義に、読む前の文面で書き換える。書き換えて同じに動くと文面から言い切れないファイルは、そのまま残して断る。

| 元の形 | 書き換えた形 | 段 |
| --- | --- | --- |
| `undef f`・`undef_method :f` | `def f` を、NoMethodError を起こす定義にする。`x.respond_to?(:f)` は、そのクラスの値なら `false` | `UndefPass` |
| `remove_method :f` | 前の `def f` を消す。前の定義を使った後なら、`super` を呼ぶだけの定義にする | `UndefPass` |
| `prepend M` | 元の定義を上のクラス `C__sr_own` に移し、M のメソッドを写したクラスを挟んで、`C` をその下に置く。`prepended` のフックは `included` にする | `PrependPass` |
| `method_missing`・`respond_to_missing?` | 呼ばれうる名前ごとに、`name` をその名前にした `def` を足す。`x.respond_to?(:f)` は、`respond_to_missing?` の本体に尋ねる | `MissingPass` |
| `C.instance_methods(false)`・`C.method_defined?(:f)`・`x.methods` など | 答えの配列・真偽 | `ListPass` |
| `C.f` で、クラス C と祖先に `f` がないもの | NoMethodError を起こす呼び出し | `ClassCallPass` |

使った後に開き直すクラスは書き換えず、`harness/ast_class_body.rb` が、開き直したところに `ClassDef.again`（そこまでのメンバーを全部持つ定義）を置く。
継承するクラスの定義も、そのすぐ後に置き直す。前からある書き換え `ReopenPass` は、間の文が前の定義を使わないときに、1つの `class` にまとめる。

### `method_missing`

```ruby
class Rect                                     class Rect
  def method_missing(name, *args)                def perimeter(*args)
    name == :perimeter ? (@w + @h) * 2 : super     :perimeter == :perimeter ? (@w + @h) * 2 : raise(NoMethodError, "…")
  end                                            end
end                                              def volume(*args) = …
r.perimeter; r.volume                          end
```

名前を数え上げられるのは、ファイルに呼び出しが全部書いてあるからで、次のものがあれば断る。

- 計算した名前の `send`・`respond_to?` が、`method_missing` を持つものに来うる形
- `puts x`・`*x`・`a, b = x`・`[x].flatten` のように、Ruby が `to_ary`・`to_str` などを暗黙に尋ねるところに、`method_missing` を持つものが来うる形。
  ただし、`method_missing` がその名前を `super` に渡すか、`respond_to_missing?` が偽を返すとわかれば、尋ねても何も起きないので読む
- 足した `def` が見えるもの（`instance_methods`・`method(:f)`・`caller` など）

「来うる」は `harness/source_rewrite_missing_flow.rb` が数え上げる。変数・インスタンス変数・メソッドを名前だけで区別し、代入・引数・戻り値・
ブロックの引数・配列の要素をたどって、変わらなくなるまで繰り返す。来うるところを落とさない側に倒す。

`method_missing` の中の `@target.send(name, *args, &block)` は、名前が決まるので `@target.sort(*args, &block)` のように直接の呼び出しにする。
意味論の `send` は、中身のわからない `&block` を組み込みの値に渡せないため。private なメソッドの名前と、代入・演算子の名前は `send` のまま残す。

### メソッドの一覧

答えは、ファイルの定義と同じ名前のメソッドを、名前のないクラス（写し）に上から順に定義していって、本物の CRuby に尋ねて作る。ファイルのコードは
動かさない。組み込みのメソッドが混じる一覧（`C.instance_methods` を引数なしで出すなど）は CRuby の版と Spinel で違うので、`include?` などで
ファイルの名前だけを見るときに限る。`x.methods - Object.instance_methods` のように、差をとるものは読む。

## 見つけて直した誤り: 上のクラスがもう include しているモジュール

`class B < A; include M; end` で、A も M を include しているとき、Ruby は何もしない（M の位置は A の下のまま）。`harness/ast.rb` は B に M のメソッドを写していたので、
`A#f` より先に M の `f` を呼んでいた。前からあった誤りで、`method_table_check.rb` を意味論とも比べて見つけた。上のクラスの祖先にあるモジュールは写さない
（`own_includes`）。`tests/programs/include_again.rb`。

## 書き換えないもの

- 条件や `begin` の中の `undef`・`prepend`、ファイルの途中の `C.prepend(M)`（`C.send(:prepend, M)` も）で、間の呼び出しが前の表を使うもの
- `prepend` と `method_missing` の両方を使うファイル。足した `def` と挟んだクラスの順を決める場合分けが増えるわりに、Spinel のテストにほとんどない
- `BasicObject` を継承するクラス、`define_method` で名前を計算するもの、`refine`
- クラスの本体の `protected`（`Eval.lean` に呼び出し元の検査がない）

## 確かめ方

- `harness/method_table_check.rb`（`make check` の `method-table-check`）が、`undef`・`remove_method`・`prepend`・`method_missing`・一覧・開き直しを
  ランダムに組み合わせたプログラムを作り、書き換えの前後を CRuby で動かして比べる。シード 7〜13 の 28,000 本とシード 21・22 の 6,000 本で違いがない。
  作る途中で、書き換えの誤りが8つ見つかった（上のクラスにないメソッドの `super` が `method_missing` に行く、後で include したモジュールの順など）
- 書き換えない読み方（開き直したクラス、include し直し）は、前後を CRuby で比べても誤りが見つからない。同じようなプログラムを CRuby と意味論で比べた
  （4,500 本）
- `harness/source_rewrite_check.rb` を引数なしで流した。文面が変わる 6,515 本の前と後で違いはない（比べられない 298 本を除く）
- 読んだ後の AST を、Spinel のテスト全部について変更の前後で比べ、変わったものだけを CRuby・意味論で動かした
- `tests/programs/` に足した8本で、CRuby・Spinel・意味論の一致を確かめた

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
