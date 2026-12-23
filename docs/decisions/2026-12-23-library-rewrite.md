# require するライブラリと、演算子・to_s を定義するクラスを、書き換えて読む（2026-12-23）

## 決めたこと

[読む前の文面の書き換え](2026-12-23-source-rewrite.md)に、次の2つを足す。意味論（`Eval.lean`）は変えない。

1. **`require`**（`harness/source_rewrite_libraries.rb`）
   - 読み込んでも動きが変わらないものは消す。組み込みになった `set` と、そのファイルが名前を使わないライブラリがこれに当たる。
   - `strscan`・`ostruct`・`json`・`monitor` は、spinelean の Ruby で書いた定義（`harness/library_sources/`）のうち、そのファイルが使うメソッドだけを `require` の行に入れる。
   - `forwardable` の `def_delegator` などは、同じに動く `def` に展開する。
2. **演算子と `to_s` を定義するクラス**（`harness/source_rewrite_operators.rb`）
   - `def +(o)` をふつうの名前のメソッド `__sr_op_plus` にし、`a + b` を、左辺のクラスを見て呼び分ける関数 `__sr_plus(a, b)` の呼び出しにする。
   - `to_s` は、`puts`・`print`・式展開・`join`・`to_s` の呼び出しを同じように書き換える。

```ruby
class Money
  def +(other) = Money.new(@yen + other.yen)
end
```

これは次のように読む。

```ruby
class Money
  def __sr_op_plus(other) = Money.new(__sr_plus(@yen, other.yen))
end; def __sr_plus(r, a) = r.is_a?(Money) ? r.__sr_op_plus(a) : r + a
```

`$CRUBY harness/source_rewrite.rb FILE.rb` で、書き換えた後の Ruby を読める。

## 数えてわかったこと

Spinel のテストで `require` を理由に読めないものは 787 本あった。`require` の行を消すだけで読めて結果も合うのは、そのうち5本ほどだった。中身は次のとおり（期待出力のあるテスト 958 本に出てくる回数。1本が複数を読み込むことがある）。

| ライブラリ | 回数 | 扱い |
| --- | ---: | --- |
| tmpdir | 243 | 残す。`Dir.tmpdir` とファイルの読み書きが要る |
| socket | 198 | 残す。通信とスレッドが要る |
| set | 125 | 消す |
| stringio | 101 | 先頭に移す（もともと読める形は先頭の1行だけ） |
| json・ostruct・strscan・monitor・forwardable | 197 | 定義に置き換える |
| date・time | 52 | 使っていなければ消す。`Date` や `Time.parse` は残す |
| delegate ほか | — | 使っていなければ消す |

tmpdir と socket で全体の半分近くを占めるので、`require` を理由に読めないテストの多くは、書き換えでは減らない。ファイルや通信を意味論に入れるかどうかの判断が先に要る。

## 結果

`harness/coverage.rb spinel`。メモリを 13 GB 使う `catch_depth_bounded.rb` を除いた 16,920 本。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 3071 | 3206 |
| 不一致 | 10 | 10 |
| 仕様差 | 10 | 10 |
| fuel 切れ | 27 | 30 |
| 意味論の対象外 | 1645 | 1696 |
| 読めない | 12157 | 11968 |

前に一致していたファイルで、一致しなくなったものはない。不一致の 10 本は前と同じファイル。
表は `freeze`・`encoding` を読む前の意味論で測った。それらを取り込んだあとは、16,921 本のうち一致 3,297 本・不一致 3 本（docs/coverage/spinel.md）。

## 定義に置き換えるときの決まり

- 定義にないメソッド（表 `MISSING`）を使うファイルでは `require` を残す。CRuby の実物のメソッドの一覧と表を `source_rewrite_check.rb` が照らすので、CRuby の版を上げて増えたメソッドも見つかる。
- `instance_variables`・`dup`・`Marshal`・`encoding`・`frozen?` のように、中身や作り方の違いが見えてしまう書き方があれば置き換えない。
- 定義の中で決められない値（JSON として読めない文字列、OpenStruct のもともとのメソッドを隠す項目など）は、`__sr_out_of_model("理由")` を呼ぶ。意味論はそこで対象外として止まり、違う値は出さない。
- `Monitor` は、スレッドが1つのときの入った回数だけを数える。`Thread` や `Fiber` が出てくるファイルでは置き換えない。

## 演算子を書き換えないとき

組み込みのメソッドが中で演算子を呼ぶことがあり、そこは書き換えられない。次のどれかがあれば、ファイル全体を書き換えない。

- 中でその演算子を呼びうる組み込みのメソッドや構文を使っている（`+` なら `sum`・`step`、`<` なら `sort`・`max`、`==` なら `index`・`delete`・`case/when` など）
- `send(name)`・`respond_to?(:+)` など、演算子の名前を値として使っている
- 組み込みのクラスを開く・継承する、`private` な演算子、`coerce`、`method_missing`
- `===`・`=~`・`!=`・`!` の定義

## 関数を1回だけ定義する理由

呼び分ける関数は、クラスの定義がすむたびに定義し直すと、どの時点でも正しく動く。しかし同じ名前の `def` が2つあるプログラムは Lean のコードにできず、`bin/spinelean add` で証明の対象にできない。そこで、クラスの定義が全部すむまで何も動かないと文面からわかるとき（ふつうのファイルはこれに当たる）は、最後のクラスの後に1回だけ定義する。わからないときは定義し直す形を使い、実行だけできる。

`tests/programs/money_operator.rb` で、この形のプログラムの仕様を証明できることを確かめた（`lean/SpinelSem/Specs/MoneyOperator.lean`）。

## 確かめ方

- `harness/source_rewrite_check.rb` を引数なしで流し、文面が変わる 2,687 本の前と後を CRuby で動かした。全部同じだった。比べられないものが 18 本ある（動かすたびに結果が変わる、時間切れ、途中で `__sr_out_of_model` に着く、オブジェクトの番地を出す）。
- `tests/programs/` の `operator_methods.rb`・`library_*.rb`・`money_operator.rb` で、CRuby・Spinel・意味論の一致を確かめた。

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。わかっている違いは2つある。

- OpenStruct を Hash のキーにすると、CRuby は中身で比べ、置き換えた定義は同じオブジェクトかで比べる。`uniq`・`group_by`・`Set` などがあるファイルは置き換えないが、`h[os]` と直接書く形は見分けていない。
- JSON の入れ子の深さは、自分で定義した `to_json` を通ると1から数え直す。100 段を超えたときの例外だけが変わる。

## 残したもの

| 理由 | 要るもの |
| --- | --- |
| `Dir.tmpdir`・`File`・`IO`（tmpdir・tempfile・fileutils） | ファイルを意味論に入れる設計。`Eval.lean` の変更が要る |
| `Socket`・`Thread`（socket） | 通信と並行の設計。`Eval.lean` の変更が要る |
| `Date`・`Time.parse`（date・time） | 暦の定義を Ruby で書けば、同じやり方で足せる見込み |
| `SimpleDelegator`（delegate） | `method_missing` が要る |
| 組み込みのクラスを開く・継承する形（約 265 本） | この PR では手をつけていない |
