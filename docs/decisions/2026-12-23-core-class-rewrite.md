# 組み込みのクラスを開く形と継承する形を、書き換えて読む（2026-12-23）

## 決めたこと

[読む前の文面の書き換え](2026-12-23-source-rewrite.md)に、組み込みのクラスへ足したメソッドを関数に直す段 `CorePass`
（`harness/source_rewrite_core.rb`）を足す。意味論（`Eval.lean`）は変えない。

```ruby
class Object
  def blank? = false
end

class Array
  def blank? = empty?
end

def or_default(x, d) = x.blank? ? d : x
```

これは次のように読む（1行に詰めた文面を見やすく並べ直した）。

```ruby
def __sr_Object_blank_p(__sr_self) = false
def __sr_Array_blank_p(__sr_self) = __sr_self.empty?
def __sr_on_blank_p(r) = r.is_a?(Array) ? __sr_Array_blank_p(r) : __sr_Object_blank_p(r)

def or_default(x, d) = __sr_on_blank_p(x) ? d : x
```

| 元の形 | 書き換えた形 |
| --- | --- |
| 開いたクラスの `def f(a)` | トップレベルの `def __sr_Array_f(__sr_self, a)` |
| `x.f(a)`・`xs.map(&:f)`・`x&.f` | 値のクラスで呼び分ける関数 `__sr_on_f_1(x, a)` の呼び出し |
| `x.f { … }`・`x.f(k: 1)` | その場に書いた `x.is_a?(Array) ? __sr_Array_f(x) { … } : x.f { … }` |
| `[1, 2].f` のように、クラスが文面で分かる受け手 | `__sr_Array_f([1, 2])` |
| 開いたクラスの中の `private`・`alias`・`alias_method`・`include M` | なくす、同じ関数を指す、M のメソッドも関数にする |
| `class S < Array`（`Hash`・`String` も） | 空の `class S; end` と、上と同じ関数 |
| `S.new(…)`・`S[…]` | `Array.new(…)` などで作った値を、S の値としてグローバル変数の配列に覚える |
| `x.is_a?(S)`・`x.class`・`x.dup` | 覚えた値の中に `equal?` のものがあるかで答える関数 |

呼び分ける順は、組み込みの各クラスについて、Ruby が `ancestors` の順に見つけるメソッドと同じになることを、書き換えるときに
CRuby の実物で確かめる。同じにならなければ書き換えない。どのクラスにもないメソッドの呼び出しは `NoMethodError` にせず、意味論の対象外にする。

## 書き換えないとき

- 足すメソッドの名前を、組み込みのメソッドや構文が中で呼ぶ（`each`・`to_s`・`inspect`・`==`・`<=>`・`hash`・`initialize`・`message` など）。
  呼び出しが文面に出ないので、置き換えられない
- 開いたクラスのメソッドが `@x` を使う
- 定義がそろう前に、そのメソッドを使いうる文が動く
- `send(name)`・`instance_methods`・`method_missing`・`eval` など、メソッドを名前で引くもの・一覧にするものがある
- 条件つきの `def`、クラスのメソッド（`def self.f`）、`undef`・`prepend`・`refine`・`protected`
- 継承したクラスが `initialize` か `@x` を持つ、`superclass`・`replace`・`to_h`・`instance_of?` などクラスの違いが見える操作がある

## 数えてわかったこと

Spinel のテストで、これらの形だけが理由で読めないものは 492 本だった（組み込みのメソッドの置き換えを含む。1本が複数の形を含む）。

| 形 | 本数 |
| --- | ---: |
| 組み込みのメソッドを置き換える | 144 |
| 新しいメソッドを足す | 116 |
| `String`・`Array`・`Hash` を継承する | 75 |
| 例外クラスを開く | 23 |
| `BasicObject` を継承する | 10 |

## 結果

`harness/coverage.rb spinel`、16,921 本。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 3418 | 3533 |
| 不一致 | 3 | 3 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 34 | 35 |
| 意味論の対象外 | 1835 | 1873 |
| 読めない | 11623 | 11469 |

新しく読めるようになった 154 本のうち 116 本が一致し、38 本が意味論の対象外で止まる。不一致の3本は前と同じファイル。
一致から fuel 切れに移ったものが1本ある。fuel 切れの 35 本は、どれもこの変更で文面が変わらないファイルなので、計測したときの時間かメモリの上限によるもの。

上の 492 本では、128 本が読めるようになった（一致 91 本、意味論の対象外 37 本）。

## 残したもの

492 本のうち、書き換えなかったものの理由。

| 理由 | 本数 | 要るもの |
| --- | ---: | --- |
| 組み込みのメソッドや構文が中で呼ぶ名前を定義する | 141 | 意味論の組み込みのメソッドが、ユーザーの定義を呼ぶこと（`Eval.lean`）。うち 32 本は `Range#each` の置き換えだけで、`for`・`map` などが置き換えた後の `each` を呼ばないことを確かめる Spinel の回帰テスト。ふつうのプログラムでは使わないので、対応しない |
| `BasicObject`・`Numeric`・`Range`・`Time`・`StringIO` の継承など、ほかの読めない形も持つ | 54 | それぞれの形の対応 |
| 名前でメソッドを引く・一覧にする | 49 | メソッドの表を値として見せる意味論 |
| 定義がそろう前に、そのメソッドを使いうる文が動く | 29 | 定義の時点ごとに呼び分ける書き換え |
| クラスの違いが見える操作がある継承 | 13 | 組み込みの値にクラスを持たせる意味論 |
| 条件つきの `def`、`undef` など | 9 | 定義を実行する意味論 |
| そのほか | 69 | 引数のある `super`、ファイルに書いていない名前の呼び出しなど、1〜8 本ずつの理由 |

## 確かめ方

- `harness/source_rewrite_check.rb` を引数なしで流し、文面が変わる 3,401 本の前と後を CRuby で動かした。比べられない 35 本を除いて全部同じだった。
- `harness/core_class_check.rb`（`make check` の `core-class-check`）が、同じ名前のメソッドを組み込みのクラス・継承したクラス・ふつうのクラス・
  モジュールに重ねたランダムなプログラムで、前後の出力を比べる。`Object` と `Comparable` を両方開いたときに `Object` を先に選ぶ誤りを見つけて直した。
  そのあと、4つのシードで作った 16,000 本のうち書き換わって動いた 9,591 本は全部同じだった。
- 新しく読めた Spinel のテストを意味論の Spinel モードで動かし、期待する出力と違うものがないことを確かめた。
- `tests/programs/` の `open_core_classes.rb`・`subclass_core_classes.rb`・`subclass_hash.rb`・`blank_values.rb` で、CRuby・Spinel・意味論の一致を確かめた。

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
