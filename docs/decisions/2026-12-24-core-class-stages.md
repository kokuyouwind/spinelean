# 組み込みのクラスを開く形を、定義の途中で動く文・クラスのメソッド・`super` のブロックまで読む（2026-12-24）

## 決めたこと

[組み込みのクラスを開く形の書き換え](2026-12-23-core-class-rewrite.md)（`CorePass`）を広げる。意味論（`Eval.lean`）は変えない。

### 定義の時点ごとに呼び分ける

`x.label` が呼ぶメソッドは、その文が動くときまでに書かれた定義で決まる。前は、定義がそろう前に `label` を使いうる文があれば書き換えなかった。

```ruby
class Object
  def label = "value"
end

puts [1].label   # value

class Array
  def label = "list"
end

puts [1].label   # list
```

呼び分ける関数を、定義が増える時点ごとに作る（見やすく並べ直した）。

```ruby
def __sr_Object_label(__sr_self) = "value"
def __sr_on_label_v1_0(r) = __sr_Object_label(r)

puts __sr_on_label_v1_0([1])

def __sr_Array_label(__sr_self) = "list"
def __sr_on_label(r) = r.is_a?(Array) ? __sr_Array_label(r) : __sr_Object_label(r)

puts __sr_on_label([1])
```

トップレベルの文に直接書いた呼び出しは、その場所までの定義で決まる。メソッドの本体に書いた呼び出しは、いつ動くかで変わるので、最後の定義より前に
動きうるなら書き換えない。動きうるかは名前だけで見る。i 番目の文より前に動くのは、トップレベルに直接書いた式と、そこから名前をたどって届く
i 番目より前の `def` だけになる。同じ名前の `def` は全部呼ばれるとみなし、組み込みのメソッドが中で呼ぶ名前（`to_s`・`each` など）はいつも呼ばれるとみなす
（`harness/source_rewrite_core_facts.rb`）。

### そのほかに足した形

| 元の形 | 書き換えた形 |
| --- | --- |
| `class Array; def self.wrap(x) …; end` と `Array.wrap(1)` | トップレベルの `def __sr_Array_c_wrap(x) …` と `__sr_Array_c_wrap(1)`（`CoreSingletonPass`、`harness/source_rewrite_core_singleton.rb`） |
| 置き換えたメソッドの中の `super { … }` と、ブロックを書かない `super` | 元のメソッドに、書いたブロックか、呼び出し側から受け取ったブロックを渡す |
| 引数を書かない `super` | 引数の変数の、そのときの値を渡す |
| `x.respond_to?(:f)`（f は足したメソッド） | 値のクラスで答える式 |
| `x.send(name)`（name は値で決まる） | そのまま残す。足したメソッドの名前になりうる文字列や Symbol が、文面に出てこないときだけ |
| `class Module`・`class Class` に足したメソッド | ほかのクラスと同じ |
| `Array`・`Hash`・`String` を継承したクラスの値への `replace`・`itself`・`to_str`・`to_hash` | 前は書き換えなかった。クラスの違いが見えないので読む |

あわせて `harness/ast.rb` は、クラスの定義より後に書いた `def` の中で、そのクラスを値として使う形を読む。

### 見つけて直した誤り

前からあった誤りが1つ。置き換えたメソッドの中で、ブロックを書かない `super` が、呼び出し側のブロックを捨てていた。Ruby は `super` に
ブロックを引き継ぐ。`harness/core_class_check.rb` に `super` とブロックを足して確かめる。

## 書き換えないとき

- メソッドの本体に書いた呼び出しが、定義の増える前と後のどちらでも動きうる
- 足したクラスのメソッドの名前が `new`・`[]`・`open`・`name` など。または、受け手がクラスの名前でない呼び出し（`k.wrap(1)`）に同じ名前がある。
  または、開いたクラスを継承するクラスがある
- 開いたクラスの中に定数があり、名前だけで読む場所が分からなくなる
- 組み込みのメソッドや構文が中で呼ぶ名前、開いたクラスのメソッドの `@x`、`method_missing`・`instance_methods`・`eval`、条件つきの `def`、
  `undef`・`prepend` は、前と同じく読まない

## 結果

`harness/coverage.rb spinel`、16,921 本。前後は同じ main（f83b1ff）の意味論で数えた。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 4367 | 4403 |
| 不一致 | 0 | 0 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 46 | 44 |
| 意味論の対象外 | 2279 | 2308 |
| 読めない | 10221 | 10158 |

新しく読めるようになった 63 本のうち 34 本が一致し、29 本が意味論の対象外で止まる。fuel 切れから一致に移った2本は、計測したときの時間によるもの。
一致しなくなったものはない。`docs/coverage/spinel.md` の数は、あとで取り込んだ main の変更（値オブジェクトを Hash のキーにするなど）も含む。

## 残したもの

組み込みのクラスを開く・継承する形だけが理由で読めないテストは、410 本から 355 本になった。理由は文面から機械的に分けたので、おおよその数になる。

| 理由 | 本数 | 要るもの |
| --- | ---: | --- |
| 組み込みのメソッドや構文が中で呼ぶ名前を定義する | 151 | 意味論の組み込みのメソッドが、ユーザーの定義を呼ぶこと（`Eval.lean`）。うち約 32 本は `Range#each` の置き換えだけで、前の決定どおり対応しない |
| `undef`・`prepend`・`method_missing`・メソッドの一覧など | 46 | メソッドの表を値として見せる意味論 |
| クラスのメソッドの `new`・`[]`・`open`、継承したクラスから呼ぶ形 | 15 | クラスの値から呼び分ける書き換え |
| 名前が値で決まる `send` | 12 | 名前の候補を集めて呼び分ける書き換え |
| 条件つきの `def` と、開いたクラスの中の定数 | 11 | 定義を実行する意味論 |
| 開いたクラスのメソッドの `@x` | 7 | 組み込みの値にインスタンス変数を持たせる意味論 |
| そのほか | 113 | `Range`・`Numeric`・`Time`・`StringIO` の継承など、少しずつの理由 |

## 確かめ方

- `harness/source_rewrite_check.rb` を引数なしで流した。@@CHECK@@
- `harness/core_class_check.rb`（`make check` の `core-class-check`）のプログラム生成器に、定義の間に動く文・クラスのメソッド・`super` のブロック・
  `respond_to?` を足した。Symbol の `&:reverse` を、まだ定義していない関数に書き換える誤りをこれで見つけて直した。直した後は、2つのシードで作った
  3,000 本のうち、書き換わって動いたものが全部同じだった。
- `tests/programs/` の `wrap_values.rb`（仕様を証明）・`core_class_stages.rb` で、CRuby・Spinel・意味論の一致を確かめた。
- `core_class_stages_spinel_bugs.rb` は、後で開き直したメソッドを、その前の呼び出しにも使う Spinel の誤り（報告候補）。CRuby と意味論は一致する。

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
