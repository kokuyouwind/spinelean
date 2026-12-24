# `super` を次のメソッドの直接の呼び出しにし、`Array`・`Hash`・`String` を継承するクラスを広げる（2026-12-24）

## 決めたこと

読む前の書き換え（[2026-12-23-source-rewrite.md](2026-12-23-source-rewrite.md)）を2つ広げる。意味論（`Eval.lean`）は変えない。

### `super`

意味論の `super` は、クラスを継承したクラスのメソッドの中で、親のクラスのメソッドに引数を渡す形だけを持つ。それ以外の `super` は、ファイルの文面から
ancestors の並びを作って次のメソッドを決め、その中身を直接呼ぶ形にする（`SuperPass`、`harness/source_rewrite_super.rb`）。

```ruby
class Speaker
  def each_word(count) = yield(count)
end

class QuietSpeaker < Speaker
  def each_word(count)
    super { |w| yield w + 1 }
  end
end
```

次のメソッドの中身に別の名前をつけ、元の名前からはそれを呼ぶ（見やすく並べ直した）。

```ruby
class Speaker
  def __sr_super_Speaker_each_word(count) = yield(count)
  def each_word(count, &__sr_1)
    __sr_super_Speaker_each_word(count, &__sr_1)
  end
end

class QuietSpeaker < Speaker
  def each_word(count)
    __sr_super_Speaker_each_word(count) { |w| yield w + 1 }
  end
end
```

| 元の形 | 書き換えた形 |
| --- | --- |
| モジュールのメソッドの中の `super` | include したクラスの ancestors で、そのモジュールの次にあるメソッドの呼び出し。クラスごとに次が違えば、それぞれの次の側に同じ名前 `__sr_after_M_f` の呼び出しを置く |
| ブロックを渡す `super`、ブロックを書かない `super` | 書いたブロックか、呼び出し側から受け取ったブロックを渡す |
| ブロックの中の `super` | 外のメソッドの次のメソッドの呼び出し |
| 引数を書かない `super` | 引数の変数の、そのときの値。`*r`・`k: 1`・`**o` も渡す。キーワードは Ruby と同じく `**o` の中身が先に並ぶ |
| クラスの関数の `super` | 継承したクラスと `extend` したモジュールの順の、次の関数の呼び出し |
| 次のメソッドがない `super` | `raise(NoMethodError, …)`。引数は先に評価する |
| 次が `Object` の `initialize`・`==`・`eql?`、`Class` の `inherited` など | その結果の式（`nil`、`equal?(o)`） |

### 組み込みのクラスの継承

`CorePass` は、継承したクラスのメソッドを、受け手を引数にとる関数にする（[2026-12-23-core-class-rewrite.md](2026-12-23-core-class-rewrite.md)）。
次の形を足した（`harness/source_rewrite_core_subclass.rb`）。

| 元の形 | 書き換えた形 |
| --- | --- |
| `initialize` と、その中の `super(…)` | 空の値を作り、`initialize` を関数として呼ぶ。`super(xs)` は `replace`、Hash の `super(0)` は `default=` など、中身を同じに変える式 |
| `@x`、`attr_reader :x` | 値ごとの Hash を持つ表 `__sr_ivars(self)[:x]`。値は `equal?` で見分ける。`dup`・`clone` は表も写す |
| `def self.make(x) = new(x)` | トップレベルの関数 `__sr_S_c_make(x)` |
| `def each`、`merge` | `each` は、組み込みのメソッドが中で呼ばないと文面から言えるときだけ。`merge` は、受け手と同じクラスの値を返す |
| `x.instance_of?(S)` | 値のクラスで答える式 |

## 書き換えないとき

- `prepend`・`refine`・`undef`・`instance_methods`・`method_added`・`eval`・`BasicObject` など、ancestors やメソッドの見え方を変えるもの、見せるものがある
- クラスの定義が条件つき、`include` の引数がモジュールの名前でない、同じメソッドを2度定義している
- 次が、上の表にない組み込みのメソッド（`respond_to?`・`inspect`・`method_missing` など）
- 継承したクラスが、`to_s`・`==`・`<=>`・`hash` など、組み込みのメソッドや構文が中で呼ぶ名前を定義している

## 見つけて直した誤り

- `Array` などを継承するクラスのメソッドで、ブロックを書かない `super` がブロックを捨てていた
- 演算子の書き換え（`OperatorPass`）が、`class Object; include M; end` の `M#<<` を、`String#<<` より先に呼んでいた。
  組み込みのクラスに include するモジュールの演算子は書き換えないことにした。`class Object` が残ったファイルは読めないので、
  証明や出力に影響したファイルはない
- `&b` を受け取るクラスの関数で、受け取れないキーワードを渡したときの ArgumentError のメッセージの数が、1つ多かった。前からあった誤りで、
  `splat-check` を既定でないシードで流して見つけた

## 結果

`harness/coverage.rb spinel`、16,921 本。前後とも同じ意味論で、前は main（6e7806d1）に
[組み込みのクラスを開く形](2026-12-24-core-class-stages.md)を足した状態の数。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 4517 | 4557 |
| 不一致 | 0 | 0 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 43 | 43 |
| 意味論の対象外 | 2424 | 2441 |
| 読めない | 9929 | 9872 |

新しく読めるようになった 57 本のうち 40 本が一致し、17 本が意味論の対象外で止まる。前から読めていたテストで、読めなくなったものはない。
対象外の 17 本は、`==` や `===` の呼び分け、ブロックを受け取らないメソッドに渡す `&f` など、継承や `super` とは別の理由で止まる。

## 残したもの

`super` と、`Array`・`Hash`・`String` の継承だけが理由で読めないテストは、131 本から 83 本になった。

| 理由 | 本数 | 要るもの |
| --- | ---: | --- |
| `super` の次が、組み込みの `respond_to?`・`inspect`・`method`・`method_missing` など | 20 | 組み込みのメソッドを、名前で定義し直した後も呼べる意味論（`Eval.lean`）。これらの名前には、意味論が決まった意味を与えている |
| 継承したクラスが `==`・`<=>`・`to_s`・`to_ary`・`hash`・`dig` などを定義する | 20 | 組み込みのメソッドが、ユーザーの定義を呼ぶこと（`Eval.lean`） |
| 例外のクラスやメッセージを、値として見せる | 9 | 組み込みのクラスの継承を、値のクラスとして持つ意味論 |
| `prepend`・`instance_methods` などがある | 5 | メソッドの表を値として見せる意味論 |
| そのほか | 29 | 少しずつの理由 |

## 確かめ方

- `harness/super_check.rb`（`make check` の `super-check`）が、継承・include・extend を重ねたクラスに、いろいろな引数とブロックの受け取り方のメソッドを置き、
  いろいろな書き方の `super` でつないだプログラムを作り、書き換えの前後を CRuby で比べる。
- `harness/core_class_check.rb` のプログラム生成器に、`initialize`・`@x`・`attr_reader`・`def self.make`・`each`・`merge`・`instance_of?` を足した。
  どの形も書き換えられた本数を数え、0 本なら失敗にする。`def self.make` が1度も書き換わっていなかった誤りを、手書きのテストで見つけたため。
- `harness/source_rewrite_check.rb` を引数なしで流した。文面が変わる 6,153 本のうち 3 本で違いが出た（`BasicObject` の子の `raise`、キーワードの並び）。
  直した後にもう一度流すと、書き換わる 6,151 本のうち比べられない 254 本を除いて同じだった。
  `boxed_enumerable_to_h_entries.rb` だけは一度違ったが、[前の記録](2026-12-24-core-class-stages.md)にあるとおりハッシュの種で変わるもので、
  続けて 6 回ずつ動かすと前後とも同じだった。
- `tests/programs/` の `priced_goods.rb`（仕様を証明）・`super_modules.rb`・`core_subclass.rb`・`string_subclass_init.rb` で、CRuby・Spinel・意味論の一致を確かめた。

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
