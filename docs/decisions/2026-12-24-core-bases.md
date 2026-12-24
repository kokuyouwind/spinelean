# `Range`・`Numeric`・`BasicObject` を継承するクラスを読み、`Array`・`Hash`・`String` の継承を広げる（2026-12-24）

## 決めたこと

読む前の書き換え（[2026-12-23-source-rewrite.md](2026-12-23-source-rewrite.md)）で行う。意味論（`Eval.lean`）は変えない。

### `Range` と `Numeric`

継承したクラスの値は、ふつうのオブジェクトにする。親は、CRuby の親と同じに動く Ruby のクラスを、ファイルの先頭に足したもの
（`CoreBasePass`、`harness/source_rewrite_core_bases.rb`。クラスは `harness/library_sources/core_range.rb`・`core_numeric.rb`）。

```ruby
class Money < Numeric
  def <=>(other) = @cents <=> other.cents
end
```

```ruby
class Numeric__sr_base
  include Comparable
  def positive? = self > 0
  def abs = self < 0 ? -self : self
end

class Money < Numeric__sr_base
  def <=>(other) = @cents <=> other.cents
end
```

親のメソッドが子のメソッドを呼ぶこと（`abs` が `<=>` と `-@` を呼ぶなど）も、`super` も、クラスの継承の意味論がそのまま扱う。
足すのは、ファイルに名前が出てくるメソッドと、それが呼ぶメソッドだけ。`x.is_a?(Range)` のような式は、足した親も見る。

本物の Range や数だけを受け取る組み込みのメソッド（`[1, 2][r]`、`1 + m` など）に子クラスの値が渡ったら、実行時に意味論の対象外で止める。

### `BasicObject`

親を Object にして、Object にあって BasicObject にない名前の呼び出しを `NoMethodError` にする（`BlankSlatePass`、
`harness/source_rewrite_blank_slate.rb`）。`x.class` は `__sr_blank_class(x).class` になり、この関数は x が BasicObject の子なら例外を投げ、
ほかの値はそのまま返す。クラスの中のレシーバのない `puts` なども、その場で例外にする。

### `Array`・`Hash`・`String`

継承したクラスが、組み込みの操作が中で呼ぶ名前（`==`・`to_s`・`each`・`hash` など）を定義し直していても読む。

- 文面に出てくる呼び出しは、値のクラスを見て、定義し直したほうを呼ぶ
- 組み込みの操作が中で呼びうる所には、止まる印をつける（`CoreTraps`、`harness/source_rewrite_core_traps.rb`）。
  `xs.include?(x)` は `__sr_trap_eq(xs).include?(__sr_trap_eq(x))` になり、定義し直したクラスの値が中にあれば意味論の対象外で止まる。
  どの操作がどの名前を呼ぶかは、CRuby で測った表（`harness/implicit_callers.rb`）で決める
- `attr_writer`・`x[i] += 1`・`x[i] ||= v`・演算子の別名・クラスを値として持つ形（`k = S; k.new`）・`compact`・Hash のキーにした String の子クラスも読む

## 書き換えないとき

- クラスやメソッドの一覧、祖先の並びを見るもの（`instance_methods`・`superclass`・`method` など）がある
- 継承したクラスを開き直す、`$stdout` に代入する、`defined?(x.f)` で BasicObject の子のメソッドを聞く
- `Range`・`Numeric` の子と、メソッドを定義し直した `Array`・`Hash`・`String` の子が、同じファイルにある
- 数の子クラスが `coerce`・`to_int` を定義する
- BasicObject の子があるファイルで、`when` に、クラスの名前や決まった値でない式を書いている（`when` は `===` を呼ぶため）
- `initialize_copy` を書き換えるファイルが `allocate` を自分で定義している
- BasicObject の子が `is_a?`・`raise` を定義する。書き換えた文面がこの2つを呼ぶため
- `x&.is_a?(Range)` のように、`Range`・`Numeric` の判定に `&.` を使う
- 組み込みが中で呼ぶ、ふつうのクラスの `==` などが、入れものの中身を変えうる

String の子クラスの値を Hash のキーにするとき、Ruby は写しも凍結もしない。書き換えた後は写すので、後で元の値を変える・凍結や同一性を見るファイルでは、
実行時に意味論の対象外で止める。

## 見つけて直した誤り

`private` などの書き換え（`VisibilityPass`）が、`defined?(x.f)` の答えを変えていた。可視性の印を消した後は、private な `f` にも `"method"` と答える。
`defined?` の中にその名前があるファイルは、書き換えないことにした。この誤りは main にもあった。

## レビューの後に直した誤り

書き換えの後に値が変わる形を、レビューで 25 種類見つけて直した。例は、引数を計算する間に受け手の変数が変わる形、`x === y` を定義し直した `==` で
答えていた形、1度だけのはずの引数を2度計算する形、後の行で定義するメソッドが先に見える形。どれも `harness/core_base_cases.rb` に決まった
プログラムとして足した。

次の3つは直していない。どれも意味論が止まるだけで、CRuby と違う値は出さない。

- 自分自身を中に持つ配列どうしの `==`。CRuby は `SystemStackError`、意味論は燃料切れ
- `dig` のないオブジェクトまで進む `dig`。CRuby は `TypeError`、意味論は対象外
- `BasicObject` の子を左に置いた `V.new <=> 1`。意味論に `Object#<=>` がないので対象外

## 仕様

`tests/programs/money_numeric.rb`（`lean/SpinelSem/Specs/MoneyNumeric.lean`）。`Numeric` から受けついだ `positive?` は金額が正のときだけ true、
`abs` は金額が負なら符号を反対にした新しい `Money`、そうでなければ自分そのもの。

## 結果

`harness/coverage.rb spinel`、16,921 本。前は main（ba5f2509）、後は main（1edab1ee）を取り込んだこの変更で、同じ意味論。
前後の main の差は `Thread` の書き換えなので、`Thread`・`Queue`・`Mutex`・`Monitor` の出てくるテストは除いて数えた。

- 新しく読めるようになった 62 本のうち 33 本が一致し、29 本は意味論の対象外で止まる
- 一致しなくなったもの、不一致になったものはない
- `string_codepoints_receiver_forms.rb` は、前は途中まで動いて意味論の対象外で止まっていたが、読めなくなった。定義し直した名前を `send` で呼ぶため

## 確かめ方

- `harness/core_base_check.rb`（`make check` の `core-base-check`）が、6つの組み込みクラスの子に、定義し直したメソッドをいくつか持たせ、いろいろな使い方を
  並べたプログラムを作り、書き換えの前後を CRuby で比べる。24,000 本を作り、書き換えて動かせた 17,313 本に違いはなかった。
  作りながら流した間に、15 種類の違いを見つけて直した。乱数では当たりにくい形（自分を含む配列、`&.`、`self` を引数に渡す形など）は、
  決まったプログラムとして `harness/core_base_cases.rb` に並べ、毎回必ず比べる。
- `harness/source_rewrite_check.rb` を引数なしで流した。書き換わる 7,716 本のうち、比べられない 494 本を除いて、前後が同じだった。
- Spinel のテストを2本ずつつなげ、半分では名前もぶつけたプログラムを 3,000 本流した。見つけた4つを直し、`harness/rewrite_mix_check.rb` に決まったプログラムとして足した。
  組み込みを継承したクラスとほかのクラスの両方にある `dig` を引数なしで呼ぶ形、`$~` を読むファイルの `s.index(re)`、
  `prepend` した層の下にある自作の `===`、同じ名前のクラスとモジュールがあるときの `dup` である。

## 残したもの

継承が読めない理由に入っているテストは 281 本あり、そのうち約 50 本を読めるようにした。残りの多くは、継承のほかにも読めない理由がある。

- メソッドの一覧や `instance_method`・`instance_eval` で、値やクラスの中を見るもの
- 継承したクラスを開き直すもの
- `Time`・`StringIO`・`Module` などを継承するもの
