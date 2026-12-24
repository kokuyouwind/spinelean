# 条件や式の中の class・def、組み込みと同じ名前の def、`alias $a $b` を読む（2026-12-24）

## 背景

読めない Spinel のテストのうち、定義そのものの形が理由に入るものが 329 本あった。`def f = 1 if c` のような条件つきの定義、
`z = [(class K; …; end)]` のような式の中の定義、メソッドの中の def、ファイルの途中の `def C.v`・`def o.f`、トップレベルの `def size` など、
`alias $a $b`、クラスの本体の `rescue` と `undef_method` である。意味論のプログラムは、定義の一覧と、その後に動く文の2つに分かれているので、
「文が動いたときに定義が変わる」形をそのままは置けない。

## 決めたこと

`Eval.lean` は変えず、読む前の書き換え（`harness/source_rewrite*.rb`）で読む。

### 条件・式・メソッドの中の def（`source_rewrite_dynamic_defs.rb` の DynamicDefPass）

def の文の1つずつに番号をつける。def の文は「番号をグローバル変数に書いて `:name` を返す」式に変え、いつも動く場所に、番号で本体を選ぶ
def を1つ置く。

```ruby
def price(n) = n * 100          $__sr_1 = 1; def price(n); if $__sr_1.equal?(1); n * 100; else; n * 50; end; end
def price(n) = n * 50 if open   ($__sr_1 = 2; :price) if open
```

- 引数の書き方が同じ def は本体を1つにまとめる。違う def は、版ごとのメソッドと、`*args` で受けて選ぶメソッドに分ける。
- まだ1つも動いていないときの呼び出しは、CRuby と同じ `NoMethodError`・`NameError` を出す。上のクラスにいつもあるメソッドなら `super` を呼ぶ。
- 条件の中だけで作るクラスは、いつも作っておき、定数の読み出しのほうで番号を調べる。まだ作っていなければ `NameError` を出す。
- `to_ary` や `each` のように、定義があるかどうかで組み込みの動きが変わる名前（`ASKED`）、メソッドの一覧や書いた行を見せる名前（`HIDDEN`）、
  `method(:f)` で取り出した値（`CAPTURES`）があるファイルは断る。

ほかの案として、def の文を Lean の意味論に足すことも考えた。メソッド表が状態になり、これまでの定理の主張（表は動かない）が全部変わるので選ばなかった。
書き換えなら、効いている定義は1つの変数の値になり、仕様の証明では、その値の場合分けで済む（`Specs/SalePrice.lean`）。

### ほかの形

- `TopNamePass`: 組み込みと同じ名前のトップレベルの def（`size`・`call`・`raise` など）の名前を変える。レシーバのある呼び出しが、その def に届きうるファイルは断る。
- `EarlyNamePass`: トップレベルで、def より前に書いた、引数もレシーバもない呼び出しを `NameError` にする。
- `InheritedAliasPass`: 継承したメソッド、前に開いた本体のメソッド、`attr_reader` のメソッドへの `alias` を、写しの def にする。
- `GlobalAliasPass`: トップレベルの `alias $new $old` を消し、`$new` を `$old` と書く。組み込みの変数の名前と、別名の前の使用は断る。
- `BodyRescuePass`・`BodyParenPass`: クラスの本体の `rescue`・`ensure` を `begin` に、本体の文の `( … )` をそのまま並べる。
- `SingletonPass`（前からある段）: 途中の `def C.f`、トップレベルの `class << C`、`o = K.new(…)` の後の `def o.f` を読む。

## 結果

- 読み方が変わった Spinel のテストは 122 本で、全部「読めない」から「読める」へ。前から読めていたテストの AST は1つも変わらない。
  122 本の内訳は、一致 89、意味論の対象外 23、Lean の側で読めない 9、燃料切れ 1。不一致 0。
- `docs/coverage/spinel.md` は、この変更では作り直さない（docs/decisions/2026-12-24-conflict-free-layout-2.md）。

## 検査

- `make definition-check`（`harness/definition_check.rb`）: 条件・繰り返し・メソッドの中の def と class（`--kind dynamic`）、名前と別名（`--kind names`）の
  ランダムなプログラムを、書き換えの前後（CRuby）と意味論で比べる。書き換えない（断る）プログラムは数だけを出す。
- `tests/programs/`: `sale_price.rb`・`dynamic_definitions.rb`・`outside_definitions.rb`。

## 残り

- `private`・`undef` を、Ruby が中で呼ぶ名前（`initialize_copy`・`to_ary` など）に使う形
- 組み込みのクラス（`Integer`・`String` など）を条件つきで開く形、Struct や組み込みのメソッドの `[]`・`dup` の `alias`
- トップレベルの `self` を値にする形、条件つきの `include`・`prepend`、`method_added` などのフック
- クラスの本体の `rescue => e` のうち、`e` を後でも使う形
