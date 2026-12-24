# Struct のクラスメソッド、オブジェクトへの `def o.f`、トップレベルの `self`、演算子の `undef` を読む（2026-12-24）

## 背景

docs/decisions/2026-12-24-dynamic-definitions.md の後も読めない Spinel のテストのうち、可視性と `undef` が理由のものが 26 本、
`def o.f` とトップレベルの `self` が理由のものが 19 本あった。中身を読むと、`private def to_ary` のような可視性の形は1本ずつ違い、
まとまった本数があるのは、Struct のブロックの中の `def self.f`、`undef ==`、`main` の値、定数に入れたオブジェクトへの def だった。

## 決めたこと

`Eval.lean` は変えず、読む前の書き換えで読む。

### Struct・Data のクラスメソッド（`source_rewrite_record_class.rb` の RecordClassPass）

意味論の Struct のクラスは、クラスメソッドを持てない。同じ名前のモジュールに移し、`P.f` をそのモジュールの関数の呼び出しにする。

```ruby
Price = Struct.new(:yen, :tax) do             Price = Struct.new(:yen, :tax)
  def self.with_tax(yen) = new(yen, yen / 10)   module Price__sr_class; def self.with_tax(yen) = Price.new(yen, yen / 10); end
end
Price.with_tax(500)                           Price__sr_class.with_tax(500)
```

- `class << self` の def、クラスの外の `def P.f` も同じ。中の `self` は `P` に、レシーバのない `new` は `P.new` になる。
- レシーバが何かわからない `x.f` は、`x` が `P` と等しいかを見て分ける。答えるクラスがなければ NoMethodError を出す。
  その文面を読むプログラムでは、意味論の対象外として止める（CRuby の文面には番地が入る）。
- `P.members` は、書いてあるメンバーの配列にする。
- Struct の継承、クラスのインスタンス変数、`super`、Symbol で渡したクラスメソッドの名前があるファイルは断る。

ほかの案として、意味論の `ClassDef` で `struct` と `smethods` を両方使えるようにすることも考えた。Eval.lean を変えると全体ビルドと順番待ちが要る。
書き換えなら、関数の呼び出しの補題がそのまま使える（`Specs/TaxPrice.lean`）ので選ばなかった。

### 1つのオブジェクトに足すメソッド（SingletonPass）

`def o.f` を、`o` だけが持つクラスのメソッドにする前からの段を、定数（`NOON = Clock.new`）と `Object.new` に広げた。
足したクラスの名前が `o.class`・`inspect`・例外の文面から見えないようにする手続きを、`source_rewrite_hidden_class.rb` に分けた。

### トップレベルの self（`source_rewrite_main_self.rb` の MainSelfPass）

`main` を、`to_s` と `inspect` が `"main"` を返すクラスの1つのオブジェクトにし、グローバル変数に置く。オブジェクトは、クラスと def の後、
最初に動く文の前に作る。トップレベルの def の中の `self` は、その def をクラスの中から呼ばないときだけ同じ値に書き換える。

### 演算子の `undef`（UndefPass）

ファイルに書いたクラスでの `==`・`eql?`・`hash`・`to_s`・`inspect`・`<=>` の `undef` を読む。組み込みのメソッドが中で呼んでも NoMethodError になるので、
NoMethodError を出す def に書き換えられる。

## 結果

- 直前の変更と比べて、読み方が変わった Spinel のテストは 22 本。20 本が「読めない」から「読める」へ、2本は文の位置だけの違い。
  20 本の内訳は、一致 10、意味論の対象外 7、Lean の側で読めない 2、燃料切れ 1。不一致 0。
- Spinel が `undef` した比較の演算子や `==` を呼び続けるバグを見つけた（`tests/programs/spinel_bug_undef_operators.rb`）。
- `docs/coverage/spinel.md` は、この変更では作り直さない（docs/decisions/2026-12-24-conflict-free-layout-2.md）。

## 検査

- `make definition-check` に `--kind records`（Struct・Data のクラスメソッド）と `--kind objects`（`def o.f`・`main`・`undef`）を足した。
- `tests/programs/`: `tax_price.rb`・`record_class_methods.rb`・`singleton_objects.rb`・`main_object_first.rb`・`spinel_bug_undef_operators.rb`。

## 残り

- 可視性: `private def to_ary`・`private def to_hash`、開き直したクラスで可視性だけを変える形、`public :initialize`、`NameError#name`。
  どれも1〜2本なので見送る。
- Struct を継承したクラス、Struct の `alias x []`（合わせて 35 本ほど。多くは両方が理由になる）
- `def +`・`def <` などを定義してから `undef` する形、`size` という名前の Data のメンバー、`def k` と並んだ `def self.k`
