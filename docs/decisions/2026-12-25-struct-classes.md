# `Struct` を継承するクラスと、開き直した `Struct` を読む（2026-12-25）

## 決めたこと

意味論（`Eval.lean`）の Struct は、名前のついたメンバーの並びとして扱う。`class Opts < Struct` のように Struct そのものを継承する形、
`Struct.new` の値を引数や変数に入れる形、メンバーのメソッドを定義し直して `super` で呼ぶ形は、読めなかった。

読む前の書き換え（[2026-12-23-source-rewrite.md](2026-12-23-source-rewrite.md)）の最後に、段を1つ足す。Struct をふつうのクラスに書き換える
`StructBasePass`（`harness/source_rewrite_struct_bases.rb`）。意味論は変えない。

```ruby
Span = Struct.new(:low, :high) do
  def width = high - low
end
```

```ruby
class Struct__sr_base
  include Enumerable
  def ==(o) = …          # 使うメソッドだけ。harness/library_sources/core_struct.rb
end

Span = Class.new(Struct__sr_base) do
  attr_accessor :low, :high
  def initialize(*v) = …
  def width = high - low
end
```

この段は、ほかの書き換えだけでは読めないファイルにだけ使う。これまで読めていたファイルの読み方は変わらず、証明のある Struct の仕様もそのまま残る。

- メンバーの値はインスタンス変数に入れる。親のクラスのメソッド（`==`・`to_a`・`each`・`inspect`・`dig`・`deconstruct_keys` など）は、クラスごとに作る
  `__sr_get(i)`・`__sr_put(i, v)` で読み書きする
- 定義し直したメンバーのメソッドも、`super` も、クラスの継承の意味論がそのまま扱う
- `Struct` を開き直して足したメソッドは、親の代わりのクラスに入る
- `class R < Opts.new(:x)` は、メンバーのメソッドを持つクラスを間に1つはさむ

## 書き換えないとき

- メソッドやインスタンス変数の一覧、上のクラスを見るもの（`instance_methods`・`superclass`・`Marshal` など）がある
- `pp`・`display` を使う。`pp` は長い値を折り返し、定義し直した `inspect` を使わない
- メンバーの名前が `each`・`class`・`hash` など、親のクラスのメソッドが呼ぶ名前
- `Struct.new` のブロックの中の `def` が、メンバーのメソッドを `super` で呼ぶ（CRuby では `NoMethodError` になる）
- `new` や `[]` に別名をつける、名前が実行時に決まる `respond_to?` がある、メンバーのメソッドを `method` で値にする

## 仕様

`tests/programs/span_record.rb`（`lean/SpinelSem/Specs/SpanRecord.lean`）。書き換えて読んだ Struct について、`width` が上の端と下の端の差を返すこと、
`stretch(n)` が同じオブジェクトの上の端だけを n 増やすこと、そして `stretch(n)` の後の `width` がちょうど n 増えることを証明した。

生成する Lean のコードには、書き換えが足した `==` の定義も入る。`spinel-sem lean-src` が、メソッドの名前 `==` を受け付けるようにした。

## 結果

`harness/coverage.rb spinel`。`Struct` が出てくるテスト 660 本を、この段があるときとないときで比べた。

| 結果 | 本数 |
|---|---:|
| 読めない → 一致 | 35 |
| 読めない → 意味論の対象外 | 15 |
| 読めない → 燃料切れ | 2 |
| 読めない → 期待する出力が CRuby と違うと印のあるテスト | 2 |
| 一致しなくなったもの・不一致 | 0 |

残りの 606 本は変わらない。

## 確かめ方

- `harness/struct_base_check.rb`（`make check` の `struct-base-check`）。Struct の定義の形、メンバーの定義し直し、継承、使い方を組み合わせたプログラムを作り、
  書き換えの前後を CRuby で比べる
- `harness/source_rewrite_check.rb --structs`。テストプログラムを、この段だけで書き換えて、前後を CRuby で比べる。`Struct` の出てくる 1,160 本のうち
  665 本が書き換わり、次の2つの形の4本を除いて違いはない。どちらも意味論では止まり、違う値は出ない
  - 自分を中に持つ Struct どうしの `==` と `hash`。意味論では燃料切れ
  - `dig` のないオブジェクトまで進む `dig`。CRuby は `TypeError`、意味論は対象外
- `tests/programs/struct_classes.rb` を CRuby・Spinel・意味論で比べる

## 残したもの

- `class << S; alias make new; end` のように、`new` に別名をつける形
- メンバーの名前が `each` や `size` など、Struct がすでに持つ名前の形
