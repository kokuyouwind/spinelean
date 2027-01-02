# クラスの表の読み方で、例外の `receiver` などと Method の値に答える（2027-01-02）

決定の記録は [docs/decisions/2027-01-02-world-error-parts.md](../../decisions/2027-01-02-world-error-parts.md)。

## 補題と定理

足していない。

## 主張の変更

なし。

## 意味論の範囲

どれもクラスの表を使う読み方だけ。

- NameError・NoMethodError・KeyError・FrozenError の `name`・`receiver`・`args`・`key` と、それを渡す `new`。組み込みのメソッドの中で起きたものと、
  String で渡した名前は対象外
- トップレベルの `include`・`private`・`public`・`define_method`
- `bind_call`・`super_method`・`original_name` と、組み込みのメソッドを取り出した Method の呼び出し

## 信頼する基盤

`harness/world_prelude/struct.rb` の2つの NameError が、名前と受け手を持つようになった。ほかは変わらない。
