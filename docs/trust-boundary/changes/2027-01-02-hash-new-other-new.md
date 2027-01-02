# ほかのクラスの new と Hash.new の lambda（2027-01-02）

決定の記録: [2027-01-02-hash-new-other-new.md](../../decisions/2027-01-02-hash-new-other-new.md)

## 補題と定理

変更なし。

## 主張の変更

なし。

## 意味論の範囲

変更なし。

## 信頼する基盤

- `harness/source_rewrite_proc_values.rb`: `Hash.new(&lambda)` の引数の数の確認は、`Hash.new` を置き換えうる `new` の定義があるときだけ飛ばす。
  前は、ほかのクラスの `new` があるだけで飛ばしていた。`Hash` という名前が別のクラスを指しうるファイルでは、どの `new` も数える
