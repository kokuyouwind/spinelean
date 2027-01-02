# かっこで囲んだ配列の min・max の順（2027-01-02）

決定の記録: [2027-01-02-walk-literal-order.md](../../decisions/2027-01-02-walk-literal-order.md)

## 補題と定理

変更なし。

## 主張の変更

なし。

## 意味論の範囲

変更なし。

## 信頼する基盤

- `harness/source_rewrite_range_walk.rb`: `([x, y]).max` のようにかっこで囲んだリテラルを、Range でない値として扱い、書き換えない。
  前は `<=>` を呼ぶ順が CRuby と逆になった。`M::R` と、ファイルが自分で定義した `to_a` などの戻り値は、Range かもしれない値として扱う
