# Object.new のあるファイルでも、凍結したオブジェクトへの書き込みを読む

docs/decisions/2026-12-25-frozen-beside-object-new.md

## 補題と定理

なし。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。

## 信頼する基盤

`harness/ast.rb` が「FrozenError の文を、プログラムが値として読まない」と決める条件を変えた。書き換えが足す `Object__sr_new` の `inspect` と、
文字列のリテラルだけを返す `inspect` は、数えない。
