# 保存した Enumerator の代わりのクラスの名前を変える

関係する決定: docs/decisions/2026-12-26-made-class-names.md

## 主張の変更

変えていない。`Specs/NumberLines.lean` と `FromRuby/NumberLines.lean` は、生成されたクラスの名前だけが変わる。

## 信頼する基盤

- `harness/source_rewrite_stored_enums.rb`: 代わりのクラスの名前を `Stored__sr` から `Stored__sr_v` にした。このクラスにないメソッドを
  `&:sym` で呼ぶと、前は NoMethodError になっていた。いまは意味論の対象外で止まる
