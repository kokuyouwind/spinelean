# Object.new のあるファイルでも、凍結したオブジェクトへの書き込みを読む（2026-12-25）

## 背景

Spinel のテスト `ivar_only_nil_memo_value.rb` が、一致から対象外に変わっていた。

ユーザーのクラスの凍結したオブジェクトに書き込むと FrozenError になり、その文には受け手の `inspect` が入る。アドレスの入る表示は決められないので、
ファイルが文を読まないと言えるときだけ、決まった文字列で済ませている（2026-12-22-freeze.md）。ファイルに `def inspect` があれば、言えないとみなす。
Object.new の書き換えが足すクラス `Object__sr_new` に `def inspect` が付くようになり、作者の `inspect` と同じに数えていた。

## 決めたこと

`harness/ast.rb` の `exc_message_read?` は、次の `def inspect` を数えない。どちらも、呼ばれなくても出力が変わらない。

- 書き換えが足す `Object__sr_new` のもの（元の文面にはない）
- 引数がなく、本体が文字列のリテラル1つだけのもの

文を読むかどうかのほかの条件（`e.message` など）は変えない。

## 確かめたこと

- 凍結を使うテスト398本のうち、読み方が変わったのは7本。CRuby と違うものはない（5本は一致、2本は止まる前まで一致）
- `tests/programs/frozen_beside_object_new.rb` を足した
