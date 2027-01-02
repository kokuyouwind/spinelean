# クラスの表の読み方で、外から来る値と組み込みのクラスの作り方に答える（2027-01-02）

決定の記録は [docs/decisions/2027-01-02-world-outside.md](../../decisions/2027-01-02-world-outside.md)。

## 補題と定理

足していない。

## 主張の変更

なし。

## 意味論の範囲

どれもクラスの表を使う読み方だけ。

- Hash の既定値のブロック、Hash・String・Array の `initialize`、`Time.at`・`Time.utc`・`Time.gm`（整数だけ）、`Regexp.new`、`BasicObject.new`、
  小数と有理数を渡す `Rational`・`Complex`、`Integer`・`Float` の `exception:`
- 取り出した組み込みのメソッドを後で定義し直す形と、NameError・KeyError などの `ancestors` は対象外

## 信頼する基盤

- `harness/world_outside.rb`（新しい）: ENV と `RUBY_ENGINE` などの読み方を決める
- `harness/world_prelude/env.rb`（新しい）: ENV のメソッドのうち、`harness/library_sources/env.rb` と違うもの
- `harness/world_reader.rb`: 意味論の例外の表にない例外のクラスを、先頭で作る
- `harness/class_world.rb`: 環境変数と処理系の名前を、いまの読み方と同じ `SpinelAst.with_input` で入れる
