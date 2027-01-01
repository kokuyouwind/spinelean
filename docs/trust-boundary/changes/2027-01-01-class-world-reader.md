# 読めないプログラムを、クラスの表を使う読み方で動かす（2027-01-01）

決定の記録は [docs/decisions/2027-01-01-class-world-reader.md](../../decisions/2027-01-01-class-world-reader.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` の `%world` の操作（クラスの表）だけを変えた。いまの読み方のプログラムは `%world` を呼ばないので、動きは変わらない。

- CRuby に合わせて直したもの: 上のクラスにあるモジュールを `include`・`extend` で重ねない。`alias` の `owner`。可視性だけを変えたメソッドの本体は、
  呼ぶときに上のクラスから探す。例外の文面に出るオブジェクトの `@a`。循環する `include`・`prepend` の ArgumentError。本体が例外で終わったときの
  可視性の戻し方。`exception` に渡したキーワードは Hash として `initialize` に渡る。`module_function` は、可視性だけを変えた行なら上のモジュールにある
  本体を写す。`method_defined?(名前, true)` は上書きしたメソッドを呼び直さない。例外の `inspect` は、プログラムが定義した `name` を使わない
- 対象外で止めるもの: 取り出してある Method の元のメソッドの再定義、複数の名前を渡した `remove_method`・`undef_method` の途中の失敗、
  メソッドや定数の一覧の並びによる結果、`%w:` で始まる String の表示、
  同じモジュールが2度出る並びが途中で変わったときの `super`、例外が入った配列の `inspect` の一部、Range の展開など

## 信頼する基盤

次が増えた。`bin/spinelean run` と `harness/coverage.rb` だけが使い、**定理の対象の AST（`bin/spinelean add`）には使わない。** だから、いまある定理が
信頼するものは増えていない。

- `harness/world_reader.rb`: Prism の木から、クラスの表を使う AST を作る。文面の書き換え（`source_rewrite*.rb`）は通さない
- `harness/world_prelude/*.rb`: `Struct`・`Data`・`Enumerable`・`Forwardable` を Ruby で書いた前置き。組み込みと同じに動くことを信頼する
- `harness/class_world.rb`: いまの読み方で最後まで動かないプログラムだけを読み直す

確かめているのは `harness/world_check.rb`（`make check` の `world-check`）。テストプログラム集の8本に1本と、クラスの仕組みをランダムに組み合わせた
プログラムを、この読み方で動かして CRuby と比べる。この検査は Spinel とは比べない。Spinel との比較は、`bin/spinelean run` がファイルごとに行う。
