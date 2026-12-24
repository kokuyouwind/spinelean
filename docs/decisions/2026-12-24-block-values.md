# 中身のわからない値を `&` で渡す形を広げる（2026-12-24）

## 決めたこと

[前の変更](2026-12-24-instance-exec.md)で、`xs.map(&f)` は `f` が Proc なら `xs.map { |x| f.call(x) }` として読めるようになった。
同じやり方を、次の形に広げる。どれも `Eval.lean` は変えず、実行時に値のクラスを見て呼び分ける式に読む（`harness/ast_block_pass.rb`）。

| 形 | 読み方 |
| --- | --- |
| `xs.map(&k)` の k が nil | ブロックなしの呼び出し |
| k が Hash | `xs.map { \|x\| k[x] }` |
| k が Symbol | `xs.map { \|x\| x.名前 }`。名前の候補は、ファイルに書いてある Symbol と文字列（24 個まで）。実行時の値がどれでもなければ対象外で止まる |
| `fetch`・`delete`・`zip`・`to_h`・`fill`・`gsub`・`each_with_index` など | ブロックに渡る値の数を、メソッドと受け手のクラスの表で決める |
| `size`・`first`・`push` など、ブロックを使わないメソッド | ブロックなしの呼び出し |
| `tap`・`then` | 受け手を渡して k を呼ぶ |
| `v.f(&k)` の f が、yield でブロックを呼ぶ自作のメソッド | `v.f { \|x\| k.call(x) }`。yield で渡す値の数が1つに決まる def だけ |
| `v.f(&k)` の f が `&blk` を受け取る自作のメソッドで、k が Symbol・Hash | Proc にして渡す。blk をいつも値1つで呼ぶ def だけ |
| `v.each { … }` の each を、このファイルのクラスが `&blk` つきで定義している | 実行時に受け手のクラスを見て、組み込みの値と yield で呼ぶクラスにはブロックのまま、`&blk` を受け取るクラスには Proc にして渡す |
| `h.merge(o, &b)`・`merge!`・`update` | b が Proc なら、b を呼ぶブロックを書いた呼び出しに書き換える（`harness/source_rewrite_forms.rb`） |

`Array#to_h` と `zip` は、引数が2つ以上の lambda を渡したときだけ、渡す配列を分解する。CRuby の決まりなので、実行時に `arity` を見て同じにする。

## 読まないとき

- 名前が実行時に決まる `o.__send__(m, *a, &b)` と、計算した名前の Symbol
- yield で渡す値の数が場所で変わるメソッド、中で `super` を呼ぶメソッド
- Hash の `each`・`map` などに lambda を渡す形（渡る値の数が、Hash のメソッドの作りで変わる）
- Proc・Symbol・Hash・nil のどれでもない値。CRuby は `to_proc` を呼ぶか TypeError にする

## 確かめ方

- `harness/block_value_check.rb`（`make check` の `block-value-check`）: 受け手と渡す値をランダムに組み合わせ、CRuby と意味論で比べる。
  `to_h` と `zip` に引数2つの lambda を渡したときの誤りは、これで見つけて直した
- `tests/programs/block_values.rb`・`tests/programs/price_table.rb`

## 見つけた Spinel との違い

- `[[1, 2], [3, 4]].to_h(&f)`・`[1, 2].zip([3, 4], &f)` の f が引数2つの lambda のとき、CRuby は配列を分解して渡し、Spinel は ArgumentError にする
