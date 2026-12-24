# 中身のわからない `&k` を渡せる形を広げる（2026-12-24）

## 決めたこと

[2026-12-24-block-values.md](2026-12-24-block-values.md) の残りのうち、受け手のクラスや Proc の引数の数を実行時に見れば決まるものを、
同じ場所（`harness/ast_block_pass.rb`）で読む。`Eval.lean` は変えない。
はじめは評価器が Proc を直接受け取るようにする予定だった。残りのテストを1本ずつ見ると、多くは読み方を足すだけで足りた。

| 形 | 読み方 |
| --- | --- |
| ブロックに渡す値の数が場所で変わる・`yield(*xs)` のメソッド | 引数が2つの proc には2つ、1つか0の proc には1つの引数で受け取って渡す |
| `Enumerator` と、`Enumerable` を include したクラス | 同上。ファイルの `each` がどれも値を1つだけ渡すなら、lambda と Symbol も渡せる |
| `Hash#each`・`map` などに渡す lambda | 組の配列を1つ渡す。`map`・`collect`・`find`・`detect` は、引数が2つの lambda にだけキーと値を分けて渡す |
| `chunk`・`chunk_while`・`slice_when` | Proc を、ブロックを覚える内部のメソッドに渡す |
| `grep`・`grep_v`・`bsearch_index`・`codepoints`・`Mutex#synchronize` | 渡る値の数を表に足す |
| 表にない組み込みのメソッド | `k` が nil のときだけ、ブロックなしの呼び出しにする |

引数の数に合わせて受け取ってよいのは、proc が、足りない値を nil にし、余った値を捨てるため。
`|x,|` は引数の数が1でも配列を分解するので、ファイルにこの形があるときは使わない。
lambda は数が違うと例外になるので、渡る値の数がわかるときだけ読む。

`min`・`max`・`minmax` は、`k` が nil でこのファイルが `<=>` を定義していれば、意味論の対象外で止める。CRuby は `[x, y].min` と直接書いたときだけ
`<=>` を逆の順に呼び、意味論はいつもその順で呼ぶため。

## 結果

Spinel のテストのうち読み方が変わる 326 本を、変更の前後で比べた。一致は 151 本から 169 本に増えた。
一致しなくなったものと、結果が CRuby と違うものはない。

## 確かめ方

- `harness/block_value_check.rb`（`make check` の `block-value-check`）: 上の形を、受け手・メソッド・渡す値に足した
- `tests/programs/block_values_more.rb`・`tests/programs/block_values_enumerable.rb`

## 残り

- `Hash#merge`・`merge!`・`minmax_by`・`Class#new`・`instance_exec` に渡す形。1〜3本ずつ形が違う
- ファイルに書いていない名前の Symbol
