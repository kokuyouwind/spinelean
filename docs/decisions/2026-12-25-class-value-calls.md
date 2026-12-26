# クラスの値に、ブロックを渡して関数を呼ぶ・`k[...]`・`k.members`（2026-12-25）

[2026-12-23-class-hooks.md](2026-12-23-class-hooks.md) と [2026-12-25-missing-methods.md](2026-12-25-missing-methods.md) の続き。
`[Cash, Card].each { |way| way.charge(500) { |a, b| a + b } }` のように、クラスを変数に入れて使う形のうち、対象外で止まっていたものを読む。

## 1. やり方

レシーバがクラスの値のとき、動かす時点でその値からクラスがわかる。そこで `invokeO` の最後の枝（どの定義も組み込みも当たらなかったとき）で、
`classCallO` がメソッド表から `C.f` を探して呼ぶ。見つからなければ、これまでどおり `missingCall` に進む。前に値が決まっていた呼び出しは、
この枝に来ないので変わらない。

文面からクラスの候補を並べて振り分ける書き換え（`ClassValueCallPass`）は、候補の外の値で対象外にしていた。いまは、その最後の枝でも
`k.f(...) { }` をそのまま意味論に渡す。

## 2. 足したもの

`k` はクラスの値。

| 形 | いま |
| --- | --- |
| `k.f(...) { }`・`k.f(..., &p)`（`f` は `def self.f`。親から継承したものも） | その関数を呼ぶ。ブロックの中の `break`・`next` も効く |
| `k.new(...) { }`・`k.new(..., &p)` | `initialize` にブロックを渡して作る |
| `k[...]` | `def self.[]` があればそれを呼ぶ。Struct・Data なら作る。`Array`・`Hash` なら組み込みと同じ |
| `k.members` | Struct・Data のメンバーの名前の配列 |
| `k.new(...)`（`k` は Array・Hash・String・例外のクラス） | `Array.new(n, v)`・`Array.new(ary)`・`Hash.new(0)`・`String.new(s)`。例外のクラスに2個以上渡すと ArgumentError |
| `k.frozen?` | false（クラスを `freeze` する形は対象外のまま） |

`Hash.new` の既定値は、書き換えられない値（Integer・Symbol・nil など）だけ。

## 3. 確かめ方

- `harness/class_call_check.rb`（`make check` の `class-call-check`）: クラスを配列に入れてブロックの引数で受け、上の形で呼ぶプログラムを
  乱数で作り、CRuby・Spinel・意味論を比べる
- `tests/programs/class_value_calls.rb`・`record_class_values.rb`・`turned_shapes.rb`
- クラスの値で止まっていた Spinel のテスト 77 本のうち、一致は 22 本から 48 本になった。違う結果になったものはない
- 前から一致していた Spinel のテスト 7,923 本は、7番目のまとめの書き換えを入れた木で全部一致のまま（2026-12-25-numeric-edges.md の変更も一緒に確かめた）

## 4. 残り

1〜5本ずつの別の形。

- ブロックを `yield` だけで使う関数に、`&p` で Proc を渡す形
- `k.new(a: 1)`（呼び先が決まらないキーワード引数）
- `freeze` したクラス、`k.exception`、`k.class_eval { }`、組み込みのクラスとの `<`
- `k.new { }` で、ファイルの中に Struct などブロックを使わない形のクラスもあるとき

## 5. いっしょに直した誤り

`harness/rewrite_mix_check.rb` が見つけた、前からあった誤り。どれも読み取り（`harness/`）の側で、意味論は変えていない。

- ファイルの中のクラスも `chunk`・`chunk_while`・`slice_when` を持つと、配列に呼んだときのブロックが、外の変数を nil として読んだ
  （`tests/programs/chunk_own_name.rb`）
- 本体のある例外クラスと、クラスを足す書き換え（ブロックなしの `map!` など）が重なると、読む途中で落ちた
  （`tests/programs/error_body_with_map_bang.rb`）
- 既定値のブロックを持つ Hash を使うファイルで、`h.to_proc.parameters` が `[[:req, :k]]` になった（CRuby は `[[:req]]`）。
  `parameters` を聞くファイルでは、この書き換えをしない
- Struct を継承したクラスのあるファイルで、文字列の `s[/…/]` のあとの `$1` が、前の値のままになった（`tests/programs/struct_last_match.rb`）
- `to_ary` を書いたクラスのあるファイルで、`xs.each.with_index(1).each { |x, i| … }` の i が nil になった（`tests/programs/to_ary_indexed_each.rb`）。
  番号をつけた Enumerator を変数に入れるファイルは、この書き換えをしない
- `$1` を読むファイルで、自作のクラスの `byterindex`・`slice!` などに正規表現を渡すと、文字列のメソッドと取り違えて NoMethodError になった。
  受け手が文字列のリテラルでなければどちらか決まらないので、この書き換えをしない（`tests/spinelean/own_byterindex.rb`）
- 自作の `with_index` などと `to_ary` が同じファイルにあると、ブロックの引数が分かれずに nil になった。値を2つずつ渡す Enumerator か
  決まらないので、この書き換えをしない（`tests/spinelean/own_with_index.rb`）
- 自作のクラスの関数 `upcase` などに `:turkic` を渡すと、CRuby モードで内部の印 `:"%turkic"` が届いた（`tests/programs/own_upcase_turkic.rb`）
- 例外の文を作るために受け手の種類を調べるとき、受け手の自作の `==` を呼んで、余分な出力が出た。`is_a?` で調べる形にした
