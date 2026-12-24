# 名前を渡す inject と、ブロックなしの find・sort_by など（2026-12-24）

## 決めたこと

読めるのに意味論の対象外で止まる Spinel のテストは、[2026-12-24-binary-keys-symbols](2026-12-24-binary-keys-symbols.md) の後で 1,850 本ある。
このうち `Eval.lean` を変えずに読める形を、本数の多いものから2つ選び、読む前の[書き換え](2026-12-23-source-rewrite.md)で読む。

| 書いた形 | 書き換えた形 |
| --- | --- |
| `xs.inject(:gcd)` | `xs.inject { \|a, b\| a.gcd(b) }` |
| `xs.inject(i, op)` | `op` が Symbol か String でなければ TypeError。そうでなければ `xs.inject(i) { \|a, b\| a.public_send(op, b) }` |
| `xs.inject(*as)` | `as` の長さが 1 か 2 なら上のどちらか。ほかは ArgumentError |
| `xs.find`・`xs.sort_by` など | そのメソッドを呼ぶ `each` を持つクラスを作り、そのオブジェクトの Enumerator にする |
| `bag.each_slice(2)` など（`bag` は Enumerable を include したクラス） | 同じ |

実行時に名前が決まる `public_send` は、[SendPass](2026-12-24-runtime-send.md) が名前ごとの呼び出しに分ける。
`inject(:+)` のように演算子を直接書いた形は、これまでどおり `CallPass` が読む。

## 書き換えない形

- `find`・`index`・`take_while` などの Enumerator を、`to_a`・`first`・`next` などで回す形。これらのメソッドは、ブロックの値を見て止まる。
  CRuby の `to_a` はブロックから nil を返すが、意味論の Enumerator は集めた配列を返すので、`[3, 1, 2].find.to_a` が `[3]` になってしまう。
  `each`・`with_index` のように、書いたブロックの値をそのまま返す回し方だけを読む
- `inject`・`reduce` を自分で定義しているファイルの、名前を渡す形
- ブロックなしの形と同じ名前を、`attr_reader`・`alias`・`define_method` などで定義しているファイル

- `inspect` を呼ぶか、組み込みのクラスの `each` を定義し直すファイルの、ブロックなしの形。`size` を呼ぶファイルでは、`sort_by` のように `size` が nil でないものを読まない
- `to_str` を書くか、`class Array` を開き直すファイルの、名前が実行時に決まる `inject`（名前でない値は `to_str` で直すため）

作った Enumerator を `p` で表示すると、意味論の対象外で止まる。

## 結果

前に一致していなかった 11,802 本のうち、24 本が新しく一致した。前に一致していたものの悪化は 0 本。
（対象外からの 23 本と、読めなかった 1 本）

| | 前 | 後 |
| --- | --- | --- |
| 対象外で止まる | 1,850 | 1,826 |

## 残り

| 理由 | 本数 | `Eval.lean` |
| --- | --- | --- |
| オブジェクトを端に持つ Range | 47 | 要る |
| 同一性を持たない String の `frozen?` | 43 | 要る |
| `equal?` | 43 | 要る |
| 大きい Rational | 36 | 要る |
| リテラルの String への `<<` | 35 | 要る |
| `sum` の数でない要素 | 17 | 要る |
| `while` の中の、範囲を越える整数 | 17 | 要る |
| ASCII だけの String の `encoding` | 16 | 要る |
| メソッドの外の `self` | 16 | 要らない |
| ブロックなしの `each_byte`・`each_value`・`transform_keys!` など | 約 20 | 要らない |

## 確かめ方

- `harness/source_rewrite_check.rb`: Spinel のテストと `tests/programs` の約 1.8 万本を全部流した。書き換えの前後が違った7本を直し、この2つの段で文面が変わる 210 本を流し直して、違いがないこと
- `harness/enum_name_check.rb`: 書き換えの前後を CRuby で比べる 600 本（シード3つで計 1,800 本）と、CRuby と意味論を比べる 160 本（500 本でも確かめた）
- `tests/programs/inject_names.rb`・`blockless_enumerators.rb`・`blockless_own_enumerators.rb`・`common_divisor.rb`
- 仕様: `lean/SpinelSem/Specs/CommonDivisor.lean`

`FoldPass`（[2026-12-24-array-pack](2026-12-24-array-pack.md)）も名前を渡す `inject` を読む。`InjectPass` を先に使い、読まずに残した形だけを `FoldPass` が読む。
読めるファイルに当てる段（`SourceRewrite.fill`）からは `FoldPass` を外した。`ast.rb` が名前を渡す `inject` を見つけて、全部の段を当てて読み直す。

## 見つけた Spinel の違い

名前でない値を渡す `inject(nil)` は、要素が2つ以上なければ、CRuby では TypeError、Spinel では最初の要素か nil になる。
