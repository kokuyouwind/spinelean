# `protected`・`private def f`・`private_class_method` を読む（2026-12-24）

## 決めたこと

意味論のメソッドには可視性がない。これまでは、引数のない `private` だけを読み、その名前を self 以外の受け手で呼ぶファイルは断っていた。
意味論（`Eval.lean`）は変えず、読む前の文面で可視性の印を消し、Ruby が断る呼び出しを NoMethodError を起こす式に書き換える
（`harness/source_rewrite_visibility.rb` の `VisibilityPass`）。

| 元の形 | 書き換えた形 |
| --- | --- |
| `private def f`・`private :f`・`protected`・`public :f`・`private_class_method :f` | 印を消し、`def` や `attr_reader` だけを残す |
| `x.f`（f が private） | `((t = x).is_a?(C) ? raise(NoMethodError, "private method 'f' called for …") : t.f)` |
| `x.f`（f が protected） | 上と同じ。クラスの中なら、self が C でないときだけ断る |
| `C.f`（f が private なクラスの関数） | `raise(NoMethodError, …)`。引数は先に評価する |
| `x.f += v`・`x.f` への `or` つきの代入 | 読み出しと書き込みのそれぞれに、上の検査を付ける |
| `x.respond_to?(:f)` | f が public でなければ `false` |

- 呼ぶ側のクラスから、いつも通ると文面でわかる呼び出し（`def same?(o) = v == o.v` の `o.v`）は書き換えない
- 下のクラスが定義し直して可視性を変えたときは、近いクラスから順に尋ねる

## 読まないもの

- 可視性を値として見るもの（`private_method_defined?` など。`ListPass` が答えられる形は別）と、`instance_exec` のように self を替えるもの
- `to_s`・`==`・`to_ary` のように、組み込みが中で呼ぶ名前を private・protected にするもの
- 使った後に開き直して可視性を変えるもの、上のクラスのメソッドの可視性だけを変えるもの
- `method_missing` があるファイル（private なメソッドの呼び出しが `method_missing` に行く）
- `e.name`・`e.receiver` で、断られた呼び出しの中身を読むもの

## 結果

前後の比較は、[クラスが自分で定義する `new`](2026-12-24-own-new.md) までの版が基準。Spinel のテストのうち 15 本が新しく読め、13 本が CRuby と一致、
2 本が意味論の対象外、不一致は 0。

ランダム検査は2つ流した。書き換えの前後を CRuby で比べる `make visibility-check` は、種を変えて書き換えた 4,049 本に違いがない。
CRuby と意味論を比べる使い捨ての検査も、読めた 643 本に違いがない。
