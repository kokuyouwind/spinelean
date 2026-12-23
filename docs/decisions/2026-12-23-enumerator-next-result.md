# 残っていた CRuby との食い違い3件を直す（2026-12-23）

Spinel のテストの集計（docs/coverage/spinel.md）で「不一致」に残っていた3本を調べた。どれも意味論の誤りだった。

| Spinel のテスト | 原因 | 直し方 |
| --- | --- | --- |
| stop_iteration_result_root | `items.map` の Enumerator を `next` で回す途中で配列を `clear` すると、StopIteration の `result` が `[]` になっていた（CRuby は `[nil]`） | 下の「Enumerator の `next`」 |
| slice_bang_frozen_huge | `slice!(i, n)` の `i + n` が long をあふれるとき、長さを配列の端で切っていた | ArgumentError `array size too big`。凍結した配列なら FrozenError が先 |
| string_conformance_batch3 | `"a" + true` のメッセージに、値の名前 `true` でなくクラスの名前 `TrueClass` を書いていた | true・false は値の名前で書く |

PR #480 で見つかった `0.3.modulo(Rational(1, 4))` の TypeError は、2026-12-23-cruby-mismatches.md の修正で直っていた。

## Enumerator の `next`

意味論の `next` は、覚えたメソッドを最初から回し直し、`@%pos` 番目の値で止める。CRuby は Fiber で続きから回す。途中で配列が変わらなければ
同じ値になり、`each` のように値を集めないメソッドは、変わっても同じになる。集めた値や、渡した値を結果に使うメソッドでは違ってくる。

配列の Enumerator の作り方（`map`・`reject`・`map.with_index` など）と、途中での書き換え方（`clear`・`pop`・`push`・`a[0] = 7` など）を
総当たりで 960 通り作り、CRuby と比べた。91 通りが黙って違う値を返していたので、同じ原因のものを一緒に直した。

| メソッド | 違いの原因 | 直し方 |
| --- | --- | --- |
| 配列の `map`・`collect`・`flat_map` | 結果は渡した値ごとの nil だが、回し直すと残った要素の分しか集まらない | 配列が `@%pos` より短くなったら終わりにして、`[nil] * @%pos` を `result` にする（`enumrMapEndE`） |
| 上を重ねたもの（`map.with_index`・`each.map` など） | 同じ | 前の `next` より配列が短くなったら意味論の対象外（`enumrArrLenE`） |
| `reject`・`min_by`・`max_by` | 渡した値そのものが結果に残るが、回し直すといまの配列の値になる | 最初の `next` の後に配列が変わったら意味論の対象外（`enumrArrSnapE`） |
| `combination`・`permutation` など | CRuby は始めに配列を写してから回す | 同じ |

「変わったか」は、要素が同じ番地か同じ値かで調べる（`nil.%conv("%same_elems", a, b)`）。`==` では、`1` を `1.0` に置き換えたことを見逃し、
利用者が定義した `==` も呼んでしまう。

直した後は 960 通りのうち一致が 302、対象外が 643、読めないものが 15 で、違う値になるものはない（前は一致 359・食い違い 91・対象外 495・
読めないもの 15）。一致していたのに対象外になった形が 66 通りある。たとえば `reject` を回す途中で `push` したもの。渡し終えた要素だけを
比べれば残せるが、外側の Enumerator が持つ位置を内側に伝える必要があり、見合わない。

## 残っている違い

`e = a.map` を直接 `next` で進めた後に、同じ `e` から作った `e.with_index` も `next` で回し、途中で `a` を短くする形では、`with_index` の側の
`result` が違いうる。内側の `e` には、自分が聞かれたのか外側から聞かれたのかが分からないため。

## Spinel との差

`a.each.map` の `next` は、Spinel では作ったときの配列を回し、`result` も要素の配列になる。既に下書きのある
2026-12-03-enumerator-next-live-array と 2026-12-03-stop-iteration-result-map と同じ原因なので、新しい下書きは作らない。

## 集計

`harness/coverage.rb spinel`（16,921 本）の不一致は 3 本から 0 本になった。一致は 3418 本から 3422 本に増え、意味論の対象外は 1835 本のまま。
