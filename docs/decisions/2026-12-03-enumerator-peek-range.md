# 段階53: Enumerator#next・peek・rewind の一般の仕様と Range の Enumerator（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階52 の「次の候補」から、
`peek`・`rewind` の一般の仕様と、配列以外（Range）の Enumerator の `next` を選んだ。意味論・`harness/ast.rb`・凍結した主張は
変えていない（証明を足しただけ）。

## 証明したもの（`lean/SpinelSem/EnumPeekLemmas.lean`）

段階52 の `arr_enum_next` の証明が配列について使っていたのは、次の2つだけだった。

- `PackSeq ms c h a ys`: ヒープが `h` のとき、番地 `a` の Enumerator の `%each_pack` は値の列 `ys` を順にブロックに渡す
  （ブロックが不変条件を進めるか `break` で抜ける。段階45 の `EachStops` と同じ形）
- `NextOkNil ms h a`: `%next_ok`（`next` を意味論で扱えるかの検査）が nil を返し、状態を変えない

そこで、この2つを前提にした一般の仕様を示し、配列と Range に当てはめた。Enumerator の状態は
`EnumSt h a r m g i pk`（レシーバ `r` のメソッド `m`、引数 `g` を覚え、次に返す位置が `i`、`pk` は `peek` で覚えた値）と、
終わった印の立った `EnumDone h a r m g` で表す。

| 定理 | 前の状態 | 結果 | 後の状態 |
| --- | --- | --- | --- |
| `enum_next` | `EnumSt i none`、`i < ys.length` | `ys[i]` | `EnumSt (i+1) none` |
| `enum_next_end` | `EnumSt i none`、`ys.length ≤ i` | StopIteration | `EnumDone` |
| `enum_peek` | `EnumSt i none`、`i < ys.length` | `ys[i]` | `EnumSt i (some ys[i])` |
| `enum_peek_end` | `EnumSt i none`、`ys.length ≤ i` | StopIteration | `EnumDone` |
| `enum_peek_peeked` | `EnumSt i (some v)` | `v` | 状態は変わらない |
| `enum_next_peeked` | `EnumSt i (some v)` | `v` | `EnumSt (i+1) none` |
| `enum_next_done`・`enum_peek_done` | `EnumDone` | StopIteration | 状態は変わらない |
| `enum_rewind` | 覚えたものがある Enumerator（`EnumObj`） | self | `EnumSt 0 none` |

どれも、ローカル変数・出力・積んだ変数は変えず、ヒープは Enumerator の番地だけを書き換える（覚えたレシーバ・メソッド・引数はそのまま）。

当てはめ:

- 配列: `arr_enum_src`（`EnumObj h a (Array b) :each g` と配列の中身から `PackSeq`・`NextOkNil`）
- Range: `range_enum_src`（値の列は `rangeVals lo up x`、つまり `lo + i`）。`range_each_enumr` はブロックなしの `(lo..up).each` が
  位置 0 の Enumerator を作ること。`%each_pack` から Range の `each` への2段は `range_enum_pack_stops`、途中で止まる Range の `each` は
  `each_range_stops`（段階50 の `each_arr_stops` の Range 版）
- 例: `tests/programs/enum_range_peek.rb` の `twice_sum`（Range の Enumerator を `peek` と `next` で回し、`rewind` してから `next` で
  もう一度回す）は、どんな Range でも要素の和の2倍を返す（`Specs/EnumRangePeek.lean` の `twice_sum_call`）

## 決めたこと

- **一般の形は「値の列」を前提にする**: `next` の回し直し（`enum_scan`）は `%each_pack` が何を回すかを見ないので、
  覚えたメソッドごとの違いは `PackSeq` を示す補題（配列の `each`・Range の `each`）に閉じ込めた。ほかの Enumerator（Integer の
  `times`・`upto`、String の `each_char`、`with_index` で重ねたもの）も、`PackSeq` と `NextOkNil` を示せば同じ定理がそのまま使える
- **前提のヒープ**: `PackSeq`・`NextOkNil` はヒープを引数にとる。`next` のあとはヒープが変わる（Enumerator の番地だけ）ので、
  次の `next` の前に新しいヒープで示し直す。配列と Range では `EnumObj`（覚えたレシーバとメソッド）から出るので、`EnumSt` から
  `EnumSt.obj` でたどれる
- **`rewind` の前提**: メソッド表が `Enumerator#rewind` を定義していないこと（`NoDef`）。`EnumrFree`（段階52）は `rewind` を含まないので
  別にした。Range のブロックなしの `each` も同じく `NoDef ms "Range#each"`
- **`next_peeked` の Integer の範囲**: 回し直さないので値の列の長さを使わず、位置 `i + 1` が Integer に収まること（`Fits`）を前提にした

## まだないもの（次の候補）

Integer・String の Enumerator と `with_index` で重ねた Enumerator の `PackSeq`、値を使う位置の `loop`（`%loop_v`、StopIteration#result が
要る）、ブロックを覚える Enumerator（`chunk { }.each`）、組み込みの Array の `find`・`any?` の一般の仕様、Float の比較の推移律。
