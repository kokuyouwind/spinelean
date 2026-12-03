# 段階59: ブロックなしの `each_with_index` の Enumerator と、値を渡す `find_index(obj)`（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階58 の「次の候補」から、
証明の道具（段階55 の `PackSeqR`）がそのまま使える2つを選んだ。意味論・`harness/ast.rb`・凍結した主張は変えていない（証明を足しただけ）。
`chunk { }.each`（ブロックを覚える Enumerator）と Integer・String の Enumerator の result の補題は次に回した。

## ブロックなしの `each_with_index` の Enumerator

組み込みの配列・Range の `xs.each_with_index`（ブロックなし）は、Enumerable の本体（`enumrWrapM`）が `Enumerator.new(xs, :each_with_index, nil)` を作る。
その Enumerator の `%each_pack` は `xs.each_with_index { |x, i| yield [[x, i]] }` を呼ぶので、値を1つ渡すたびに組の配列 `[x, i]` を
**新しく**ヒープの末尾に置き、その番地を渡す。段階55 の `with_index` の Enumerator と同じく、値はヒープによる（`ewiR ys lo`: `i` 番目は
番地 `lo` 以上の新しい配列 `[ys[i], i]`）ので、ヒープが伸びてよい形の `PackSeqR` で表した。`with_index` と違って呼び出しは
`%each_pack` → 組み込みの `each_with_index`（`eachIdxO`）の1段なので、深さの余裕は 0 のまま。

- 組み込みの `each_with_index` の繰り返し（`eachIdxO`）に、途中で止まりうる形の補題がなかったので、`blockLoop_idx_stops` を足した。
  `i` 回目の値を「不変条件のもとで値の列 `ys` の `i` 番目」と書く一般の形にして、配列（ヒープの配列を読み直す `arrNext`）と Range
  （`rangeNext`）の両方に使った
- `%next_ok` は、配列なら覚えたメソッドが `each_slice`・`each_cons` でないことを見るだけなので、`each_with_index` でも nil（`arr_ewi_nextOk`）。
  Range は段階53 の `range_nextOkNil` がそのまま使える
- `ewiR` はヒープの末尾に足しても保たれる（`ewiR_mono`）ので、`xs.each_with_index.with_index(1)` のように重ねても段階55 の `wi_enum_src` が使える

## 値を渡す `find_index(obj)`

Enumerable#find_index は、値 `obj` を渡すと `x == obj` が真になる最初の要素の添字を返す（意味論の本体は `enumFindIndexM` の2つ目の枝。
比べ方は `Expr.opCall .eq` で、Comparable などの `==` も呼ぶ）。一般の仕様 `arr_find_index_val_call` は、比べ方（`binopM`）が状態を変えずに
`q x` を返すことを前提にした（ヒープのオブジェクトの `==` が状態を変えるときは対象外）。Integer の配列と Integer の値なら前提が
満たされる（`arr_find_index_int_call`）。添字 `%i` を1ずつ足すので、段階58 と同じく Spinel のモードでは要素の数が `2^63 - 1` より小さいことを前提にした。
Range・Hash の `find_index(obj)` は同じ形で示せるが、今回は Array だけにした。

## 証明したもの

| 定理 | 内容 |
| --- | --- |
| `blockLoop_idx_stops` | 組み込みの `each_with_index` の繰り返しの、途中で止まりうる不変条件（値の列を不変条件のもとで読む形） |
| `arr_ewi_packSeqR`・`range_ewi_packSeqR` | 配列・Range の `each_with_index` の Enumerator は `PackSeqR`（深さ 0、値 `ewiR`）を満たす |
| `arr_ewi_nextOk`・`arr_ewi_nextOkNil`・`arr_ewi_enum_src`・`range_ewi_enum_src` | Enumerator の状態から、`next`・`peek` の一般の仕様（段階55 の `enum_next_r` など）の前提が出る |
| `arr_each_with_index_enumr`・`range_each_with_index_enumr` | ブロックなしの `xs.each_with_index`・`(a..b).each_with_index` は、ヒープの末尾に位置 0 の Enumerator を作る |
| `arr_find_index_val_call`・`arr_find_index_int_call` | 組み込みの Array の `find_index(obj)` の一般の仕様と、Integer の配列の形 |
| `Specs.EachWithIndexEnum.idx_sum_call` | `tests/programs/each_with_index_enum.rb` の `idx_sum`（`xs.each_with_index` を `next` で最後まで回し `pair[0] * pair[1]` を足す）は、どんな Integer の配列でも `xs[0]*0 + xs[1]*1 + ...` を返し、出力を変えない |
| `Specs.EachWithIndexEnum.position_call` | 同じファイルの `position(xs, n)`（`xs.find_index(n)`）は、`n` と等しい最初の要素の添字（なければ nil）を返し、出力とヒープを変えない |

## まだないもの（次の候補）

ブロックを覚える Enumerator（`chunk { }.each`）、Range・Hash の `find_index(obj)`、Integer・String の Enumerator の StopIteration#result の補題、
Float の比較の推移律、`format` の `%e`・`%g`。
