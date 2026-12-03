# 段階71: 組み込みの Range・Hash の take_while・drop_while と Range の find_index(obj)（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階70 の「次の候補」から、
組み込みの Range・Hash の `take_while`・`drop_while` と、値を渡す `find_index(obj)` の Range 版を選んだ。意味論・`harness/ast.rb`・
凍結した主張は変えていない（証明を足しただけ）。

## 証明したもの（`lean/SpinelSem/RangeHashWhileLemmas.lean`）

組み込みの Range・Hash の `take_while`・`drop_while`・`find_index` は、Enumerable の本体（`builtinEnumTable` の `Range#take_while` など）が
動かす（Array の `take_while`・`drop_while` は段階68 の自前の本体）。本体の `self.each { ... }` は、Range なら組み込みの `Range#each`
（途中で止まる `each_range_stops'`）、Hash なら `%each_assoc`（`each_assoc_stops`）になる。

| 定理 | 主張 |
| --- | --- |
| `range_take_while_call` | ブロックが（ヒープの末尾が伸びていても）状態を変えずに要素 `v` について `q v` を返すなら、結果は `(rangeVals lo up x).takeWhile p` の新しい配列（番地はいまのヒープの長さ）。ほかの状態は変えない |
| `range_drop_while_call` | 同じ前提で、結果は `(rangeVals lo up x).dropWhile p` の新しい配列。印 `%f` が立ったあとはブロックを呼ばない |
| `hash_take_while_call`・`hash_drop_while_call` | ブロックが組 `[k, v]` の配列について状態を変えずに `q k v` を返すなら、結果は新しい配列で、その中身は `es.takeWhile`・`es.dropWhile` の組を順に表す（`HashPairs`）。状態はヒープの末尾が伸びるだけ |
| `range_find_index_val_call` | 値を渡す `find_index(obj)`: 各要素 `w` で `w == obj` が状態を変えずに `q w` を返すなら、`q w` が真になる最初の添字（なければ nil） |
| `range_find_index_int_call` | Integer の `n` なら、`n` が範囲の中にあるとき `n - lo`、なければ nil |

- 添字 `%i` を数える `find_index` だけ、Spinel のモードでは範囲の長さが `2^63 - 1` より小さいことを前提にする。`take_while`・
  `drop_while` は数を数えないので、この前提は要らない
- Range のブロックの前提は「ヒープの末尾が伸びていても同じ値を返す」形にした（結果の配列を先に作るので、ブロックを呼ぶときの
  ヒープは元のヒープの末尾に結果の配列が足されたもの）

## 決めたこと

- **Hash の結果の中身は「組の配列の番地」で言う**: Hash の `take_while` の結果の要素は、`%each_assoc` が組ごとに作った配列 `[k, v]`
  そのもの（CRuby も同じ配列を集める）なので、値は番地になる。`HashPairs lo h vs kvs` を「`vs` の要素は順に番地 `b`（`lo` より後ろ）で、
  ヒープ `h` のその番地の配列の中身が `kvs` の組」と定義した。番地が結果の配列（`lo`）より後ろにあることを含めたので、結果の配列に
  `<<` で書き足しても、`each` の数を戻しても、性質が保たれる（`HashPairs.set`・`HashPairs.mono`）
- **Range の答えは閉じた形でも示す**: 例の仕様（`Specs/RangeHashWhile.lean`）では、`(lo..hi).take_while { |x| x < t }` を
  `rangeVals lo (min hi (t - 1)) false`、`drop_while` を `rangeVals (max lo t) hi false` と書いた（`rangeVals_takeWhile_lt`・
  `rangeVals_dropWhile_lt`）

## 例（`tests/programs/range_hash_while.rb`、`Specs/RangeHashWhile.lean`）

- `below_prefix_r`・`from_r`: どんな Integer の `lo`・`hi`・`t` でも、`lo..min hi (t - 1)`・`max lo t..hi` の新しい配列を返す
- `val_over_prefix`・`after_val_over`: キーも値も Integer のどんな Hash でも、値が `t` より大きい組が先頭から続くあいだの組・それを
  捨てた残りを、組の配列の配列で返す
- `index_of_r`: `(lo..hi).find_index(n)` は `n` が範囲の中なら `n - lo`、でなければ nil
- 全体の出力は CRuby・Spinel・意味論で一致する（`harness/compare.rb` と `program_output`）

## まだないもの（次の候補）

Hash の値を渡す `find_index(obj)`（組の配列と `obj` を `==` で比べる）、`chunk` の Enumerator の `partition`・`drop_while`・`take_while` を
`ChunkKey`（段階70）の形にすること、`_` で始まるほかの Symbol のキーの RuntimeError。
