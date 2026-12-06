# 段階109: `each` の中の `next` が起こす StopIteration と、Enumerator 自身を書き換えるブロックを渡す `map`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階108 の「次にやること」から選んだ。
意味論は変えていない。凍結した主張も、既存の補題の主張も変えていない（足したのは新しい定理と、既存の補題2本の証明の組み直しだけ）。

## `each` のブロックが例外で抜ける形

段階108 の `arr_enum_chunkStopsW` は、ブロックが `break` で抜ける場合だけを扱っていた。ブロックの中で同じ Enumerator の `next` を
呼ぶと、位置が最後に着いたところで `next` が StopIteration を起こし、ブロックはその例外で抜ける。`each` も同じ例外で終わる。

```ruby
e = [1, 4, 9].each
r = []
begin
  e.next
  e.each { |x| r << e.next - x }   # 3 回目の e.next が StopIteration
rescue StopIteration
end
r   # => [3, 5]
```

`arr_enum_chunkStopsE`（`lean/SpinelSem/PartitionLemmas.lean`）は、ブロックが正常に戻るか、`break` で抜けるか、例外で抜けるかの
3つの場合を前提にとり、`each`・`%each_pack` がそれぞれ同じ終わり方をすることを示す。例外で抜けるとブロックがローカル変数を
戻すので、例外の場合の前提 `Q` はローカル変数（`env`）によらない形で受け取る（呼び出し元の変数の積み `frames` は保たれるので、
`Q` はそれを述べてよい。`rescue` の後でローカル変数を読む仕様にはこれが要る）。段階108 の `arr_enum_chunkStopsW` はその系として
証明し直した（主張は同じ）。

## Enumerator 自身を書き換えるブロックを渡す `map`

段階63 の `enumr_map_endW`（Enumerator の `map` の一般の仕様）は、ブロックがヒープの末尾に足すだけの形だった。ブロックの中で
同じ Enumerator の `next` を呼ぶと Enumerator の位置が書き換わる。

```ruby
e = [1, 2, 3].each
e.map { |x| x + e.next }   # => [2, 4, 6]
```

`enumr_map_endWM`（`lean/SpinelSem/ChunkMapLemmas.lean`）は、ブロックが呼び出しの前からある番地 `W0` を書き換えてよい形で、
`%each_pack` の約束ごと（`ChunkYieldsW`・`ChunkErrW`）は呼ぶときの状態の前提 `P` つきで受け取る。`enumr_map_endW` はその系として
証明し直した（主張は同じ。`W0` を空、`P` を自明にしたもの）。配列の `each` の Enumerator への当てはめが
`enumr_arr_map_mut`（`lean/SpinelSem/EnumStopIterLemmas.lean`）で、`%each_pack` の約束ごとは段階108 の `arr_enum_chunkStopsW` から
`chunkYieldsW_of_chunkStopsW` で出す。CRuby は `next` を別の Fiber で回し、意味論の `map` は覚えた配列を呼んだときに1回読むだけ
なので、`map` は `next` の位置と関係なく最初から回る。

## 仕様（`tests/programs/enum_stop_iter.rb`・`lean/SpinelSem/Specs/EnumStopIter.lean`）

CRuby・Spinel・意味論の出力が一致することを `bin/spinelean run` で確かめた。

- `pair_diffs_call`: `pair_diffs(xs)` はとなりどうしの差 `xs[j + 1] - xs[j]` の配列（`diffsL xs (xs.length - 1)`）。空の配列では
  最初の `next` が、空でない配列では `each` の最後の回の `next` が StopIteration を起こし、`rescue` が捕まえる。不変条件は
  「`i` 回目では Enumerator の位置は `i + 1`、`r` は前から `i` 個の差」、例外の前提は「例外は StopIteration、`r` は全部の差」
- `twice_map_call`: `e.map { |x| x + e.next }` は各要素の 2 倍の配列

## 対象にしなかったもの

- 段階108 の `diffs`（先に1つ `next` してから、外の変数 `i` で最後の回の `next` を避ける形）のメソッドの仕様。`pair_diffs` と同じ
  補題で示せる
- Enumerator 自身を書き換えるブロックを渡す `select`・`reject`・`filter_map` など（`map` と同じく、Enumerable の本体の補題の
  `W0` 版を足せば示せる）
- 配列以外（Range・ArithmeticSequence・`with_index` など）の Enumerator の `next` を、同じ Enumerator の `each` の中で呼ぶ形
- ブロックの例外を `rescue` で捕まえて続ける形（ブロックの中の `begin ... rescue`）。ブロックは正常に戻るので既存の補題で扱える
