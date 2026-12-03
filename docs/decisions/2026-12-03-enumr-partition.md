# 段階66: Enumerator の `partition`・`take_while`（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階65 の「次の候補」から
「Enumerator の `partition`・`take_while`」を選んだ。意味論（`Eval.lean`）と `harness/ast.rb` は変えていない（段階44・50 で入れた
Enumerable の本体の `partition`・`take_while` を、Enumerator では `each` を `%each_pack` にしてそのまま使う）。凍結した主張は変えていない。

## 何が問題だったか

段階63〜65 の一般の仕様は、結果の配列が1つで（書き換えてよい番地は `h.length` だけ）、`%each_pack` が最後まで回る形（`ChunkYieldsW`）だった。

- `partition` は結果の配列を2つ作る（`%s` が `h.length`、`%r` が `h.length + 1`）。ブロックの値で、どちらかに `<<` で足す
- `take_while` はブロックの値が truthy でないところで `break` して `%each_pack` を抜ける。`ChunkYieldsW` は止まる形を表せない。
  段階53 の `PackSeqR` は止まる形を表せるが、ブロックがヒープの番地を書き換えることを許さない

## 決めたこと

### `partition`（`PartitionLemmas.lean`）

- `PartW h`: 書き換えてよい番地は `h.length` と `h.length + 1`
- `enumr_partition_yieldsW`: **一般の仕様**。`%each_pack` が `ChunkYieldsW (PartW h)` の形で値を順に渡すなら、ブロックの値が truthy な値の配列 `ts`
  （番地 `h.length + 1`）と、そうでない値の配列 `fs`（番地 `h.length`）の組 `[ts, fs]` を新しい配列で返し、`ts` と `fs` の長さの和は渡した値の数
- `enumr_chunk_packP`・`enumr_slice_packP`: `chunk`・`chunk_while`・`slice_when` の `%each_pack` を `PartW` の形にしたもの（段階63・65 の
  `W` つきの補題に `PartW` を渡す。区切りの配列は `h.length + 2` 以降）
- `enumr_chunk_partition`・`enumr_slice_partition`、`enumr_slice_partition_sel`（ブロックの値が区切りごとに `sel` で決まるとき、組の1つ目は
  `runs.filter sel`、2つ目は `runs.filter (!sel ·)` を表す）

### `take_while`（`PartitionLemmas.lean`）

- `PackStopsW W run h n R`: `ChunkYieldsW` に、ブロックが `brkOut` で抜ける場合を足したもの（`PackSeqR` の止まる形と `W` を合わせた形）。
  `chunkYieldsW_of_packStopsW` で止まらない形に戻る
- `enumr_take_while_stopsW`: **一般の仕様**。ブロックはヒープの末尾に足すだけで、`frames` の長さを変えない。不変条件 `J i vs` を、ブロックの値が
  truthy なら `J (i + 1) (vs ++ [v])` に進め、そうでなければ止まったときの性質 `S vs` にする。結果は新しい配列で、最後まで回れば `J n vs`、
  途中で止まれば `S vs`。`break` は `%each_pack` の呼び出しで受ける（`callBlockO_brkOut`）。`frames` の長さを変えないことは、ブロックの
  `break` がちょうど `%each_pack` の呼び出しに届くために要る
- `arr_packStopsW`・`range_packStopsW`: 配列・Range の `each` の Enumerator の `%each_pack` は `PackStopsW` を満たす（段階53 の
  `arr_packSeqR`・`range_packSeqR` を `W` つきにしたもの）。`enumr_arr_take_while`・`enumr_range_take_while` はそれを渡したもの
- `chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while` は、中心の繰り返しの止まる形が要るので今回は入れていない

### 例（`tests/programs/enumr_partition.rb`、`Specs/EnumrPartition.lean`）

- `split_ascents`: `xs.slice_when { |a, b| b <= a }.partition { |r| r.size >= 2 }`。`split_ascents_spec` は、組の1つ目がどれも狭義に増える
  長さ2以上の連続した部分、2つ目がどれも1つの要素だけの配列で、数の和が増えていく区切りの数であること
- `positive_prefix`: `xs.each.take_while { |x| x > 0 }` は `xs.takeWhile (0 < ·)`
- `before_multiple_of_3`: `(lo..hi).each.take_while { |x| x % 3 != 0 }` は `lo..hi` の先頭から続く 3 の倍数でない数
- `take_while` のブロックの1回は `tw_step`（不変条件 `TwJ` と止まったときの `TwS`。`List.takeWhile` との対応は `takeWhile_eq_take`）

足し算をしないので、Spinel のモードでも数の範囲の前提はいらない（前提は要素の数が繰り返しの上限より小さいことだけ）。
`enumr_partition.rb` は CRuby・Spinel・意味論で一致する（`bin/balas run`、`make harness`）。

## 対象外にしたもの・次の候補

- `chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while`（中心の繰り返しを止まる形 `PackStopsW` で示し直す）
- 区切りの極大性を `select`・`partition` の結果の仕様に入れること
- Proc が true / false 以外を返すとき、Symbol・nil のキー、Range・Hash の `find_index(obj)`
