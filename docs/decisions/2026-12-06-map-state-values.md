# 段階106: ブロックの値が状態によって決まる `map.with_index`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階105 の「次にやること」（`PackMaps` を状態に依存する値へ）から選んだ。
意味論は変えていない。凍結した主張も、既存の補題の主張も変えていない（足したのは新しい定理と、既存の補題の証明の組み直しだけ）。

## 何が書けなかったか

段階105 の `PackMaps` は、ブロックの値を添字だけで決まる関数 `G i` として前提に書かせ、ブロックがヒープを末尾に伸ばすことしか許さなかった。
そのため、次のようなふつうの書き方の仕様を述べられなかった。

- 外の変数に足していき、その時点の値を集める: `t = 0; xs.map.with_index(1) { |x, i| t += x * i }`（値は `t` の値で決まる）
- 新しい配列を作って集める: `xs.map.with_index { |x, i| [i, x] }`（値は新しく作った配列の番地で、ヒープの長さで決まる）
- 外の配列を書き換える: `xs.map.with_index { |x, i| log << i; x * 2 }`（`log` の番地の中身を書き換える）

## 約束ごと `PackMapsW`（`lean/SpinelSem/MapWithIndexLemmas.lean`）

- 不変条件 `J vs` は、それまでにブロックが返した値の列 `vs` を引数にとる（添字は `vs.length`）。ブロックは値 `w` を返して `J vs` を
  `J (vs ++ [w])` に進める。結論は「長さ `n` の値の列 `vs` の新しい配列を返し、`J vs` が成り立つ」
- ヒープは `ChunkYieldsW` と同じく、書き換えてよい番地 `W` つきの `HeapUpd W` で述べる
- `PackMaps` は `PackMapsW (fun _ => False)` から出る（`packMaps_of_W`。値の列が `(List.range n).map G` であることを不変条件に入れる）。
  そこで、配列の `map` の Enumerator の `%each_pack` が約束ごとを満たすことは `arr_map_packMapsW` 1本で示し、段階105 の
  `arr_map_packMaps` はその系にした。繰り返しの補題も値の列で追う `blockLoop_arr_valsL` を足し、`blockLoop_arr_vals` はその系にした

逆向き（`PackMaps` から `PackMapsW`）は出ない（ブロックの値を前もって添字の関数として決められない）ので、`PackMaps` を前提にする段階105 の
一般の補題（`wi_core_maps`・`enumr_with_index_maps`・`enumr_each_with_index_maps`・`enumr_wi_each_maps`）は残した。
証明を2回書かないよう、両方が使う段を補題に切り出した。

- `WiFrame`・`wiBody_ok`: `with_index` の本体 `wiBodyE` のブロック1回ぶん
- `enumr_with_index_unfold`・`enumr_with_index0_unfold`・`enumr_each_with_index_unfold`・`enumr_wi_each_unfold`: メソッドを開いて
  `%each_pack` の呼び出しにする等式（`with_index` の引数を省いた形 `with_index0` を新しく足した。既定値の式が `%u` に true を入れる）

`PackMapsW` 版は `wi_core_mapsW`・`enumr_with_index_mapsW`・`enumr_with_index0_mapsW`・`enumr_each_with_index_mapsW`・
`enumr_wi_each_mapsW` と、配列への当てはめ `arr_map_with_indexW`・`arr_map_with_index0W`・`arr_map_each_with_indexW`・`arr_map_wi_eachW`。
ブロックが Enumerator と元の配列の番地を書き換えないこと（`¬ W a` など）を前提にする。

## 仕様（`tests/programs/map_with_index_state.rb`・`lean/SpinelSem/Specs/MapWithIndexState.lean`）

- `running_call`: `running(xs)` は `x * i` を足していった途中の和の列 `runAcc 0 1 xs` の新しい配列を返す（Integer の配列ならどれでも。
  途中の積と和が整数のモードに収まること `RunFits`）
- `pairs_call`: `pairs(ys)` は、`i` 番目が新しい配列 `[i, ys[i]]` の番地である新しい配列を返す（どんな値の配列でも）
- `doubled_log_call`: `doubled_log(xs, log)` は `[xs[0] * 2, ...]` を返し、`log` の末尾に `0, 1, ...` を足す（`xs` と `log` が別の配列のとき）

## Spinel との違い

新しい違いはない。`xs.map.each_with_index { ... }` は Spinel が NoMethodError（既知、`reports/2026-12-03-enumerator-map-each-with-index.md`）
なので、テストプログラムは `with_index` だけを使った。
