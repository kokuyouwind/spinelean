# 段階107: 元の配列を書き換えるブロックを渡す `map` と、外の変数に書いてから `break` する形（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階106 の「次にやること」の2つから選んだ。
意味論は変えていない。凍結した主張も、既存の補題の主張も変えていない（足したのは新しい定理と、既存の補題2本の証明の組み直しだけ）。

## 外の変数に書いてから `break` する形（`first_index_over_var`）

段階102 の `tests/programs/endless_index.rb` の `first_index_over_var(a, s, lim)` は、全体の出力の定理しかなかった。
ブロックの中の `r = i` はブロックを書いたメソッドの変数（`frames` の先頭）を書き換え、`break` で抜けたあとも残る（`callBlockO_brkOut` が
その変数をメソッドの環境に戻す）。一般の補題 `enumr_aseq_inf_each_with_index` の不変条件に「`r` は -1」を、抜けたときの条件に「`r` は `K`」を
入れるだけで、`first_index_over_call` と同じ前提の仕様 `first_index_over_var_call` が出た（`lean/SpinelSem/Specs/EndlessIndex.lean`）。
新しい補題は要らなかった。

## 元の配列を書き換えるブロックの `map`

組み込みの `Array#map` は毎回いまの配列の長さを読み直す（CRuby の `rb_ary_collect`。意味論の `blockSendO` の `map` も `arrNext` で読み直す）。
ブロックが受け手を縮めれば早く終わり、伸ばせば長く続く。

```ruby
xs = [1, 2, 3, 4, 5]
xs.map { |x| xs.pop; x * 10 }   # => [10, 20, 30]、xs は [1, 2]
xs = [3]
xs.map { |x| xs << x - 1 if x > 0; x }   # => [3, 2, 1, 0]
```

CRuby と Spinel で同じ結果になることを確かめた（`map` と `map.with_index` の両方。`tests/programs/map_mutating.rb`）。

段階106 までの `map` の補題は、配列が書き換わらないこと（`¬ W b`）を前提にし、値の数を `ys.length` に決めていた。
値の数が前もって決まらないので、約束ごとを次のように一般化した（`lean/SpinelSem/MapWithIndexLemmas.lean`）。

- `blockLoop_valsD`: 次の値を毎回読み直す繰り返し。不変条件 `I vs` のもとで、次の値がないか、`vs.length < N` でブロックが次の値を受けて
  `I (vs ++ [w])` に進める。結論は「長さ `N` 以下の値の列を返し、次の値がないところで終わる」。段階106 の `blockLoop_arr_valsL` はその系
- `PackMapsD`: `PackMapsW` の値の数 `n` の代わりに、`i` 番目の値をそのときのヒープから読む関数 `nx`（`none` なら終わり）で述べる約束ごと
- `arrAt b i hp`: 番地 `b` の配列のいまの `i` 番目（`arrNext` をヒープだけで書いたもの）
- `arr_map_packMapsD`: 配列の `map` の Enumerator の `%each_pack` は `PackMapsD W ... (arrAt b)` を満たす（`W b` でもよい）。
  段階106 の `arr_map_packMapsW` はその系

`PackMapsW` は `PackMapsD` の系にはならない（`PackMapsW` は値の述語 `R` だけを渡し、次の値があることを約束しない）。そこで
`with_index` の段は `PackMapsD` 版を足した（`lean/SpinelSem/MapMutLemmas.lean`）。

- `map_arr_valsD`: ブロックつきの `Array#map` の一般の仕様
- `wi_core_mapsD`・`enumr_with_index_mapsD`・`enumr_with_index0_mapsD`: `with_index(o)` と引数を省いた `with_index`
- `arr_map_with_indexD`・`arr_map_with_index0D`: `xs.map.with_index(o)` と `xs.map.with_index` の当てはめ

## 仕様（`tests/programs/map_mutating.rb`・`lean/SpinelSem/Specs/MapMutating.lean`）

- `map_pop_half_call`: 整数の配列について、前から半分（切り上げ）の 10 倍を返し、元の配列には前から半分（切り捨て）が残る
- `countdown_call`: `k ≥ 0` について `[k, k - 1, ..., 0]` を返し、`xs` も同じ中身になる（伸びた配列を最後まで読む）
- `scaled_pop_half_call`: `xs.map.with_index { |x, i| xs.pop; x * i }` は前から半分（切り上げ）の `xs[i] * i` を返す

## 対象にしなかったもの

- Enumerator を書き換えるブロック: Ruby のコードからは Enumerator のフィールドを書き換えられない（`¬ W b` は前提に残した）
- 元の配列を書き換える `map.each_with_index`・`map.with_index(o).each`: `PackMapsD` 版の段は `with_index` と同じ形で足せるが、
  `xs.map.each_with_index` は Spinel が NoMethodError（既知）なので、使う例ができてから足す
