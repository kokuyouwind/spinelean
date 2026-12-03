# 段階60: ブロックを覚える `chunk`・`chunk_while`・`slice_when` の Enumerator と、その `each` の一般の仕様（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階59 の「次の候補」から
「`chunk { }.each`（`.to_a` をすぐにつけない形）」を選んだ。凍結した主張は変えていない。

## 何が問題だったか

段階48・50 では、`x.chunk { ... }.to_a`（と `chunk_while`・`slice_when`）だけを、内部のメソッド `x.%chunk { ... }` に読み替えていた。
`to_a` のない形（`x.chunk { ... }.each { |k, v| ... }`・`.map { ... }`・変数に入れて何度も回す形）は BalasRuby の外だった。

CRuby の `x.chunk { |e| ... }` は、ブロックを Proc にして覚えた Enumerator を返す（`enum_chunk` が `rb_block_proc()` を覚える）。
その Enumerator を `each { |k, v| ... }` で回すと、`x.each` を回しながら要素ごとに覚えた Proc を呼び、区切りが決まるたびに外のブロックに
`[キー, 要素の配列]` を1つ渡す。中のブロックと外のブロックは交互に呼ばれ、`each` の値は nil。

## 決めたこと

### 意味論: ブロックを Proc にして、組の配列 `[x, pr]` を受け手にした Enumerator を作る

- `harness/ast.rb` が `x.chunk { |e| ... }`（すぐに `.to_a` をつけない形。引数なし・ブロックリテラル・`&.` でない・同じ名前のメソッドを
  ファイルで定義していない）を `x.%chunk_e(proc { |e| ... })` に読む。`chunk_while`・`slice_when` も `%chunk_while_e`・`%slice_when_e`。
  ブロックは proc にするので、ブロックの中の `return` と `break` は読まない（段階48 と同じく、Spinel と CRuby の扱いを確かめていない）
- `%chunk_e(pr)` は、組の配列 `[x, pr]` を受け手にし、メソッド `%chunk_y` を覚えた Enumerator（段階50 の `Enumerator.new(recv, meth, arg)`）を作る
- `Array#%chunk_y` は `self[0].%chunk_p(self[1]) { |e| yield e }`
- `%chunk_p(pr)` は段階50 の `chunk` の本体（`enumChunkE`）と同じ手順で、`yield(%x)` を `pr.call(%x)` に、結果の配列に足すところを
  `yield([キー, 要素の配列])` にしたもの。値は nil。`chunk_while`・`slice_when` も同じ形（`enumSliceWhenPE`）
- `Enumerator#each`・`map` などはこれまでどおり覚えたメソッドを受け手に呼ぶので、そのまま動く

受け手を組の配列にしたのは、外部イテレータ（`next`・`peek`）を意味論の対象外にするため。`next` は `%each_pack` を回し直すので、覚えた Proc を
何度も呼んでしまい、キーのブロックに副作用があると CRuby と違う。`enumrNextOkE` の配列の枝が、覚えたメソッドの名前（`%chunk_y` など）で断る。

`.to_a` をすぐにつける形は段階48・50 の読み替えのまま（`%chunk` など）にした。読み替えの判定は `@slice_to_a` で、`to_a` の受け手になる
`chunk` の呼び出しを先に印をつけておく。

### 証明: 区切りを順に渡す呼び出しの仕様 `ChunkYields`

`lean/SpinelSem/ChunkEachLemmas.lean`。

- `chunkRuns kxs`: キーと要素の組の列から、同じキーが続く区切り（キーと要素の列）の列（`chunk` のモデル。特別なキーは扱わない）
- `ChunkYields run P h n R`: 呼び出し `run` はブロックを受け、`i < n` について、そのときのヒープで `R i` を満たす値を順にブロックに渡す。
  ブロックはヒープの末尾に足してよく、不変条件 `J i` を `J (i + 1)` に進めるなら、呼び出しは正常に終わり、ローカル変数を変えず、
  ヒープは末尾に足すだけで、`J n` が成り立つ。`R` は「`i` 番目の値は、ヒープの新しい配列 `[キー, 要素の配列]`」（`runR`）
- `arr_chunk_p_yields`: 中心の繰り返し。キーは Integer・true / false・String（`PlainKey`。`==` が値の等しさで、nil・Symbol でない）で、
  Proc の呼び出しは状態を変えずにキーを返すこと（前提 `hkey`）
- `chunkYields_fwd`: 受けた値をそのまま `yield` するブロックをつけて呼び出しを重ねても `ChunkYields` は保たれる（ブロックを渡した呼び出し
  `callBlockO` は呼び出し元の変数を `frames` に積み、`yield` で呼ばれるブロックはそれを読んで外のブロックを呼ぶ）
- `arr_chunk_y_yields`・`enumr_chunk_each_yields`: 組の配列の `%chunk_y`、Enumerator の `each`
- `arr_chunk_enumr`: `x.%chunk_e(pr)` は、ヒープの末尾に組の配列と Enumerator を作る

例: `Specs/ChunkEach.lean` の `count_runs_call`。`xs.chunk { |x| x.even? }.each { |_k, _v| n += 1 }` で数えた数は、偶奇をキーにした区切り
`evenRuns xs` の長さ。

## 対象外にしたもの・次の候補

- `chunk_while`・`slice_when` の Enumerator の `each` の一般の仕様（意味論は入れた。証明は `chunk` だけ）
- `map` など `%each_pack` を通る形の一般の仕様（`ChunkYields` を `%each_pack` 版にする）
- 区切りの中身を使う仕様（`run_lengths` の `[k, v.size]` の列）
- Symbol・nil のキー（`_alone`・`_separator` と nil の扱い。意味論は段階50 の手順どおり）
- 外部イテレータ（`next`・`peek`）。意味論の対象外

## 見つけた Spinel の違い（下書きのみ。reports/ の束 T20）

- `reports/2026-12-03-chunk-each-eager.md`: Spinel は先に全部のキーを求めてから区切りを渡し、`each` の値が区切りの配列になる
- `reports/2026-12-03-hash-chunk-missing.md`: `Hash#chunk` が NoMethodError
