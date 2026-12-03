# 段階64: Enumerator の `to_a`・`select`・`reject`（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階63 の「次の候補」から
「Enumerator の `select`・`to_a`」を選び、同じ形の `entries`・`filter`・`find_all`・`reject` も入れた。意味論（`Eval.lean`）と
`harness/ast.rb` は変えていない（段階50・60 で入れた Enumerator の Enumerable の本体と `%chunk_e` をそのまま使う）。凍結した主張は変えていない。

## 何が問題だったか

Enumerator の `to_a`・`select`・`reject` の本体は、段階63 の `map` と同じく、呼び出しの前に作った結果の配列 `%r` に `<<` で足していく
（`map` はブロックの値を、`to_a` と `select`・`reject` は**渡された値そのもの**を足す）。`map` の一般の仕様 `enumr_map_yieldsW` と同じ手順で示せる。

ただし `chunk` の場合に中身まで述べるには、もう1つ問題があった。`to_a`・`select` の結果の配列には、`chunk` が渡した配列 `[キー, 区切りの配列]` への
参照がそのまま入る。結果の配列を `<<` で書き換えたあとも、その参照先が変わらないことを言うには、参照先が結果の配列（番地 `h.length`）と
違う番地にあることが要る。段階60・63 の `runR` は参照先の番地について何も言っていなかった。

## 決めたこと

### 渡す配列が新しい番地にあること（`runRF`。`ChunkEachLemmas.lean`・`ChunkMapLemmas.lean`）

- `runRF lo runs`: `runR runs` に「渡す配列と区切りの配列の番地は `lo` 以降」を足したもの。`runRF_runR` で `runR` に戻る
- `ChunkYieldsW.mono_R`: 渡す値についての性質を弱めても `ChunkYieldsW` は保たれる
- `arr_chunk_p_yieldsF`・`arr_chunk_y_yieldsF`・`enumr_chunk_pack_yieldsF`: 段階63 の3つの補題の、`R` を `runRF h.length` にした形
  （`h` は呼び出しの前のヒープ。`chunk` は配列をヒープの末尾に作るので、番地は `h.length` 以降）。
  **段階63 の `arr_chunk_p_yieldsW`・`arr_chunk_y_yieldsW`・`enumr_chunk_pack_yieldsW` は、主張を変えずにこの系にした**
  （証明の中身を `F` の形に移し、`mono_R` と `runRF_runR` で戻す）

### 一般の仕様（`EnumrSelectLemmas.lean`）

`%each_pack` が、結果の配列（ヒープの末尾 `h.length`）を書き換えてよい形で `n` 個の値を順に渡すなら（`ChunkYieldsW (· = h.length)`）:

- `enumr_to_a_yieldsW`: `to_a`・`entries` は新しい配列を作り、渡された値を順に集めて返す。不変条件 `J i vs` は、渡された値を足すごとに
  `J (i + 1) (vs ++ [v])` に進めるものとする（ブロックはないので、利用者は渡す値の性質 `R` から不変条件を進めるだけ）
- `enumr_select_yieldsW`: `select`・`filter`・`find_all` は、ブロックの値 `v'` が truthy なら渡された値を足す（`J (i + 1) (if v'.truthy then vs ++ [v] else vs)`）
- `enumr_reject_yieldsW`: `reject` はその逆
- どれも結論は、値が結果の配列で、中身が `vs`、呼び出す前からある番地は変えず（`HeapUpd (h.length ≤ ·) h`）、`J n vs`

どれも `chunk` によらない。`chunk_while`・`slice_when` の Enumerator も、その `%each_pack` について `ChunkYieldsW` を示せばそのまま使える。

### `chunk` の場合（`EnumrSelectLemmas.lean`）

- `RunsAtF lo H vs runs`: 配列の中身 `vs` が区切りの列 `runs` を表す（`j` 番目は番地 `lo` 以降の配列 `[キー, 区切りの配列]`）。
  ヒープの末尾への追加（`append`）と `lo` より前の番地の書き換え（`set_lt`）で変わらず、`runRF` を満たす値を足すと1つ伸びる（`snoc`）
- `enumr_chunk_to_a`: 区切りを全部、順に並べた配列を返す
- `enumr_chunk_select`・`enumr_chunk_reject`: ブロックの値の truthy かどうかが区切りごとに `g` で決まるなら、`g` で選んだ（除いた）区切りを並べた配列を返す
- `chunkRuns_mem_pair`: 区切りの要素は、その区切りのキーと組で元の列にある（区切りの中の要素はどれも区切りのキーを持つ）

### 例（`tests/programs/chunk_select.rb`、`Specs/ChunkSelect.lean`）

- `long_runs`: `xs.chunk { |x| x.even? }.select { |_k, v| v.size >= 2 }`。偶奇で切った区切りのうち長さ2以上のもの
- `odd_runs`: `xs.chunk { |x| x.even? }.reject { |k, _v| k }`。奇数の区切り（中の要素はどれも奇数）
- `runs_of`: `e = xs.chunk { |x| x.even? }; e.to_a`（Enumerator を変数に入れてから回す形。`x.chunk { ... }.to_a` とすぐにつける形は段階48・50 の読み替えのまま）
- モデルを使わない形 `ParityRuns xs runs`: 空の区切りはなく、区切りの中の要素はどれも Integer でキーはその偶奇、となりの区切りのキーは違い、つなぐと `xs`。
  `runs_of_spec` は返す配列がこの区切りを表すこと、`long_runs_spec`・`odd_runs_spec` はそのうち長さ2以上のもの・キーが false のものを順にすべて集めたものであること

どれも足し算をしないので、Spinel のモードでも数の範囲の前提はいらない（前提は要素の数が繰り返しの上限より小さいことだけ）。
`chunk_select.rb` は CRuby・Spinel・意味論で一致する（`bin/balas run`、`make harness`）。

## 対象外にしたもの・次の候補

- `chunk_while`・`slice_when` の Enumerator の `map`・`select`・`to_a`（`arr_slice_p_yields` を `W`・`runRF` の形にすれば、一般の仕様がそのまま使える）
- `filter_map`・`partition`・`take_while` など、ほかの Enumerator の Enumerable の本体（どれも結果の配列に足す形なので同じ手順）
- Proc が true / false 以外を返すとき、Symbol・nil のキー、外部イテレータ（`next`・`peek`。意味論の対象外のまま）
