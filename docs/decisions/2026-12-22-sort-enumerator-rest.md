# ブロックつきの sort の残りと、gsub!・upto の Enumerator、feed（2026-12-22）

ユーザーの方針（対応範囲を広げる作業を並列で進める。「実装範囲はおすすめで進めてよい」2026-12-02）に沿って、
`docs/coverage/features.md` の「一部」「未」から sort と Enumerator の残りを広げた。基準は CRuby 4.0.4（array.c・enumerator.c・string.c）と
Spinel 3e1072e301。

## 調べたこと

### 等しい組のある sort

`xs.sort { |a, b| a.size <=> b.size }` のように等しい（0）組の値が違うときや、`xs.sort { |v| v }` のように比べ方が順序にならないときは、
並べた列が比べる手順で変わる。

- CRuby は libc の `qsort_r` を呼ぶ。glibc ではマージソートだが、結果は環境で変わる
- Spinel は、生成する C のコードに並べ替えの手順を自分で持つ。1つずつの列から始めて幅を倍にしていくマージソートで、右の要素を先に
  取るのは、左と比べた値が正のときだけ。どの環境でも同じ結果になる

### `gsub!` の Enumerator

CRuby の `s.gsub!(pat)` の Enumerator は、Enumerable のメソッドが渡すブロックの値で受け手を書き換える。

| 呼び出し | 置き換える値（CRuby） |
| --- | --- |
| `each { }`・`with_index { }`・`each_with_index { }` | 利用者のブロックの値 |
| `to_a`・`map { }`・`select { }`・`sort`・`uniq` など | nil（C の関数が返す値）。一致したところが消える |
| `count`・`first`・`inject`・`each_slice` など | メソッドごとに違う |

Spinel は `with_index` では置き換え、`to_a`・`map` などでは置き換えない（reports/2026-12-22-gsub-enumerator-replace.md）。

## 決めたこと

### sort は Spinel モードだけ Spinel の手順を写す

- 並べた列が手順によらず決まるとき（全前順序で、等しい組が同じ値）は、これまでどおり両モードで並べる（`sortBlockO`）
- 決まらないとき、CRuby モードは意味論の対象外のまま、Spinel モードは Spinel の手順で並べる（`spinelSortO`・`sortBlockModeO`）。
  glibc の手順を CRuby モードに写す案は、CRuby の決まりではなく環境の挙動を写すことになるのでやめた
- 範囲は Array・Range・Struct・Set・Enumerator の `sort` と Array の `sort!`。ブロックは Integer を返し、出力・変数・前からあるオブジェクトを
  変えないものだけ
- ブロックの中で新しいオブジェクトを作ってもよいことにした（両モード）。`sort { |a, b| [a.size, a] <=> [b.size, b] }` は、配列を作るだけで
  意味論の対象外になっていた

差分テストには、CRuby モードが対象外になることを期待する注釈 `# lean-out-of-model: cruby` を足した（`harness/compare.rb`）。

### Enumerator

- `gsub!` の Enumerator の `with_index`・`each_with_index`（利用者のブロックの値で置き換える）と、`to_a`・`map`・`select`・`sort` など
  結果の配列を集めるメソッド（nil で置き換える）。意味論の Enumerable の本体は自分の計算の値を返すので、値からはどちらかわからない。
  呼び出したメソッドの変数を見て決める（`packRet?`）。`count`・`first`・`each_slice`・`with_index` を重ねたもの・`lazy` は対象外
- `lazy` は、前は対象外にならずに違う値で書き換えていた（意味論の誤り）。`Lazy` を作るところで断るようにした
- 2引数の `upto(e, exclusive)` の Enumerator
- `Enumerator#feed`。配列などの `each` の Enumerator では値がどこにも使われないので、`next` の前に2回 `feed` すると TypeError になることだけを
  写す。値が StopIteration の `result` に入る `map` などの Enumerator では対象外

## Spinel との差（下書き）

- `"a".upto("d", nil)` が Enumerator でなく配列になる、`upto` の Enumerator の `inspect` が Range のものになる
  （reports/2026-12-22-upto-enumerator-form.md）
- `feed` した値が `map` の Enumerator の StopIteration#result に入らない（reports/2026-12-22-enumerator-feed-map.md）

## 残したもの

- `min(n) { }`・`max(n) { }`: 等しい組の選び方が CRuby と Spinel で違う
- `Hash#store` の Hash のキー（組の順によらないキーの形が要る）と `Set#compare_by_identity`（すべての操作に識別性の印を通す必要がある）
- 引数つきの `tally` は、並行する変更（docs/decisions/2026-12-22-class-values.md）に入る

テストプログラム tests/programs/sort_block_ties.rb・sort_block_stable.rb（仕様つき）・gsub_bang_enumerator_with_index.rb・
spinel_bug_gsub_bang_enumerator.rb・upto_exclusive_enumerator.rb・enumerator_feed.rb、ランダム差分テスト harness/sort_enum_check.rb。
