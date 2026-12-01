# 2026-12-01 count・min・max・sort・inject を足す（BalasRuby 段階19）

段階18（map・select・reject・sum、PR #32）の次の候補の一番目、Enumerable の残りのうちよく使うものを選んだ。
「ツールとして使える完成」には、配列や Range を「数える」「最大・最小をとる」「並べる」「畳み込む」が書けることが効く。
段階18 と同じく、新しい型や構文は足さず、既存の型（配列・Range・Hash）に組み込みのメソッドを足すだけにした。

CRuby 4.0.4 と固定した Spinel で、下の挙動を1つずつ確かめた（`tests/programs/enum_fold.rb`・`enum_fold_ctl.rb`・`enum_fold_errors.rb`・
`empty_range_inject.rb`・目標プログラム `fold_stats.rb`）。

## 決めたこと

1. **足したメソッド**
   - 配列（ブロックなし。`arraySendO`）: `count`（長さ）、`count(x)`（`e == x` が真の要素の数）、`min`・`max`（空なら nil）、`sort`（新しい配列）
   - Range（ブロックなし。`evalSend`）: `count`（要素の数）、`min`・`max`（空なら nil、`a...b` の `max` は `b - 1`）
   - Hash（ブロックなし）: `count`（組の数）
   - ブロックつき（`blockSendO`）: 配列・Range・Hash の `count { ... }`（ブロックの値が真の数。Hash はキーと値の2つを渡す）、
     配列・Range の `inject { |a, x| ... }`・`inject(init) { |a, x| ... }` と別名の `reduce`
2. **`min`・`max`・`sort` は要素がすべて Integer の配列だけ**（`intsOf?`）。ほかは `<=>` が要るので意味論の対象外にした（String や Float を含む配列、
   ブロックつきの `sort { |a, b| ... }`・`min_by` など）。`sort` は挿入ソート（`intSort`）で書いた。CRuby の並べ方は安定でないが、Integer だけなら結果は同じ。
   挿入ソートにしたのは、構造的な再帰なので `decide +kernel` で評価でき、性質（小さい順・並べ替え）の証明も短いため
3. **`count(x)` は CRuby の `rb_ary_count` と同じく、要素 `e` ごとに `e == x` を左から評価する**（`countEqE`。比較は意味論の `==`）。
   Float を含む比較は、`rb_equal` が先に同一性で比べる（同じ NaN のオブジェクトは等しい）ので意味論の対象外にした
4. **`count { ... }` は `each` と同じ繰り返し**（`blockLoop` を使い、配列は毎回いまの長さを読み直す）。ブロックの中で配列に要素を足すと、足した要素も数える（CRuby・Spinel とも同じ）。
   Hash の `count { ... }` は `each` の数を増やして回す（段階18 の `hashIterO`。中で新しいキーを足すと RuntimeError）
5. **`inject` は CRuby の `inject_i` と同じ形**（`injLoop`）: 途中の値（初期値がなければ「まだない」）を持ち、最初の要素は（初期値がなければ）ブロックを呼ばずに途中の値にし、
   あとは途中の値と要素の2つをブロックに渡してブロックの値を次の途中の値にする。空で初期値がなければ nil。`each` で回るので、配列は毎回いまの長さを読み直す。
   ブロックの `break v` は `inject` の値になり（`catchBrkO`）、`next v` は v を次の途中の値にする（段階7 のブロックの仕組みのまま）。
   ブロックの引数は2つ（`|a, x|`）。引数が1つのブロック（Ruby では途中の値だけを受ける）は、これまでどおり意味論の対象外
6. **`Range#count` は要素の数を閉じた式で**（`rangeCountE`。CRuby も `(1..2**40).count` を数えずに返す）。Spinel モードで int64 に収まらなければ対象外
7. **`harness/ast.rb`**: `SENDS` に `count min max sort`、`BLOCK_SENDS` に `count inject reduce`、`BLOCK_SENDS_WITH_ARGS` に `inject reduce` を足した
8. **一般の定理 `DenoteCorrect` / `RunDenoteCorrect`（凍結済み）は主張を変えずに、新しい枝まで証明を延ばした**（`DenoteProof.lean` に `injLoop_congr`・`injLoop_eventually`・
   `injectO_congr`・`injectO_eventually` を足し、`blockSendO_congr` / `_eventually` の場合分けに1行ずつ足した）。`count { }` は段階18 までの補題で済んだ。
   既存の補題の文面は変えていない

## 外したもの（理由）

- String・Float・nil を含む配列の `min`・`max`・`sort`、ブロックつきの `sort`・`min`・`max`、`sort_by`・`min_by`・`max_by`・`minmax`、`min(n)`・`max(n)`（`<=>` と配列の比較が要る）
- Hash の `inject`・`min`・`max`・`sort`（`[k, v]` の配列を作って比べる必要がある）、Range の `sort`・`count(x)`
- `inject(:+)` などの Symbol の形（Symbol は意味論にない）
- `each_with_index`（ブロックの引数を2つ渡す新しい繰り返しになるので、次の段階の候補に残した）

## 目標プログラムと定理（`FoldExamples.lean`）

`tests/programs/fold_stats.rb`: t 以上の要素の数 `count_at_least(xs, t)`（`count { }`）、最大と最小の差 `spread(xs)`（`max`・`min`）、
真ん中の要素 `median(xs)`（`sort` と添字）、階乗 `fact(n)`（`(1..n).inject(1) { |a, x| a * x }`）、inject で書いた最大値 `my_max(xs)`。

- `count_at_least_call`: `xs.countP (· ≥ t)` を返し、状態を変えない
- `spread_call`: 空なら 0、そうでなければ `foldl max - foldl min`（Spinel モードでは差が int64 に収まるとき）
- `median_call`: 小さい順に並べた配列（`intSort xs`）をヒープの末尾に置き、その `xs.length / 2` 番目を返す。`median_mem`（空でなければ値は xs の要素）、
  `median_sorted`（並べた配列は小さい順で xs の並べ替え）
- `fact_call`: n の階乗（Spinel モードでは途中の階乗が int64 に収まるとき。n ≦ 20）
- `my_max_call`・`my_max_eq_max`: 組み込みの `xs.max` と同じ値（空なら nil）
- `fold_stats_rb_program`: ファイル全体の出力 `4, 8, 4, 3628800, 1, 9, true, 0`（両モード。`decide +kernel`）

補題は `FoldLemmas.lean`（`intSort_perm`・`intSort_sorted`、`le_foldl_max` などの max・min の性質、状態を変えないブロックの `count_arr_pure`、
状態を変えないブロックの `inject` を左からの畳み込み `injFold` にする `injectO_pure`）。`injectO_pure` のブロックについての前提は、
そこまでの畳み込みの値についてだけ要る形にした（`fact` の Spinel モードのあふれの条件を、途中の階乗についてだけ書けるように）。

## Spinel との差（reports/ に下書き。未提出）

- `reports/2026-12-01-empty-range-inject.md`: 空の Range の `inject { ... }`（初期値なし）が nil でなく始点を返す
  （`builtins/enumerable.rb` が `acc = first` で始め、`Range#first` は空でも始点を返すため）。`tests/programs/empty_range_inject.rb`（`# spinel-bug:`）。
  意味論は CRuby と同じく両モードで nil にした

ほかの挙動（`count { }` の中で配列を伸ばす、`inject` の中で `pop`・`push`、`break`・`next`、例外、Bignum を含む `max`）は CRuby と Spinel で一致した。

## 差分テスト

- ランダム差分テスト（`harness/fuzz_gen.rb`）: 段階18 の `[:enum, ...]` に `a.count`・`a.count { |x| }`・`h.count { |k, v| }`・`a.min`・`a.max`・`a.sort[0]`・
  `a.inject { |x, y| }`・`a.inject(1) { |x, y| }` を足した（3割のプログラムに 2〜4 個）。2026-12-01 にシード 7・11 の 400 本（`count` 31 個・`inject` 27 個など）で、
  段階19 のメソッドによる不一致なし。シード 11 の 134 本目に Spinel の C のコンパイルエラー（`type mismatch in conditional expression`）が1件出たが、
  段階19 の行を消しても再現する（yield と proc の return を使う既存の形）ので、この段階では分類せずに残した
