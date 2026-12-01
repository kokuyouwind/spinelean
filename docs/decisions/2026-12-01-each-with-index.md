# 2026-12-01 each_with_index・Hash の表示・Float の sum を足す（BalasRuby 段階20）

段階19（count・min・max・sort・inject、PR #33）の次の候補から、`each_with_index` と Hash の `puts h` を選び、
余裕があったので Float の `sum`（Kahan-Babuska の補正）も入れた。どれも「ツールとして使える完成」でよく書く形で、
新しい型や構文は足さず、既存の型（配列・Range・Hash・Float）の組み込みのメソッドと表示を足すだけにした。

CRuby 4.0.4 と固定した Spinel で、下の挙動を1つずつ確かめた（`tests/programs/each_with_index.rb`・`each_with_index_error.rb`・
`hash_puts.rb`・`float_sum.rb`・`float_sum_init.rb`・`float_sum_overflow.rb`・目標プログラム `index_stats.rb`）。

## 決めたこと

1. **`each_with_index { |x, i| ... }`（配列・Range）**: 要素と添字の2つをブロックに渡し、レシーバを返す（`eachIdxO`）。
   CRuby の `Enumerable#each_with_index` は `each` で回り、`each_with_index_i` が `rb_yield_values(2, 要素, 添字)` を呼ぶ。
   添字は `each` が要素を渡した回数なので、`each` の i 回目の添字は i。配列は `each` と同じく毎回いまの長さを読む（ブロックの中の `push`・`pop` が回数を変える。CRuby・Spinel とも同じ）。
   実装は段階18 の `postBlk` を使い、繰り返しには添字だけを渡して（`idxNext`）、ブロックの前に要素を読む（`idxPairPre`）。
   こうすると `DenoteCorrect` の証明（`blockSendO_congr` / `_eventually`）は段階18 の補題でそのまま延びる
2. **ブロックの引数は2つ**（`|x, i|`）。引数が1つのブロック（Ruby では要素だけを受ける）は、これまでの「引数の数が合わないブロック」と同じく意味論の対象外
3. **Hash の `puts h`・`"#{h}"`・`h.to_s`**: `{k => v, ...}`（CRuby 3.4 からの `inspect` の形。空なら `{}`）。`putsO`・`interpO` は、オブジェクトのうち Hash だけを
   `objToS?` で文字列にする（ほかのオブジェクトはこれまでどおり対象外）。値に置けるのは Integer・true・false・nil・String・Float・Range だけ（`valInspect?`）。
   String の `inspect`（`strInspect?`）は CRuby の `rb_str_inspect` の ASCII の部分を写した: `"` と `\` の前に `\`、`#` は次が `{`・`$`・`@` なら `\#`、
   名前のある制御文字（`\n \r \t \f \v \b \a \e`）はその名前、ほかの制御文字と DEL は `\u00XX`（UTF-8 の文字列の場合。
   意味論の文字列で制御文字を含みうるのは UTF-8 のリテラル由来だけ）。ASCII でない文字は、CRuby ではロケールによって `あ` になったりそのまま出たりするので対象外
4. **Float を含む `sum`**: CRuby の `rb_ary_sum`（Array）と `sum_iter_Kahan_Babuska`（Enumerable）を写した。Integer の間は正確に足し（Spinel モードは int64 であふれたら RangeError。
   Spinel も同じ）、最初の Float から先は `f`（途中の和）と `c`（補正）を持って足し、最後に `f + c` を返す（`kbStep`・`kbLoop`・`kbSum`）。
   NaN と無限大は CRuby と同じ順で場合を分け、補正しない（`[1e308, 1e308, -1e308].sum` は NaN。CRuby・Spinel とも同じ）。
   Integer は double にしてから足す（`intToFloat`。C の `(double)` と `rb_big2dbl`）
5. **初期値が Float の `sum`**: CRuby の `Array#sum(0.0)` は補正をせずに `+` で足す（`rb_ary_sum` の `init_is_a_value`。`plainFloatSum`）。
   一方 `Enumerable#sum(0.0)`（Range・Hash の `sum(0.0) { }`）は最初から補正する（`sumEnumInit`）。Spinel はどちらも補正するので、
   Spinel モードの `Array#sum(0.0)` は意味論の対象外にし、`reports/2026-12-01-array-sum-float-init.md` に下書きした（`known-diff: spinel-array-sum-float-init`）
6. **`harness/ast.rb`**: `BLOCK_SENDS` に `each_with_index` を足した。`puts`・式展開・`to_s` は元から読めた
7. **一般の定理 `DenoteCorrect` / `RunDenoteCorrect`（凍結済み）は主張を変えずに、新しい枝まで証明を延ばした**（`blockSendO_congr` / `_eventually` の場合分けに1行ずつ）。
   既存の補題の文面は変えていない。`putsO`・`interpO`・`sumInts`・`blockSumO` は、これまで対象外を返していた場合だけ振る舞いが変わる

## 外したもの（理由）

- Hash の `each_with_index`（`[[k, v], i]` を渡すので、組の配列を作る必要がある）、`each.with_index(1)`・`map.with_index` などの Enumerator
- 配列の `puts`（要素ごとの行になる）と `inspect`・`p`、配列・Hash・値オブジェクトを値に持つ Hash の表示（入れ子と自分を含む Hash の `{...}`）
- ブロックなしの `Range#sum(0.0)`（CRuby は要素を1つずつ足す。要素の数に上限がないので、今回は入れなかった）、Rational

## 目標プログラムと定理（`IndexExamples.lean`）

`tests/programs/index_stats.rb`: 添字が偶数の位置の和 `even_pos_sum(xs)`、要素と添字の積の和 `weighted_sum(xs)`、
t 以上の最初の添字 `index_at_least(xs, t)`（ブロックの中の `return`）、要素から最後の添字への Hash `last_index(xs)`。

- `even_pos_sum_call`: `idxSum evenPos xs`（`Σ_{i 偶数} xs[i]`）を返し、状態を変えない（Spinel モードは途中の和が収まるとき）
- `weighted_sum_call`: `idxSum weight xs`（`Σ xs[i] * i`）を返し、状態を変えない（Spinel モードは積と途中の和が収まるとき）
- `index_at_least_call`: `xs.findIdx? (· ≥ t)` の添字（なければ nil）を返し、状態を変えない
- `index_stats_rb_program`: ファイル全体の出力（両モード。`last_index` の Hash の `puts`、Float の `sum` を値に持つ Hash の `puts` を含む。`decide +kernel`）

補題は `IndexLemmas.lean`（配列の `each_with_index` の不変条件 `each_with_index_arr_inv` と、途中で止まる形 `each_with_index_arr_stop`、添字つきの和 `idxSum`）。

## Spinel との差（reports/ に下書き。未提出）

- `reports/2026-12-01-array-sum-float-init.md`: 初期値が Float の `Array#sum` を Spinel は補正つきで足す（CRuby は補正なし）。CRuby の中でも Array と Enumerable で違うので、
  Spinel のバグとして出すかは要判断

ほかの挙動（`each_with_index` の中の `push`・`pop`・`break`・`next`・例外、Hash の表示のエスケープ、NaN・無限大・大きい Integer を含む Float の `sum`）は CRuby と Spinel で一致した。

## 差分テスト

- ランダム差分テスト（`harness/fuzz_gen.rb`）: 段階18 の `[:enum, ...]` に `a.each_with_index { |x, y| e }.size` を足し、3割くらいのプログラムで Hash をそのまま `puts(h)` する。
  2026-12-01 にシード 7 の 150 本・シード 11 の 250 本（`each_with_index` 21 個・`puts(h)` 約 130 個）で、段階20 による不一致なし。
  シード 11 の 134 本目の Spinel の C のコンパイルエラーは段階19 の記録にある既存のもの（段階20 の行を含まない）
