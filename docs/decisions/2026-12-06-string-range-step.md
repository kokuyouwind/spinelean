# 段階119: String の Range の `step`・`%`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階118 の次の候補の1つ目「String の Range の `step`・`%`」を
選んだ。段階118 で String の Range を入れたが、`step` はブロックつき・なしとも意味論の対象外だった。凍結した主張は変えていない。
既存の補題 `blockSendO_frange_step` に「始まりが nil でも String でもない」前提を足した（`docs/trust-boundary/changes/2026-12-06-string-range-step.md`
の「主張の変更」）。

## CRuby 4.0.4 の `range_step`（range.c）

Ruby 3.4 から、`Range#step` は数でない Range では幅を `+` で足して進む。ただし String の Range は互換のため、幅が Fixnum なら
以前と同じく `succ` で進む。

- ブロックつきで、始まりが nil なら幅によらず ArgumentError「#step iteration for beginless ranges is meaningless」
- 始まりが String で幅が Fixnum（省略は 1）: `rb_str_upto_each`（終わりのない Range は `rb_str_upto_endless_each`）の要素ごとに
  `step_i_iter` が数えを1減らし、0 になった要素だけを渡して数えを幅に戻す。数えは 1 から始まるので最初の要素は必ず渡す。
  幅が 0 以下なら数えが 0 に戻らず、最初の要素だけを渡して最後まで進む（終わりのない Range は止まらない）
- ほかの幅は `+` で進む: 終わりのない Range は `v, v + s, ...` を渡し続ける。終わりがあれば、`b <=> e` が 0 なら端を含むときだけ
  始まりを1つ、`b <=> b + s` が `b <=> e` と同じ向きなら、`v <=> e` が同じ向きのうち（端を含めば 0 のものまで）渡す
- ブロックなし: 数の Range でなければ `step` と引数を覚えた Enumerator（`RETURN_SIZED_ENUMERATOR`）。`size` は nil。
  `Range#%` は `step` と同じ（覚える名前が `%`）

## 意味論（`Eval.lean`）

- **整数の幅**（`strStepO`・`walkEveryLoop`）: 段階118 の `StrWalk` を進め、`step_i_iter` と同じ数え（Int）で渡す要素を選ぶ。
  `walkLoop` を変えずに、数えを持つ別の繰り返しにした（`walkLoop` の補題を保つため）。幅が Fixnum でなければ CRuby は `+` の枝に
  進むので意味論の対象外
- **String の幅**（`strPlusNext`）: `i` 番目は始まりに幅を `i` 回つないだ文字列。毎回の値が添字から求まるので `blockLoop` で回す
  （新しい繰り返しを足さない）。比べるのは段階118 の `charsCmp`（`String#<=>`）
- **始まりのない Range のブロックつきの `step`** は ArgumentError（それまでは数の Range でも意味論の対象外）
- 3つとも `stepMoreO` に足した（`blockSendO` には足さない。段階84 の注意）
- **ブロックなし**: `dispatchO` が始まりが String の Range の `step` を内部のメソッド `Range#%str_step`（`strStepEnumrM`）に渡し、
  `step` と幅を覚えた Enumerator を作る。Enumerator の種類（`enumrKinds`）に `("step", 引数あり)` を末尾に足した（既存の種類の番号は
  変わらない）。`each`・`next`・`map`・`with_index` などは、覚えた `step` をブロックつきで呼ぶ。幅を省いた形と、Enumerator の
  `size`・`inspect` は意味論の対象外
- `(r) % s` は `harness/ast.rb` が段階81 から `(r).step(s)` と同じ形に読むので、String の Range でも同じ。ただし CRuby の Enumerator は
  覚える名前が `%` なので `inspect` が違う（意味論では `inspect` を対象外にしているので出力の差にはならない）

## 証明（`StringRangeStepLemmas.lean`）

- `pickEvery k d ss`: 並び `ss` の先頭から `d` 個飛ばし、そこから `k` 個ごとに取った並び（数えが `d + 1` のときに渡す要素）
- `pickEvery_length`・`getElem_pickEvery`・`pickEvery_length_le`・`pickEvery_one`: 取る個数は `(ss.length + k - 1 - d) / k`、
  `j` 番目は `ss[d + j * k]`、幅 1 ならすべて
- `walkEveryLoop_inv`・`strStepO_inv`: `each` が渡す並び `ss` から `k` 個ごとに取った並びの `j` 番目でブロックが不変条件を進めれば、
  `step(k)` は受け手を返して `I (pickEvery k 0 ss).length` で終わる
- `sendBlock_srange_step`・`frangeBlockFallback_str_step`: 呼び出しの形（名前の表をカーネルが `rfl` でたどると再帰が深すぎるので
  `simp` で示す）

## 仕様（`tests/programs/string_range_step_spec.rb`・`Specs/StringRangeStepSpec.lean`）

- `join_step_walk_call`: `s = ""; (a..b).step(k) { |ch| s += ch }; s` は、`(a..b).each` の並び `ss` から `k` 個ごとに取った並びを
  つないだ文字列
- `count_step_walk_call`: `n = 0; (a..b).step(k) { |t| n += 1 }; n` は `ss.length` を `k` で割って切り上げた数
- `count_step_nums_call`: 数字だけの端なら、端の数の差 + 1 を `k` で割って切り上げた数

引数の `k` を Nat から Int に写した形（`Value.int ↑k`）で主張を書くと、カーネルの型検査が「deep recursion」で止まったので、
`k : Int` と `1 ≤ k` で書き、`k.toNat` で個数を言う。

## 差分テスト

- `tests/programs/string_range_step.rb`: 整数の幅の `step`（ブロックつき・なし、`%`、幅 1・大きい幅・0・負、端を含まない、数字だけの端、
  終わりのない Range の `first`、`break`、Enumerator の `map`・`each_with_index`・`select`・`next`・StopIteration）。CRuby・Spinel・
  意味論で一致する
- `tests/programs/spinel_bug_string_range_step.rb`・`reports/2026-12-06-string-range-step.md`（T30 に足した）: String の幅の `step` と、
  始まりのない Range の `step` の例外が Spinel だけ違う
- 手元で、でたらめな端（1〜3文字の英数字と記号）・幅（-1〜6 と String）・端を含むか、の 595 行を CRuby と意味論で比べてすべて一致した
  （make check には入れていない）

## 対象にしなかったもの

- String の Range の `step` に Fixnum でない Integer・Float・nil などを渡す形（CRuby は `String#+` の TypeError）、幅を省いたブロックなしの `step`
- `step` の Enumerator の `size`・`inspect`
- 回数が `2^970` を越える `ruby_float_step`、配列の `reverse_each` の Enumerator を包んだ Enumerator の `next`（段階117 から残るもの）
