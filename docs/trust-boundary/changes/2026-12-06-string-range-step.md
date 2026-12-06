# 段階119: String の Range の `step`・`%`

docs/decisions/2026-12-06-string-range-step.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`walkEveryLoop_inv`**・**`strStepO_inv`** | String の Range の整数の幅 `k` の `step` は、`each` が渡す並び `ss` から `k` 個ごとに取った並び（`pickEvery k 0 ss`）の `j` 番目でブロックが不変条件を進めれば、受け手を返して `I (pickEvery k 0 ss).length` で終わる（`StringRangeStepLemmas.lean`） |
| `pickEvery_length`・`getElem_pickEvery`・`pickEvery_length_le`・`pickEvery_one` | 取る個数は `(ss.length + k - 1 - d) / k`、`j` 番目は `ss[d + j * k]`（`StringRangeStepLemmas.lean`） |
| `sendBlock_srange_step`・`blockSendO_srange_step`・`frangeBlockFallback_str_step` | 呼び出しの形（`StringRangeStepLemmas.lean`） |
| `walkEveryLoop_congr`・`walkEveryLoop_eventually`・`strStepO_congr`・`strStepO_eventually` | 評価器と翻訳の一致（`DenoteProof.lean`）のための、新しい繰り返しの fuel についての補題 |
| **`Specs.StringRangeStepSpec.join_step_walk_call`** | `s = ""; (a..b).step(k) { \|ch\| s += ch }; s` は、`ss` から `k` 個ごとに取った並びをつないだ文字列（`tests/programs/string_range_step_spec.rb`） |
| **`Specs.StringRangeStepSpec.count_step_walk_call`**・**`count_step_nums_call`** | `n = 0; (a..b).step(k) { \|t\| n += 1 }; n` は `ss.length` を `k` で割って切り上げた数。数字だけの端なら端の数の差 + 1 を `k` で割って切り上げた数（Spinel モードでは個数が int64 に収まる前提） |

## 主張の変更

凍結した主張は変えていない。String の Range の `step` と始まりのない Range のブロックつきの `step` を意味論に入れたので、
次の補題に前提を足した（どちらも既定値 `by simp` の自動の引数で、始まりが具体的な数なら呼び出し側は今までどおり省ける）。
始まりが数の Range については、変更前と同じことを言っている（変更前は始まりが nil・String のとき、意味論の対象外になることを言っていた）。

| 補題 | 変更前 | 変更後 |
| --- | --- | --- |
| `blockSendO_frange_step`（`FloatRangeLemmas.lean`） | 終わりが nil でない `(lo..hi).step(s) { ... }` は `fstepO` | 前提 `lo ≠ .nil`・`lo.isStr = false` を足した |

`dispatch_frange`（`FloatRangeLemmas.lean`）と `dispatch_of_noObj`（`RubyMLemmas.lean`）は、`dispatchO` に足した枝に当たらないことを
証明の中で示したので、主張は変えていない。

## 意味論の範囲

- String の Range のブロックつきの `step`: 幅が Fixnum（省略は 1）なら `rb_str_upto_each` の要素を `step_i_iter` の数えで選ぶ
  （`strStepO`・`walkEveryLoop`）、幅が String なら `+` で進む（`strPlusNext`）
- 始まりのない Range のブロックつきの `step` は ArgumentError（それまでは意味論の対象外）
- ブロックなしの `step(s)`・`(r) % s` は `step` と幅を覚えた Enumerator（`strStepEnumrM`、`enumrKinds` の末尾に `("step", 引数あり)`）
- 対象外: String の Range の `step` に Fixnum・String でない値を渡す形、幅を省いたブロックなしの `step`、その Enumerator の `size`・`inspect`
- テストプログラム: `string_range_step.rb`・`string_range_step_spec.rb`（CRuby・Spinel・意味論で一致）、`spinel_bug_string_range_step.rb`
  （`reports/2026-12-06-string-range-step.md`、T30）。手元で、でたらめな String の Range の `step` を 595 行、CRuby と意味論で比べて
  すべて一致した（make check には入れていない）

## 信頼する基盤

変えていない（`harness/ast.rb` は段階81 から `(r) % s` を `(r).step(s)` に読み、`step` のブロックつき・なしの呼び出しも読む）。
