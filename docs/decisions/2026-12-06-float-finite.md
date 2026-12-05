# 段階104: 整数を倍精度にした値の有限性、`kth_value`、Integer の受け手の Float の終わりのない `step`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階103 の「残したこと」から選んだ。
意味論は変えていない。凍結した主張も、既存の補題の主張も変えていない（足したのは新しい定理だけ）。

## 整数を倍精度にした値は有限（`lean/SpinelSem/FloatFiniteLemmas.lean`）

段階103 の `float_step_inf_breaks` は次の2つを前提にしていた。

- `hidx`: 添字 `i ≤ N` を倍精度にした値 `intToFloat i` が無限大より小さい
- `hsz`: 終わりを幅の向きの無限大にした `floatStepSize` が無限大

Lean のコアの `Float.Model` には性質の補題がない（コアの説明にも「補題は足さない」とある）ので、丸めと詰める操作を直接たどった。

- `ofInt_bnd`: `|n| < 2^K` なら、`UnpackedFloat.ofInt` の結果は 0 か、指数が `K + 1` 以下の有限の値。
  `round` → `roundWithAccuracy` の2回の `shiftToExponent` と仮数の丸め（`+1` まで）を、不変条件
  「`e ≤ K` かつ仮数 `< 2^(K - e)`」（`MantBnd`）でたどる
- `ofInt_isFinite`・`intToFloat_isFinite`: `|n| < 2^970` なら有限。`pack` が無限大にするのは指数の欄があふれるとき
  （`e + 1075 ≥ 2047`）だけなので、指数が 971 以下なら有限
- `intToFloat_lt_inf`: 上の形の `hidx`
- `floatStepSize_infEnd`: 始まり `a` が有限で、幅 `u` が 0 でも無限大でも NaN でもなく向きが決まっていれば（`StepDir`）、
  回数は無限大。`(±∞ - a) / u = +∞`、誤差の項も `+∞` になり `0.5` に切り詰められ、`floor(+∞ + 0.5) = +∞` から先は
  どの枝でも `+∞`。`|u|` が正の有限の値のままなことは、`unpack` した有限の値の指数が 971 以下なこと（`unpack_finite_exp_le`）と、
  正の値を詰め直すと符号が正のまま（`pack_pos_finite`）なことから示した

`2^970` は証明しやすい上限で、本当の境目（`2^1024 - 2^970` 付近）より小さい。止まるまでの回数が `2^970` を越えるプログラムは
実際には走らないので、仕様の前提としては十分と判断した。

## 前提を外した `step` の補題（`lean/SpinelSem/FloatEndlessStepLemmas.lean`）

- `float_step_inf_breaks_fin`: `float_step_inf_breaks` の `hsz`・`hidx` を、`a` が有限なことと `N < 2^970` に置き換えた形
  （段階103 の補題の系として示した）
- `int_float_step_inf_breaks`: 受け手が Integer `a` で幅が Float の `a.step(nil, u) { ... }`。CRuby の `num_step` と同じく、
  意味論（`numStepO` の終わりが nil の枝）は受け手を倍精度にして `ruby_float_step` で回す。`|a| < 2^970` のこと

## `kth_value`（`lean/SpinelSem/EndlessWithIndexLemmas.lean`・`Specs/EndlessWithIndex.lean`）

`a.step(nil, s).each_with_index.each { |v, i| if i == k then break v end }`。ブロックなしの `Enumerator#each_with_index` は
`enumrWithIndexE (.int 0)` で `with_index` を添字 0 で覚えた Enumerator を作る（`each_with_index_enumr`）。その `each` は
段階103 の `%with_index_each` に渡るので、`enumr_aseq_inf_wi_each` を `o = 0` で使えた。

## テストプログラム

`tests/programs/endless_with_index.rb` に `int_float_over(a, lim)`（`a.step(nil, 0.5) { ... }`）を足した。Spinel は
`1.step(nil, 0.5) { ... }` で TypeError になる（既知の `reports/2026-12-04-float-step-endless-block.md`、束 T26）ので、
その下書きを `spinel-bug` の印に足した。

## 残したこと

- `map.with_index(1).each` のような、元のメソッドがブロックの値を使う `with_index` の Enumerator の `each`（Spinel が CRuby と違う）
- 外の変数に書いて `break` するブロック（`first_index_over_var`）の仕様
- `float_over_call` などの `K < 2^970` も外すには、回数が `2^970` を越えたあとの `ruby_float_step` の挙動まで追う必要がある
