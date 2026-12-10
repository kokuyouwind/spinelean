# 端が Float の無限大の Range の step と、端が負の無限大の Range（2026-12-11）

## 背景

docs/decisions/2026-12-11-paren-seq-value.md の次の候補に、終わりが負の無限大の Range と `(a..INF).step(d)` を残した。
docs/decisions/2026-12-11-inf-range-fuel.md で `(a..INF).each` は示したが、`step` と負の無限大はまだ定理がなかった。

## 決めたこと

- 意味論は変えない。始まりが数で終わりが Float の Range の `step(s)` は、すでに CRuby の `range_step` と同じく
  `ruby_float_step`（`fstepO`）で回している。CRuby・Spinel・意味論で比べて、CRuby と意味論が一致することを確かめた。
- 終わりが幅の向きの無限大（`(a..INF).step(d)`、幅が負なら `(a..-INF).step(d)`）では、回数 `floatStepSize` は無限大で、
  値は終わりのない `a.step(nil, d)` と同じ `i * d + a`（`fstepInfVal`）になる。端を含まない `(a...INF)` の回数も無限大なこと
  （`floatStepSize_stepInfEnd_excl`）を示し、`range_step_inf_breaks` で `break` で止まる呼び出しの値を示す。
- 幅が Integer のとき、倍精度にした幅が正（負）の有限の値なことは前提にする（`PosStep`・`NegStep`）。0 でない Integer を倍精度に
  すると 0 にならないことの一般の補題は、`Float.Model` の `pack` と `unpack` の往復をたどる必要があり、今回は入れない。
- 始まりが負の無限大の Range の `cover?`・`include?` は終わりだけで決まる（`frangeCover_neginf`）。終わりが負の無限大の Range の
  `each` は何も渡さない（`each_negInf_empty`）。
- 仕様の例 `tests/programs/inf_range_step.rb`（`Specs.InfRangeStep`）。

## Spinel の差

固定版（2814693f6）と upstream（2026-12-11 の master 008ec824b）の両方で、次の2つが CRuby と違う。下書きを非公開 Artifact
「Spinel バグ報告の下書き」に足した（束 T29）。

- `(1..INF).step(2.5) { ... }`（始まりが Integer で幅が Float）が RangeError「range too large to materialize」になる。
  幅が Integer か、始まりが Float なら動く（reports/2026-12-11-inf-range-float-step.md）。
- `(1..-INF).step(-2) { ... }` が最初の値 `1.0` だけを渡して Range を返す。幅が `-2.0` なら RangeError
  （reports/2026-12-11-neg-inf-range-step.md）。
