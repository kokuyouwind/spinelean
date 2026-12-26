# 数のメソッドに、Integer でない数や境目の値を渡す（2026-12-26）

決定の記録は [docs/decisions/2026-12-26-numeric-methods.md](../../decisions/2026-12-26-numeric-methods.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `floatRoundN_pos_float` | `round(n)`（1 ≦ n < 2^31）は、どのモードでも、どんな Float でも、例外にならず Float を返す |
| `floatRoundSpinel_finite` | 有限の Float なら、Spinel の 15 桁からの丸めは値になる |
| `Specs.TrimmedReading.program_output` | `tests/programs/trimmed_reading.rb` 全体の出力（2つのモードで同じ） |
| `Specs.TrimmedReading.trimmed_float` | `trimmed(reading)`（`reading.round(15)`）は、どんな Float でも、例外にならず Float を返す |
| `Specs.FloatRound15.round15_spinel_10_6`・`round15_spinel_exact` | Spinel モードの `10.6.round(15)` と `-10.184399793733979.round(15)` の値。2つめは CRuby の値と違う |

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

主要定理（`Correct.lean`・`DenoteProof.lean` の `denote_correct` など）の主張は変えていない。次の補題と仕様の主張が変わった。

**`floatFloorCeilN_pos`**（`FloorCeilLemmas.lean`）と、それを使う **`bracket_call`**（`Specs/FloorCeil.lean`）に前提を1つ足した。弱める変更。

```lean
-- 前
theorem floatFloorCeilN_pos (mode : IntMode) (ceil : Bool) (f : Float.Model) (nd : Int) (h1 : 1 ≤ nd) (h22 : nd ≤ 22) :
    ∃ r, floatFloorCeilN mode ceil f nd = .ok (.float r)
-- 後
theorem floatFloorCeilN_pos (mode : IntMode) (ceil : Bool) (f : Float.Model) (nd : Int) (h1 : 1 ≤ nd) (h22 : nd ≤ 22)
    (hf : mode = .cruby ∨ nd ≤ 14 ∨ (floatRat f).isSome) :
    ∃ r, floatFloorCeilN mode ceil f nd = .ok (.float r)
```

`bracket_call` に足した前提は `(hx : c.mode = .cruby ∨ n ≤ 14 ∨ (floatRat x).isSome)`。理由: 本物の Spinel は `Float::INFINITY.floor(15)` と
`Float::NAN.floor(15)` で FloatDomainError を起こす。前の主張は「どのモードでも例外にならない」と言っていて、Spinel の動きと合わなかった。
CRuby モード、14 桁まで、有限の値については前と同じことを言う。

**`round15_spinel_out_of_model`**（`Specs/FloatRound15.lean`）を消し、値の定理 2 本に替えた。

```lean
-- 前
theorem round15_spinel_out_of_model : ∃ msg, floatRoundN .spinel (floatLit 106 (-1)) 15 = .error (.outOfModel msg)
-- 後
theorem round15_spinel_10_6 : floatRoundN .spinel (floatLit 106 (-1)) 15 = .ok (.float (floatLit 106 (-1)))
theorem round15_spinel_exact :
    floatRoundN .spinel (-(floatLit 10184399793733979 (-15))) 15 = .ok (.float (-(floatLit 10184399793733979 (-15))))
```

理由: 意味論が Spinel の 15 桁からの丸めを値にするようになり、「対象外になる」が成り立たなくなった。

**`dispatch_of_noObj`**（`RubyMLemmas.lean`）と **`dispatch_frange`**（`FloatRangeLemmas.lean`）に、Range に数や文字列を渡す新しい形でないという前提
（`rangeNArg f vs = false`・`rangeStrArg f vs = false`）を足した。どちらも `simp` が自動で埋めるので、使う側の文面は変わらない。

**`dispatch_frange_cover_range`**・**`dispatch_range_cover_frange`**（`FloatRangeMoreLemmas.lean`。`cover?` に Range を渡す形）にも、渡す Range の
端が数であるという前提を足した。弱める変更だが、`simp` が自動で埋める。

```lean
-- 前
theorem dispatch_range_cover_frange (call : Callee) (a b : Int) (c' d' : RangeEnd) (x y : Bool) :
    dispatch call (.range a b x) "cover?" [.frange c' d' y] c st =
      (.ok (.bool (coverRangeR (.int a) (.int b) x c' d' y)), st)
-- 後（足した前提。dispatch_frange_cover_range も同じ4つ）
    (hc : c' ≠ .nil := by simp) (hd : d' ≠ .nil := by simp) (hcs : c'.isStr = false := by simp)
    (hds : d'.isStr = false := by simp)
```

理由: 端のない Range（`2..`）や String の Range（`"a".."b"`）を渡す形は、CRuby の `r_cover_range_p` のとおりの `coverRangeAny` で計算する
ようになり、数だけを扱う `coverRangeR` とは別の式になった。

## 意味論の範囲

前は意味論の対象外で止まり、いまは値か例外になる形と、違う値だったので直した形。一覧は決定の記録にある。

## 信頼する基盤

読む前の書き換え `__sr_round_float` の、15 桁以上でちょうど半分の値の丸めを直した。
テストは `harness/numeric_method_check.rb`（`make check` の `numeric-method-check`）と、`tests/programs/` の `numeric_method_counts.rb`・
`numeric_method_operands.rb`・`float_round_exact_digits.rb`・`trimmed_reading.rb`。
`bin/spinelean check` の「Spinel モードだけ対象外」の見本（`tests/spinelean/spinel_out_of_model.rb`）は、`round(16)` が読めるようになったので、負の Float の分数乗に替えた。
