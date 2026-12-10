# all?・none? のブロックを利用者の break で抜ける例と with_index への当てはめ

docs/decisions/2026-12-11-all-none-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.EnumrAllNoneBreak.ewi_all_below_call`** | `xs.each_with_index.all? { \|x, i\| break i if x < 0; x < t }` は、負の要素にも `t` 以上の要素にも出会わなければ true、先に負の要素に出会えばその添字、先に `t` 以上の要素に出会えば false（`allBelowVal`）。出力は変えない |
| **`Specs.EnumrAllNoneBreak.wi_none_fixed_call`** | `xs.each.with_index(1).none? { \|x, i\| break nil if x < 0; x == i }` は、負の要素にも番号と等しい要素にも出会わなければ true、先に負の要素なら nil、先に番号と等しい要素なら false（`wiNoneVal`） |
| **`Specs.EnumrAllNoneBreak.ewo_none_break_add_call`** | Hash の `each_with_object(k).none?` を `break nil` で抜けたあとの `h[k] = 0` は RuntimeError にならず、値は `noneBreakVal`、Hash は `k` に 0 を足したもの |
| `Specs.EnumrAllNoneBreak.firstStopVal_of_none`・`firstStopVal_of_some` | 最初に止まる位置で値を書く `firstStopVal` の補題 |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/enumr_all_none_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
