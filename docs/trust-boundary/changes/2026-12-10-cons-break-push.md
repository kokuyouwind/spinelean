# 配列と Range の each_cons の窓で、内の each が値つきの break で抜け、本体が外の配列に積む形

docs/decisions/2026-12-10-cons-break-push.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`elems_each_push_untilN`** | `ps.each { \|y\| break w if cond; r << ge }` は、条件が成り立つ最初の要素の前までの `ge` の値を `r` の配列に順に積み（`pushL`）、`break` したら `w` を返す。環境は変えず、ヒープは `r` の配列だけを書き換える（`lean/SpinelSem/ElemsEachPushLemmas.lean`） |
| `heap_set_arrGet` | 配列の番地をいまの中身で書き換えてもヒープは変わらない |
| **`Specs.ConsBreakPush.arr_cons_break_push_call`** | `r = []; a.each_cons(k) { \|w\| x = w.each { \|y\| break y * 2 if y < 0; r << y }; r << x if x.is_a?(Integer) }; r` は、窓ごとに前から 0 以上で続く要素と、次の負の要素（あれば）の2倍を積んだ列をつないだ配列を返す（`tests/programs/cons_break_push.rb`）。外は `arr_each_cons_stopsGEF`（書き換えてよい番地は `r` の配列だけ）、窓の中は `win_push` |
| **`Specs.ConsBreakPush.range_cons_break_push_call`** | `(lo..hi).each_cons(k) { \|w\| ... }`（内は同じ）は、同じ列をつないだ配列を返す。外は `range_each_cons_stopsGEF` |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/cons_break_push.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
