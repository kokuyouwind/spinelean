# Range の Enumerator の all?・none? を利用者の break で抜ける例

docs/decisions/2026-12-11-range-all-none-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `range_wi_chunkStopsE` | Range の `each` の Enumerator の `with_index(off)` の Enumerator の `%each_pack` は、`i` 番目に組 `[lo + i, off + i]` を渡す（例外・`break` で抜けてよい形。`arr_wi_chunkStopsE` の Range 版） |
| **`Specs.RangeAllNoneBreak.range_ewi_all_ne_call`** | `(lo..hi).each_with_index.all? { \|x, i\| break i if x > t; x != u }` は、`t` より大きい要素にも `u` と等しい要素にも出会わなければ true、先に `t` より大きい要素ならその添字、先に `u` と等しい要素なら false（`ewiAllNeVal`）。出力は変えない |
| **`Specs.RangeAllNoneBreak.range_wi_none_eq_call`** | `(lo..hi).each.with_index(1).none? { \|x, i\| break nil if i > t; x == u }` は、番号が `t` を越える前に `u` と等しい要素に出会えば false、先に番号が `t` を越えれば nil、どちらもなければ true（`wiNoneEqVal`） |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/range_all_none_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
