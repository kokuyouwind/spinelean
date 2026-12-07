# `with_index(o)` の Enumerator を `reverse_each` で包んで回す形

docs/decisions/2026-12-08-wi-reverse-each.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_reverse_each_stopsGH`** | Enumerator の `reverse_each { ... }` の一般形を、渡す値をヒープの関係 `Rout` で言う形に広げたもの。中が渡した `n` 個の値を後ろから渡す（`revR n Rout`）。`Rout` は中の値の関係から従い、`Win` の番地の書き換えとヒープの末尾への追加で崩れないこと（`EnumrRevNextLemmas.lean`） |
| `enumr_reverse_each_stopsGEM` | 主張は変えず、`enumr_reverse_each_stopsGH` の `Rout := seqR ys` の系にした |
| `chunkStopsE_rebase` | `ChunkStopsE` の起点のヒープを、呼ぶときのヒープに取り直す（`WiRevEachLemmas.lean`） |
| `wiPairR_of_wiR`・`wiPairR_stab` | `with_index` の組の関係 `wiPairR` と、`lo` より前しか書き換えないなら崩れないこと |
| **`arr_wi_reverse_each_stopsE`** | 配列の `each` の Enumerator の `with_index(o)` の Enumerator を `reverse_each { ... }` で回すと、`i` 回目に組 `[xs[n - 1 - i], o + (n - 1 - i)]` を渡し、ブロックは成功して進むか `break` か例外で抜けてよい |
| **`Specs.WiRevEach.wi_rev_down_call`** | `xs.each.with_index(1).reverse_each { \|x, i\| raise IndexError if i < m; t += x * i }` を `rescue IndexError` で囲んだメソッドは、添字が `m` 以上の要素に添字を掛けた和（後ろから `min L (L + 1 - m).toNat` 個）を返し、出力を変えない（`tests/programs/rev_wi_rev_each.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`enumr_reverse_each_stopsGEM` は証明を一般形の系に置き換えただけで、主張は同じ。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/rev_wi_rev_each.rb` を足した（CRuby と意味論の出力が一致する。固定した版の
Spinel はこの形をコンパイル時に断るので `# spinel-refuses:` の印をつけた）。

## 信頼する基盤

変えていない。
