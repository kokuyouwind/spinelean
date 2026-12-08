# Hash の each_slice・each_cons の区切り・窓の中身（組）を使う仕様

docs/decisions/2026-12-08-hash-slice-cons-contents.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`assocSliceR_at`**・**`assocConsR_at`** | 区切り・窓の配列の `t` 番目は、Hash の `j * n + t` 番目（窓は `j + t` 番目）の組 `[k, v]` の配列（`HashSliceConsContentsLemmas.lean`） |
| **`arrIndex_pair_zero`**・**`arrIndex_pair_one`**・**`tailSum`** | 組の配列の 0 番目・1 番目と、後ろから `c` 個の和 |
| **`Specs.HashSliceConsContents.hash_slice_first_vals_call`** | `h.each_slice(k).with_index(1).reverse_each` で区切りの最初の組の値を足す（例外で抜ける） |
| **`Specs.HashSliceConsContents.hash_cons_first_keys_call`** | `h.each_cons(k).with_index(1).reverse_each` で窓の最初の組のキーを足す（`break` で抜ける） |
| **`Specs.HashSliceConsContents.hash_cons_vals_into_call`** | 同じ回し方で、利用者のブロックが配列に値を積む（ブロックがヒープを書き換える形） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_contents.rb`（CRuby と意味論が一致する。Spinel はコンパイル時に
断る）を足した。

## 信頼する基盤

変えていない。
