# 段階291: 値を集める Hash の繰り返しの途中の delete

docs/decisions/2026-12-17-hash-delete-during-map.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`blockLoop_hash_key_acc`** | ブロックが組を消し、値を書き換えてよい、値を集める Hash の繰り返し。不変条件は何回目か・それまでに集めた値・状態の3つ。集めた値は渡した組でのブロックの値を順に並べたもの（HashIterDeleteLemmas.lean） |
| **`hashIterO_key_acc`** | `hashIterO` の続きには、上の集めた値をそのまま渡す（飛ばした印は残らない） |
| **`map_hash_key_acc`**・**`count_hash_key_acc`** | `h.map { \|k, v\| ... }` は集めた値の新しい配列を返し、`h.count { \|k, v\| ... }` は集めた値のうち真のものの数を返す |
| **`hashSkipW_key_not_mem`** | 主張の結論を「`nil` を返す」から「飛ばした印 `hashSkipMark` を返す」に変えた（意味論の変更に合わせたもの。下記） |

## 主張の変更

凍結した主張は変えていない。意味論の `hashSkipW` から引数 `skipOk` を消したので、`hashSkipW` を含む補題
（`hashSkipW_same`・`hashSkipW_key_mem`・`blockLoop_hash_inv`・`blockLoop_hash_pure`・`blockLoop_assoc_dyn`・`blockLoop_assoc_mut`・
`blockLoop_assoc_stops`・`hashSkipW_congr`・`hashSkipW_eventually`・`hashIterO_congr`・`hashIterO_eventually`）は、主張から
その引数（どの値でも成り立つ形だった）を除いた。`hashSkipW_key_not_mem` は、前は `each`（`skipOk = true`）のときに `nil` を
集めると言っていたのを、どの繰り返しでも飛ばした印を集める、にした。`blockLoop_hash_key_inv` の主張は同じ。

## 意味論の範囲

`map`・`sum`・`count`・`%map_assoc`・`%count_assoc`・`%each_assoc`（Enumerable の本体の `find`・`any?`・`inject`・`each_with_object`・
`min_by` など）の途中で、まだ渡していない組を `delete` すると、前は意味論の対象外だった。CRuby と同じく、その組を渡さず、集めた値にも
入れないようにした。組を消さないプログラムの意味は変わらない（`hashDropSkips` は組の数が同じならそのまま）。テストプログラム
tests/programs/hash_map_delete.rb（CRuby・Spinel・意味論が一致）と tests/programs/spinel_bug_hash_delete_during_map.rb（Spinel が違う）。

## 信頼する基盤

変えていない。
