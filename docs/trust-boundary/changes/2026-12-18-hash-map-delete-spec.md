# 段階292: 組を消す map を使うメソッドの仕様

docs/decisions/2026-12-18-hash-map-delete-spec.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hashSkipW_key_mem_entry`** | キーがまだ残っていれば、`i` 回目は、いまの組でのそのキーの位置を `W` に渡す（`W` はどの形でもよい。HashEachDeleteLemmas.lean。`hashSkipW_key_mem` はその系） |
| **`blockLoop_hash_key_accW`**・**`hashIterO_key_accW`** | 値を集める Hash の繰り返しの、組の渡し方 `W` を選べる形（HashIterDeleteLemmas.lean。`blockLoop_hash_key_acc`・`hashIterO_key_acc` はその系） |
| **`map_assoc_hash_key_acc`**・**`count_assoc_hash_key_acc`** | 引数が1つのブロックの `h.map { \|e\| ... }`・`h.count { \|e\| ... }`（`%map_assoc`・`%count_assoc`）で、ブロックが組を消し、値を書き換えてよい版 |
| **`sendBlock_hash_map_assoc`** | 引数が1つのブロックを渡す Hash の `map` は `%map_assoc` になる |
| **`pairs_call`** | tests/programs/hash_map_delete.rb の `pairs(h)`（`h.map { \|k, v\| h.delete(v); [k, v] }`）が返す配列・残る組・ヒープの全体を、キーを順に見るモデル `pairsVisit` で示す（Specs/HashMapDelete.lean） |
| **`pair_keys_call`** | 同じファイルの `pair_keys(h)`（`h.map { \|e\| h.delete(e[1]); e[0] }`）が、`pairs(h)` の出す組のキーを並べた配列を返し、ヒープは `pairs(h)` と同じになること |

## 主張の変更

凍結した主張は変えていない。`blockLoop_hash_key_acc`・`hashIterO_key_acc`・`hashSkipW_key_mem` は、主張を変えずに一般形の系にした。

## 意味論の範囲

意味論は変えていない。tests/programs/hash_map_delete.rb に `pair_keys` を足した（CRuby・Spinel・意味論が一致）。
