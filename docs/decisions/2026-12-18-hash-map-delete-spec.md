# 値を集める Hash の繰り返しの途中の delete を使うメソッドの仕様（2026-12-18）

docs/decisions/2026-12-17-hash-delete-during-map.md の続き。意味論は変えず、その意味論で、ブロックが組を消す `map` を使う
メソッドの仕様を証明する。

## 組の渡し方を選べる補題

`blockLoop_hash_key_acc`・`hashIterO_key_acc` は、組のキーと値をブロックに渡す `hashEntryBlk` の形だけだった。引数が1つのブロックの
`map`・`count`（`%map_assoc`・`%count_assoc`）は、組の新しい配列 `[k, v]` をヒープの末尾に置いて渡す `hashAssocBlk` で回るので、
同じ補題が使えなかった。

- 組の渡し方 `W` を引数にし、「`hashEntry?` が読む組 `e` で `W` は `F e` を呼ぶ」ことを前提にした `blockLoop_hash_key_accW`・
  `hashIterO_key_accW` を足し、前の2つはその系にした（主張は同じ）。`hashSkipW_key_mem` も、どの `W` でも使える
  `hashSkipW_key_mem_entry`（いまの組の位置 `j` を `W` に渡し、その位置の組が `e`）の系にした
- `map_assoc_hash_key_acc`・`count_assoc_hash_key_acc`: 各回の条件は、組の配列を置いた後の状態でのブロックの値
- 渡し方ごとに補題を写す案もあったが、繰り返しの本体の証明が2つになるので、一般形1つと系にした

## メソッドの仕様（Specs/HashMapDelete.lean）

- `pairs(h)`（`h.map { |k, v| h.delete(v); [k, v] }`）: キーと値が Integer の Hash について、始めの組のキーを前から順に見て、
  まだ残っているキーの組を出して値をキーとする組を消すモデル `pairsVisit`（`pairsRun`）で、返す配列・残る組・ヒープの全体を示す
  （`pairs_call`）。作る配列は1回に1つで番地が決まるので、ヒープは等式で書ける
- `pair_keys(h)`（`h.map { |e| h.delete(e[1]); e[0] }`）: 引数が1つのブロックの版。同じモデルで、出した組のキーを並べた配列を返す
  （`pair_keys_call`）。組の配列は繰り返しが作るので、ヒープは `pairs` と同じになる
- テストプログラム tests/programs/hash_map_delete.rb に `pair_keys` を足した（CRuby・Spinel・意味論が一致）
