# 値を集める Hash の繰り返しの途中の delete（2026-12-17）

docs/decisions/2026-12-17-hash-delete-during-each.md の続き。前は、`each` と `select!` などの書き換えの繰り返しだけが、まだ渡していない
組の `delete` を飛ばし、`map`・`sum`・`count` と Enumerable の本体（`%each_assoc` を通る `find`・`any?`・`inject`・`each_with_object`・
`min_by` など）は、消えた組に来たら意味論の対象外にしていた。この段階で、これらも CRuby と同じく飛ばす。

## CRuby の挙動（CRuby 4.0.4 で確認）

- `map`・`sum`・`count` と Enumerable の本体は、どれも `rb_hash_foreach`（`each` と同じ st_table の繰り返し）で回るので、
  まだ渡していない組を消すと、その組は渡されず、集めた値にも入らない（`map` の配列が短くなる、`count`・`sum` に数えない）
- `select`・`reject` の写しを回すもの（`hashSelO`）は、前から元の Hash の書き換えに影響されない

## 意味論（Eval.lean）

- `hashSkipW` の引数 `skipOk` を消した。飛ばす回は、どの繰り返しでも何もせず、飛ばした印 `hashSkipMark`（`.obj "%skip" []`。
  Ruby のクラス名は `%` で始まらないので、ブロックの値とは重ならない。`select` の `selMark` と同じ考え）を集める
- `hashIterO` は、集めた値を続き `k` に渡す前に `hashDropSkips` で印を除く。組の数が始めたときと同じなら
  （繰り返しの間は新しいキーを足せないので、何も消えておらず、印もない）集めた値をそのまま渡す。こうしておくと、組を消さない
  プログラムの意味は前とまったく同じで、組を消さないブロックについての既存の補題（`sum_hash_pure` など）はそのまま通る
- 印を無条件に除く形も考えたが、それだとブロックの値が印でないことを既存の補題の前提に足すことになる（弱める変更）ので、
  組の数で分ける形にした

## 証明（HashIterDeleteLemmas.lean）

- `blockLoop_hash_key_acc`: 不変条件を「何回目か・それまでに集めた値・状態」の3つにした、ブロックが組を消し値を書き換えてよい
  値を集める繰り返し。ブロックは組を増やさない（組の数が減るか同じ）ことと、ブロックの値が印でないことを各回の条件にする
- `hashIterO_key_acc`、`map_hash_key_acc`・`count_hash_key_acc`: `hashIterO` と `map`・`count` の形

## Spinel

Spinel 2026.10.25 は、`map`・`count`・`sum` で、まだ渡していない組を消す形の多くは CRuby と一致するが、変数に別の Hash を
入れ直すプログラムでは `map` が始めたときの組の数だけ回って `[4, nil]` を足し、`inject`・`each_with_index` は消した組も渡す。
報告候補の下書き reports/2026-12-17-hash-delete-during-map.md（束 T10・優先度 B）。テストは tests/programs/hash_map_delete.rb
（3者一致）と tests/programs/spinel_bug_hash_delete_during_map.rb（`# spinel-bug:`）。
