# memo の Hash の同じキーに2度以上書く each_with_object の Enumerator（2026-12-12）

## 背景

docs/decisions/2026-12-12-ewo-enumr-hash-memo.md では、`each_with_object(memo)` の Enumerator のブロックが memo の Hash に
`w[k] = v` で組を足す形を、キーがどれも違う場合に限って書いた。同じキーが2度来ると `hashInsert` は末尾に足さずに値だけを置き換えるので、
組の数は足した回数と合わなくなる。この形は次に回していた。

## 決めたこと

意味論は変えていない。組の列は、すでにある `setL [] (fun j => .int (f j)) w 0 i`（`ElemsEachSetLemmas`。`i` 回の `hashInsert` を順に
重ねたもの）のまま持ち、キーの関数 `f : Nat → Int` の言葉で読み直す補題を新しい `HashMemoRewriteLemmas` に置いた。

- `lookup_setL_int`: キー `k` の検索は、最後に `k` を書いた位置 `lastHit f k i` の値
- `length_setL_int`: 組の数は、違うキーの数 `distinctCnt f i`
- `lookup_setL_cnt`: `w[k] += 1` の形（値がそれまでに書いた回数）なら、既定値 0 で補った検索はキーを書いた回数 `hitCnt f k i`
- `distinctCnt_fmod`: 続いた整数 `lo, lo + 1, …` を `k` で割った余り（`Int.fmod`、`0 < k`）の違うものの数は、整数の数と `k` の小さいほう

土台は整数のキーの `hashInsert` の検索と長さ（`lookup_hashInsert_int`・`length_hashInsert_int`）。キーが整数なら `keyNorm` は何もしないので、
`hashLookup` は `List.lookup` で言える。

`%each_pack` の約束と受け側は、キーがどれも違う形と同じ（書き換えてよい番地 `W` に memo の Hash の番地を入れる）。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `range_mod_until_call` | `m = {}; (lo..up).each_with_object(m).any? { \|x, w\| break nil if x < 0; w[x % k] = x; x > t }; m.size` | 書いた値の数と `k` の小さいほう（`firstStopVal`） |
| `parity_seen_count_call` | `m = Hash.new(0); xs.each_with_object(m).count { \|x, w\| break -1 if x < 0; r = x % 2; w[r] += 1; w[r] > 1 }` | 同じ偶奇の要素が前にもあった要素の数（`breakCntVal`、負があれば -1） |
| `all_residues_index_call` | `m = {}; xs.each_with_object(m).find_index { \|x, w\| break nil if x < 0; w[x % 3] = x; w.size == 3 }` | 余りが 3 通りそろった位置（`breakIdxVal`） |
| `parity_last_find_call` | `m = {}; xs.each_with_object(m).find { \|x, w\| break nil if x < 0; w[x % 2] = x; x > t }` | nil か、組 `[xs[i], memo]`（memo は `setL`、偶奇ごとに後の要素が置き換える） |

仕様は tests/programs/range_arr_ewo_hash_memo_rewrite.rb（`Specs/RangeArrEwoHashMemoRewrite`）に書いた。CRuby・Spinel・意味論の出力は一致した。

`w[r] += 1` は `harness/ast.rb` が `w[r] = w[r] + 1` と読む（添字が変数のときだけ）ので、ブロックの中で `r = x % 2` と変数に置いた。
