# `n.times` の Enumerator の例外で抜けてよい形と、ブロックつき `with_index` の `break` だけの形（2026-12-07）

## 背景

`with_index(o)` の一般の仕様（`docs/decisions/2026-12-07-wi-each-stops.md`）は、元の Enumerator の `%each_pack` の約束が
`ChunkStopsE`（ブロックが成功して進むか、`break` か例外で抜けてよい）なら、`each { ... }` もブロックつきの `with_index(o) { ... }` も
同じ約束で回ることを示した。`ChunkStopsW`（例外の場合を述べない形）の元については `each` の版だけがあった。また `n.times` の
Enumerator の `%each_pack` は `ChunkStopsW` の形（`times_packStopsW`）しかなく、`n.times.with_index(1) { ... }` のブロックが
例外で抜ける場合は書けなかった。

## 決めたこと

- `seq_enum_pack_E`: 覚えたメソッドの呼び出しが値の列を順に渡す組み込みの繰り返し（`blockLoop`）なら、`%each_pack` は
  `ChunkStopsE` の形。`seq_enum_pack_W` と同じ組み立てで、利用者のブロックが例外で抜けたときは `%each_pack` のブロックが
  変数を戻した状態で例外が外に出る（`enum_chunkStopsE` の例外の場合と同じ）
- `times_chunkStopsE`: その当てはめで、`n.times` の Enumerator の `%each_pack` は `ChunkStopsE` の形
- `enumr_with_index_stopsW`: ブロックつきの `with_index(o) { ... }` の `ChunkStopsW` 版。`enumr_with_index_stopsE` と同じ組み立てで、
  本体の繰り返しは既存の `wi_core_stopsW`
- `times_with_index_stopsE`・`times_wi_each_stopsE`: `n.times.with_index(o) { ... }` と `n.times.with_index(o).each { ... }` の、
  ブロックが例外で抜けてもよい形

既存の `seq_enum_pack_W`・`times_packStopsW`・`times_wi_each_stopsW` の主張と証明はそのまま残した（新しい補題から系として出せるが、
使っている補題が多いので書き直さない）。意味論は変えていない。

## 仕様（`tests/programs/times_stops.rb`・`Specs/TimesStops.lean`）

- `twsum(n, m)`: `n.times.with_index(1) { |x, i| raise IndexError if i > m; t += x * i }` を `rescue IndexError` で囲む。
  返す値は、最初の `min n.toNat m.toNat` 個の `x * (1 + x)` の和（`times_with_index_stopsE`）
- `rev_wsum(n, m)`: `n.times.reverse_each.with_index(1) { |x, i| break if i > m; t += x * i }`。`break` だけで抜ける形
  （`enumr_with_index_stopsW` に `revChain_chunkStopsL` を重ねる）

## Spinel との差

`reverse_each` の Enumerator の `with_index` のブロックに `break` があり、`break` せずに回り終わると、Spinel は
`Enumerator#with_index return value for a stored reverse_each enumerator (NotImplementedError)` で止まる。`break` したときと、
`break` のないブロックは CRuby と一致する。下書きは非公開の Artifact「Spinel バグ報告の下書き」の
`reports/2026-12-07-rev-with-index-break.md`（束 T33）。回帰の再現は `tests/programs/spinel_bug_rev_with_index_break.rb`。
