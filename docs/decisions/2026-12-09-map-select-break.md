# 値を2つ渡す Enumerator の `map`・`select`・`count`・`uniq` で、利用者のブロックの `break` を扱う（2026-12-09）

## 背景

docs/decisions/2026-12-09-hash-break-restore.md で、Hash の `%each_assoc` を回す呼び出しに `ChunkStopsETB`（`break` で抜けたあとも
回しているあいだだけ書き換えた番地 `T` が戻る約束）を当てはめた。`map`・`select`・`count`・`uniq` の一般の補題
（`enumr_map_stopsE_twoT`・`enumr_select_stopsET`・`enumr_count_twoT`・`enumr_uniq_twoT`）は、利用者のブロックが「値を返すか例外で
抜ける」ことしか扱っておらず、ブロックを `break` で抜ける `h.each_with_object(k).map { |kv, m| break if ...; ... }` の仕様を
書けなかった。本体は自分では `break` しないので、`ChunkStopsETB` を当てはめるには、利用者のブロックの `break` を外へ通す形が要る。

## 決めたこと

意味論は変えず、4つの補題を `B` つきの形に広げた。

- `enumr_map_stopsE_twoTB`（`MapExcLemmas.lean`）・`enumr_select_stopsETB`（`SelectExcLemmas.lean`）・`enumr_count_twoTB`
  （`EnumrTwoCountLemmas.lean`）・`enumr_uniq_twoTB`（`EnumrTwoUniqLemmas.lean`）
  - `%each_pack` の約束を `ChunkStopsETB B` にする
  - 利用者のブロックの前提 `hY` に3つ目の場合を足す: `break` で抜け（深さ `d` は呼び出し元の `frames` の長さより小さい。つまり
    メソッドの外を指す）、`B` のもとで `W0` だけを書き換え、`Q` を満たす
  - 結論に3つ目の場合を足す: メソッドも同じ `brkOut d w` で止まって `Q` を満たし、`B` のもとで止まったときのヒープは `h` から `W0`
    （`map`・`select` は結果の配列の番地も）だけを書き換えたもの
  - 本体の中の `callBlockO` は深さの違う `brkOut` を通り抜ける（`callBlockO_brkOut_ne`。`EndlessIndexLemmas.lean` から
    `YieldProtocol.lean` へ移した）
- 元の補題（`*_twoT`・`*_stopsET`）は、主張を変えずに `B` が偽の系にした（`Q` を「例外である」ことと合わせた述語にして、結論の
  `break` の場合を消す）

### 仕様の例（`tests/programs/hash_ewo_break_restore.rb`・`Specs/HashEwoBreakRestore.lean`）

- `map_then_add_call`: `h.each_with_object(k).map { |kv, m| break nil if kv[1] > m; kv[1] }` のあとに `h[k] = 0` を実行するメソッドは、
  値が `k` より大きい組があれば nil、なければ組の値の配列を返し、どちらでも RuntimeError にならず Hash は `k` に 0 を足したものになる
- `count_then_add_call`: `count { |kv, m| break -1 if kv[1] > m; kv[1] > 0 }` で同じこと（-1 か、値が正の組の数）

## 見送ったこと

- 値を1つ渡す `enumr_map_stopsE`・`enumr_select_stopsE`（`T` のない形）と `enumr_uniq_one`・`reject`・`filter_map` の `break` 版:
  Hash の `each_with_object` 以外に今すぐ当てはめる先がない。同じ書き換えでできる
- 例外で抜けたあとも `T` が戻る形: 次の候補に残す

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 例外で抜けたときも `T` が戻る形（`rescue` のあとに新しいキーを足す仕様）
- `select`・`uniq` の `break` 版の仕様の例、値を1つ渡す形への同じ広げ方
- docs/decisions/2026-12-08-hash-slice-cons-direct.md の残り: 内の `break` が値を持つ形、`pairs_each_add_upto` の条件を一般の述語にした形
