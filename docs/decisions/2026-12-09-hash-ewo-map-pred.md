# Hash の each_with_object の Enumerator を、値を2つ渡す Enumerator の map・any?・all?・none? に当てはめる（2026-12-09）

## 背景

docs/decisions/2026-12-09-hash-ewo-two.md で、Hash の `each_with_object(memo)`（ブロックなし）の Enumerator に `count`・`uniq`・`select`
を当てはめた。Hash の繰り返しは回しているあいだだけ Hash の番地を書き換えるので、`%each_pack` の約束は `ChunkStopsET` になる。
値を2つ渡す Enumerator の `map`（`enumr_map_stopsE_two`）と `any?`・`all?`・`none?`（`enumr_pred_two`）は `ChunkStopsE` しか受けず、
Hash の場合に使えなかった。

## 決めたこと

意味論は変えず、補題と仕様の例を足した。

### 値を2つ渡す Enumerator の map・any?・all?・none? を `ChunkStopsET` を受ける形にする

- `enumr_map_stopsE_twoT`（`MapExcLemmas.lean`）: `%each_pack` が回しているあいだだけ番地 `T` を書き換えてよい形。`select` の
  `enumr_select_stopsET` と同じく、`T` が呼び出しの前のヒープの中にあること（`hT`。結果の配列の番地と重ならない）を前提にし、
  不変条件 `J` は `T` の書き換えで、`Q` は長さを変えない `T` の書き換えで崩れないことを前提にする
- `enumr_pred_twoT`（`EnumrTwoPredLemmas.lean`）: 同じく `any?`・`all?`・`none?`。書き換えて戻す番地は、止まったときの性質の名前 `T`
  とぶつからないよう `TW` と呼ぶ。止まったときの性質 `T` も長さを変えない `TW` の書き換えで崩れないことを前提にする。
  途中で止まった（`break` で抜けた）ときのヒープは「`h` から `W0` と `TW` の番地を書き換えたもの」とだけ言う。`ChunkStopsET` は
  `break` で抜けたあとに `TW` が戻ることを約束していないため（実際の Hash の `each` は `break` でも戻す。約束を強めるのは別の変更）
- 元の `enumr_map_stopsE_two`・`enumr_pred_two` は、`T`（`TW`）を空にした系として残した（`chunkStopsET_of_E`）。主張は変えていない

### 仕様の例（`tests/programs/hash_ewo_map_pred.rb`・`Specs/HashEwoMapPred.lean`）

- `hash_ewo_map_call`: `h.each_with_object(k).map { |kv, m| kv[1] + m }` は組ごとの値と `k` の和の新しい配列
- `hash_ewo_any_call`: `h.each_with_object(k).any? { |kv, m| kv[1] > m }` は値が `k` より大きい組があるかどうか
- `all?`・`none?` はファイル全体の出力の定理（`program_output`）だけ。補題は `any?` と同じ形で使える

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- `ChunkStopsET` に「`break` で抜けたあとも `T` が戻る」を足して、`any?` などが途中で止まったときのヒープを `W0` だけの書き換えに戻す
- docs/decisions/2026-12-08-hash-slice-cons-direct.md の残り: 内の `break` が値を持つ形、`pairs_each_add_upto` の条件を一般の述語にした形
