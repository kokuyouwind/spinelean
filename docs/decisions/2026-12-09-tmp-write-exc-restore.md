# 例外で抜けたあとも、回しているあいだだけ書き換えた番地が戻る（2026-12-09）

## 背景

docs/decisions/2026-12-09-tmp-write-break-restore.md の `ChunkStopsETB B` は、`break` で抜けたあとも、回しているあいだだけ書き換えた
番地 `T`（Hash の「動いている `each` の数」）が戻ることを約束に入れた。例外で抜けた場合は何も言っていなかったので、
`begin h.each_with_object(k).map { ... raise ... } rescue ... end` のあとに `h[k] = 0` が RuntimeError にならないことを示せなかった。

意味論の `%each_assoc`（`Eval.lean` の `hashIterSet`）は、`break` でも例外でも、繰り返しの結果によらず数を1つ減らす
（CRuby の `hash_foreach_ensure` と同じ）。足りないのは約束の形だけだった。

## 決めたこと

意味論は変えず、約束と補題を広げた。

- `ChunkStopsETX B X`（`TmpWriteProtocol.lean`）: `ChunkStopsETB B` に例外についての `X` を足した形
  - 利用者のブロックの前提: 例外で抜けるとき、`X` のもとで `W` だけを書き換える
  - 結論: 例外で止まったとき、`X` のもとでヒープは `h` から `W` だけを書き換えたもの（`T` は戻っている）
  - `chunkStopsETB_of_X`・`chunkStopsETX_of_B`: `X` が偽の形と `ChunkStopsETB B` が行き来する
  - `break` の `B` と例外の `X` を分けたのは、`ChunkStopsETB` からの系を「`X := False` を入れるだけ」で作れるようにするため
    （1つの述語 `Error → Prop` にすると、行き来に `brkOut` かどうかの場合分けが要る）
- `%each_pack` の約束: `hash_ewo_pack_stopsETX`（Hash の `each_with_object` の Enumerator）・`hash_enum_chunkStopsETX`（Hash の `each` の
  Enumerator）。証明は `ETB` 版の例外の枝に `hashIterSet_restore` を当てるだけ。`ETB` 版は `X` が偽の系にした
- 値を2つ渡す Enumerator の本体: `enumr_map_stopsE_twoTX`・`enumr_select_stopsETX`・`enumr_count_twoTX`・`enumr_uniq_twoTX`。
  利用者のブロックの前提と結論の例外の場合に `X →` の書き換えの範囲を足した。`TB` 版は `X` が偽の系にした

### 仕様の例（`tests/programs/hash_ewo_raise_restore.rb`・`Specs/HashEwoRaiseRestore.lean`）

- `map_raise_add_call`: `r = h.each_with_object(k).map { |kv, m| raise IndexError if kv[1] > m; kv[1] }` を `rescue IndexError` で
  囲み、そのあとに `h[k] = 0` を実行するメソッドは、値が `k` より大きい組があれば nil、なければ組の値の配列を返し、どちらでも
  RuntimeError にならず Hash は `k` に 0 を足したものになる
- `count_raise_add_call`: `count { |kv, m| raise IndexError if kv[1] > m; kv[1] > 0 }` で同じこと（-1 か、値が正の組の数）

## 見送ったこと

- `each_slice`・`each_cons` の Hash の Enumerator（`hash_slice/cons_enumr_chunkStopsETB`）の例外版: 受け渡しの段 `chunkStopsETB_fwd`・
  `layer` と `slice/cons_blk_stepBH` の Q に例外の場合を足す必要がある。同じ広げ方でできるので次の候補に残す
- `any?`・`all?`・`none?`（`enumr_pred_twoTB`）の例外版: 同じく次の候補

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- `enumr_pred_twoTB`・Hash の `each_slice`・`each_cons` の例外版（`ChunkStopsETX` を受け渡しの段に通す）
- `select`・`uniq` の `break`・例外の仕様の例、値を1つ渡す形への同じ広げ方
- docs/decisions/2026-12-08-hash-slice-cons-direct.md の残り
