# 値を1つ渡す Enumerator の any?・all?・none?・uniq の ChunkStopsETX 版（2026-12-10）

## 背景

Hash の Enumerator（`each`・`each_slice`・`each_cons`・`each_with_object`）の `%each_pack` は、回しているあいだだけ Hash の
「動いている `each` の数」を書き換え、`break` や例外のあとも戻す（`ChunkStopsETX`）。値を2つ渡す Enumerator のメソッドには
`enumr_pred_twoTX`・`enumr_uniq_twoTX` があり、値を1つ渡す Enumerator には `map`（`enumr_map_stopsE_TX`）・`select`・
`count`（`enumr_count_TX`、docs/decisions/2026-12-10-hash-enumr-lookup-select.md）があった。`any?`・`all?`・`none?`・`uniq` の
値を1つ渡す形の `ChunkStopsETX` 版はまだなく、次の候補に挙げていた。

## 決めたこと

意味論は変えていない。`enumr_pred_twoTX`・`enumr_uniq_twoTX` から、まとめた配列を `yield(x0, x1)` に分ける段を外した写しを
EnumrOnePredUniqLemmas.lean に足した。

- `enumr_pred_TX`: `any?`・`all?`・`none?`（本体 `enumrPredBody f b0 stopT`）
- `enumr_uniq_TX`: `uniq { ... }`。`uniq_one_step`（ブロック1回ぶん）をそのまま使う

`enumr_uniq_one`（`ChunkStopsE` 版）は証明を消し、`enumr_uniq_TX` の `T`・`B`・`X` を空にした系にした。主張は変えず、
定義する場所を EnumrOneUniqLemmas.lean から EnumrOnePredUniqLemmas.lean に移した（EnumrOneUniqLemmas.lean が `uniq_one_step` を、
新しいファイルがそれを使う順のため）。使っている Specs/EwoUniqSelect.lean は import を付け替えた。

仕様の例は `tests/programs/hash_each_pred_uniq_raise.rb` の2つ。どちらも Hash の `each` の Enumerator のブロックを例外で抜けたあと、
`rescue` して `h[k] = 0` で新しいキーを足す（数が戻っていなければ RuntimeError になる）。

- `any_raise_add(h, k)`: `h.each.any? { |kv| raise IndexError if kv[1] < 0; kv[1] > k }`
- `uniq_raise_add(h, k)`: `h.each.uniq { |kv| raise IndexError if kv[1] < 0; kv[0] > k }`

値を2つ渡す `each_with_object` 版（HashEwoPredRaise・HashEwoSelectUniqRestore）の写しで、ブロックの引数が1つになり、`k` を
外の変数として読む。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 外のブロックの書き換えを `Hash#[]=` などにした形（別の Hash に書く）
- `each_slice`・`each_cons` の Enumerator の `any?`・`uniq` の仕様の例（`hash_slice/cons_enumr_chunkStopsETX` に重ねる）
