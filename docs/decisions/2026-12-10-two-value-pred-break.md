# 値を2つ渡す Enumerator の any?・all?・none? に利用者のブロックの break を通す（2026-12-10）

## 背景

値を1つ渡す Enumerator の `any?`・`all?`・`none?` は、利用者のブロックの `break` を通す `enumr_pred_TXB` になった
（docs/decisions/2026-12-10-one-value-pred-break.md）。値を2つ渡す Enumerator（`each_with_index`・`with_index`・`each_with_object`）の
`enumr_pred_twoTX`（docs/decisions/2026-12-09-pred-exc-restore.md）は、利用者のブロックが値を返すか例外で抜ける場合だけを扱っていた。
`map`（`enumr_map_stopsE_twoTB` 以降）は `break` を扱えるので、2値の `any?` なども1値の形にそろえる。

## 決めたこと

意味論は変えていない。EnumrTwoPredLemmas.lean の `enumr_pred_twoTX` を広げた `enumr_pred_twoTXB` を足した。
形は `enumr_pred_TXB` と同じで、ブロックに渡すのが分けた2つの値 `Y [x0, x1]` である点だけが違う。

- 利用者のブロック `Y` は、値を返す・例外で抜けるのほかに、`break`（`d` は呼び出し元より外の深さ、`d < st.frames.length`）で抜けてもよい
- そのときメソッドも同じ `break` で止まって `Q` を満たす。`%each_pack` が `break` のあとも書き換えた番地を戻すなら（`B`）、
  止まったときのヒープは `h` から `W0` だけを書き換えたもの
- `any?` などの本体が止まるときに使う内側の `break`（深さ `st.frames.length`）とは深さで分かれる

`enumr_pred_twoTX` は主張を変えず、`enumr_pred_twoTXB` の系にした（`Q` を「例外で、かつ `Q`」に絞ると `break` で止まる場合は起こらない）。
`enumr_pred_twoTB`・`enumr_pred_twoT`・`enumr_pred_two` はこれまでどおり `enumr_pred_twoTX` の系。

仕様の例は `tests/programs/hash_ewo_any_break.rb` の `any_break_add(h, k)`:
`r = h.each_with_object(k).any? { |kv, m| break nil if kv[1] < 0; kv[1] > m }` のあと `h[k] = 0` を足して `r` を返す。
`enumr_pred_twoTXB` に `hash_ewo_pack_stopsETX` を重ねる（`B` を真）。値は例外で抜ける `any_raise_add`（Specs/HashEwoPredRaise）の
`anyRaiseVal` と同じ（例外で抜けたあとの nil と、`break nil` の nil が一致する）。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内の `each` が受け手の Hash 自身を読んで別の Hash に書く形
- `all?`・`none?` の `break` の例、`with_index`・`each_with_index` の Enumerator への当てはめ
