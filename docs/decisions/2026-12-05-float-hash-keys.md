# 段階89: -0.0 と NaN を Hash のキーにする（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階88 の「次の候補」にあった
「NaN・-0.0 を Hash のキーにする（意味論のキーの比べ方を CRuby の `eql?`・`hash` に合わせる）」を選んだ。
凍結した主張（`Correct.lean`）は変えていない。凍結していない補題の主張を変えたもの（弱める方向を含む）は下の「主張の変更」にまとめた。

## CRuby の比べ方（CRuby 4.0.4 の hash.c・numeric.c・array.c）

Hash のキー、`uniq`・`tally`・`group_by`（どれも作業用の Hash を使う）、`Array#-` は、要素を `hash` と `eql?` で比べる。

- **-0.0 と 0.0**: `0.0.eql?(-0.0)` は真（`rb_float_eql` は C の `==`）で、`rb_dbl_hash` も -0.0 を 0.0 にそろえてから計算する。
  なので同じキー。表に残るキーは先に入れたほう（`{-0.0 => 1}` に `[0.0] = 2` を足すと `{-0.0 => 2}`）
- **NaN**: `rb_eql` は先頭で同一性（`obj1 == obj2`）を見て、違うオブジェクトなら `rb_float_eql` で偽になる。NaN は flonum に
  ならないので、`0.0 / 0.0` を2回計算すると別のオブジェクトで、別のキーになる。同じ変数に入れた NaN は同じキー

## 意味論の変更（`Eval.lean`）

- `keyNorm`（-0.0 を 0.0 にそろえ、ほかは変えない）と `hashLookup es k`（`keyNorm` でそろえてから `List.lookup`）
- Hash の `[]`・`[]=`・`key?` などは `hashLookup`、`hashInsert` は `keyNorm` で同じキーの組の値だけを置き換え（キーは元のまま）、
  `hashErase` は `keyNorm` で同じキーの組を取り除く
- 受けつけるキー: `hashKeyIn es k`。`hashKeyLike`（段階78 までの `hashKeyOk` と、どの Float も）で、NaN なら表にまだ NaN のキーが
  ないこと。リテラルは `hashLitKeysOk`（NaN が多くても1つ）
- `Hash#==`（`eqH`）: 右辺のキーを `hashLookup` で探す。左辺の NaN のキーを、NaN のキーがある右辺で探すときは対象外
- `Array#-`（`arrDiffO`）: 要素は `eqlLike`（`eqlPlain` とどの Float も）で、`keyNorm` でそろえて比べる。両辺に NaN があれば対象外
- `hashKeyOk`・`floatKeyOk`・`eqlPlain` の定義は変えていない（「`keyNorm` で変わらず NaN でもないキー」の意味で補題の前提に残る）

### 対象外にしたもの

意味論の Float は値で、オブジェクトの同一性を持たない。NaN どうしを比べる場面（表にもう NaN のキーがあるときに NaN で探す・足す、
リテラルに NaN が2つ、`-` の両辺に NaN、`==` の両辺の Hash に NaN のキー）は、CRuby では同じオブジェクトかどうかで結果が変わる
ので、意味論の対象外にした。NaN が1つだけなら結果は決まる（どのキーとも `eql?` でない）ので扱う。

`harness/ast.rb`（信頼する基盤）は変えていない。

## Spinel との差

`tests/programs/float_hash_keys.rb` で CRuby・Spinel・意味論が一致した（-0.0 と 0.0 は Spinel も同じキーとして扱う）。
NaN は Spinel が値で比べる（別々に作った NaN を同じキーにする）ので、CRuby と違う。意味論はその場面を対象外にしているので
差分テストには載らない。下書き `reports/2026-12-05-nan-hash-key-by-value.md`（束 T27、優先度 C。Spinel の Float は同一性を
持たないので意図的な仕様差かもしれない）。

## 一般の仕様

- `HashLemmas.lean`: `KeyAgrees es k`（`keyNorm` でそろえて `k` と同じキーは `k` だけ）なら `hashLookup`・`hashInsert`・`hashErase` は
  値の等しさの形と同じ（`hashLookup_of_agrees` など）。Float でないキーはいつも（`keyAgrees_rigid`、`hashLookup_int` などは simp 補題）、
  どのキーも `hashKeyOk` の表と `hashKeyOk` のキーもそう（`keyAgrees_ok`）。`hashLookup_map_pair`
- `ShiftUniqLemmas.lean`: `arr_uniq_eql_call`（ブロックなしの `uniq` は `uniqByL keyNorm xs`）、`arr_uniq_blk_eql_inv`（状態を変える
  ブロックの `uniq` は `uniqKeysL xs (ks.map keyNorm)`）。前提は `hashKeyLike` と NaN が多くても1つ。段階77 の `arr_uniq_call`
  （ArrayIndexLemmas.lean から移した）と段階88 の `arr_uniq_blk_inv` はこの2つの系（主張は変えていない）
- `ArrayIndexLemmas.lean`: `arr_diff_eql_run`（`eqlLike` の要素の `-`）
- `Specs/FloatHashKeys.lean`: `dedup_f_call`・`look_call`・`look_neg_zero`（`h[-0.0]` と `h[0.0]` はいつも同じ）・`drop_f_call`・
  ファイル全体の出力（両モード）

## 主張の変更（凍結していない補題。ユーザーの承認待ち）

意味論の比べ方を変えたので、どの表でも値の等しさで探すと述べていた補題は、-0.0 と 0.0 が両方に出る表（段階88 までは作れなかった）で
成り立たなくなった。docs/trust-boundary/statement-history.md に変更前後を書いた。

- `hash_get`・`hash_key`: 結論の `es.lookup k` を `hashLookup es k` に、前提の `hashKeyOk k` を `hashKeyIn es k` に（前提は広がる）。
  前の形は `hash_get_agrees`・`hash_key_agrees`（前提 `KeyAgrees es k` を足した系）
- `HashSame`（`eqH_hash_plain`・`binopM_hash_eq`・`binop_hash_eq`・`Specs.HashEq.same_map_call` の結論が使う）: 右辺を
  `hashLookup` で探す定義に。4本に前提 `hasNaNKey es = false ∨ hasNaNKey fs = false` を足した（弱める方向。段階88 までの意味論で
  作れた Hash には NaN のキーがないので、前に述べていた場面はどれもこの前提を満たす）
- `hashInsert`・`hashErase` の定義が変わったので、`hash_set` は文面は同じで意味が変わった（-0.0 と 0.0 を同じキーにする）
