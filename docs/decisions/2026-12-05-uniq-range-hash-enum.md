# 段階91: 状態を変えるブロックを渡す Range・Hash・include Enumerable の `uniq`（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階90 の「次にやること」の
「Range・Hash・include Enumerable のクラスで、状態を変えるブロックを渡す uniq」を選んだ。
意味論（`Eval.lean`）と `harness/ast.rb` は変えていない。凍結した主張も変えていない。

## CRuby と意味論の挙動

組み込みの Range・Hash と `include Enumerable` のクラスの `uniq` は、CRuby では Enumerable#uniq（enum.c の `enum_uniq`）が `each` で
ブロックを呼び、ブロックの値を Hash のキーにして、はじめて出た要素を集める。Array#uniq と違い、要素が1つ以下でもブロックを呼ぶ。
Hash の `each` は組ごとに新しい配列 `[k, v]` を作って渡す。

意味論の `uniq` は段階46 から同じ本体（`enumUniqE`）を Range・Hash・`include Enumerable` に使っていて（Hash は `%each_assoc`）、
足りなかったのは状態を変えるブロックの一般の仕様だけだった。`tests/programs/uniq_range_hash.rb` で CRuby・Spinel・意味論
（両モード）が一致することを確かめた。

## 何を示したか

- `ShiftUniqLemmas.lean`: `uniq_blk_step`。`uniq` の本体がブロックを1回呼ぶ段を、作業用の Hash と結果の配列の形（`UniqInv`）で言う。
  Array・Range・Hash・`include Enumerable` のどれもこれを使う。段階90 の `arr_uniq_blk_mut_inv` の証明もこれに寄せた（約90行減。
  主張は変えていない）
- `UniqEnumLemmas.lean`:
  - `range_uniq_blk_inv`: 組み込みの Range（`rangeVals lo up x`）
  - `hash_uniq_blk_inv`: 組み込みの Hash。ブロックが受け取るのは組ごとに作った配列なので、結果は組の配列の番地の列 `ps`
    （`PairsAt` で組の列 `es` を順に指す）を使って `uniqKeysL (ps.map (.ref "Array")) (ks.map keyNorm)` と書く。`%each_assoc` の間は
    Hash の `each` の数を1つ増やしているので、ブロックには `W` に Hash の番地を足した形の `HeapUpd` を渡す
  - `enum_uniq_blk_inv`: `include Enumerable` のクラス。前提は新しい `each` の約束 `EachYieldsW`
  - `EachYieldsW`: 段階44 の `EachYields` からヒープの条件を外し、ブロックがヒープ・出力・`frames` を書き換えてよい形にした。
    `EachYields` はこの系（`eachYields_of_eachYieldsW`）。`uniq` の本体のブロックは作業用の Hash と結果の配列を書き換えるので、
    `EachYields` では `uniq` を言えない
  - `yieldBlkO_of_blockO`: `yield` で呼ばれる1引数のブロックは、`frames` の先頭をローカル変数にして組み込みの繰り返しの形のブロックを
    走らせたものと同じ。これで `include Enumerable` の場合も `uniq_blk_step` を使える

## 例（`tests/programs/uniq_range_hash.rb`・`Specs/UniqRangeHash.lean`）

- `range_batch_heads_call`: `(lo..hi).uniq { |x| i += 1; (i - 1) / k }`。ブロックの1回は段階88 の `UniqStateful.batch_blk_step` をそのまま使った
- `hash_uniq_seen_call`: `h.uniq { |k, v| seen << k; v }`。ブロックは別の配列 `seen`（`W` の番地）に足す
- `trio_uniq_count_call`: `include Enumerable` の `Trio` の `t.uniq { |x| calls += 1; x % 2 }`。`Trio#each` の `EachYieldsW` を `each_yieldsW` で示した
- ファイル全体の出力は両モードで証明した（値が1つ・空の Range、組が1つの Hash、出力するブロックを含む）

## 見送ったもの

- ブロックが受け手を書き換える Range・Hash・`include Enumerable` の `uniq`。Range は書き換えられない。Hash は `each` の間に新しいキーを
  足すと RuntimeError で、値の書き換えや削除は CRuby の st_table の挙動に依る。`include Enumerable` は `each` の書き方次第。
  どれも次の段階で CRuby の挙動を確かめてから扱う
- ブロックなしの Range・Hash・`include Enumerable` の `uniq` の一般の仕様

## Spinel との差

見つからなかった（Range・Hash は値が1つ以下でもブロックを呼ぶ点も CRuby と同じ）。
