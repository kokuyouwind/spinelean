# 値を2つ渡す Enumerator の値を、メソッドごとに CRuby と同じに渡す

docs/decisions/2026-12-08-enumerator-values.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `ValsOther`・`ValsOther.denote_eq`・`ValsOther.of_meth`・`EnumObj.valsOther` | 覚えたメソッドの名前が値を2つ渡すものでも受けた値をそのまま渡すもの（`enumrValsKinds`）でもない Enumerator では、本体 `enumrValsE body` は `body` と同じ（`EnumrValsLemmas.lean`） |
| `ValsTwo`・`ValsTwo.denote_eq`・`ValsTwo.of_meth`・`EnumObj.valsTwo` | `each_with_index`・`with_index`・`each_with_object` を覚えた Enumerator では、本体は `body.splitYield`（`yield(%x)` を `yield(%x[0], %x[1])` に） |
| `yieldBlkO_split`・`dispatch_arr_get0/1`・`arraySendO_get0/1`・`isAVH_array_enumerator` | 引数が2つ以上のブロックは2要素の配列1つとその要素2つを同じに受けること、2要素の配列の `[0]`・`[1]`、配列は Enumerator でないこと |
| `enumr_map_stopsE_two`（`MapExcLemmas.lean`）・`enumr_filter_map_stopsE_two`（`SelectExcLemmas.lean`） | 値を2つ渡す Enumerator の `map`・`filter_map` の一般の仕様。`%each_pack` が渡す値が2要素の配列で（`hR2`）、ブロックがそれを分けても同じに受ける（`hsplit`）とき、`enumr_map_stopsE`・`enumr_filter_map_stopsE` と同じ結論 |
| `Specs.EwiMapRaise.*`・`Specs.EwiFilterMapRaise.*`・`Specs.WiSelfNext.*` | 主張は変えず、証明を `_two` の版に移した |

## 主張の変更

凍結した主張は変えていない。意味論の修正に合わせて、凍結していない Enumerator の `map`・`filter_map`・`take_while` の一般の補題
（`enumr_map_endWM`・`enumr_map_endW`・`enumr_map_yieldsW`・`enumr_map_errW`・`enumr_map_stopsE`・`enumr_filter_map_*`・
`enumr_take_while_*`・`enumr_pack_map_mut`・`enumr_pack_filter_map_mut` など）に、前提 `hvo : ValsOther h a`（覚えたメソッドが値を2つ渡す
ものでない）を足した。足す前の主張は、値を2つ渡す Enumerator では意味論の誤りに合わせたもので、修正後の意味論では成り立たない。
これらを使う具体的な補題（配列・Range・Hash・aseq・chunk・slice の Enumerator）は中で `hvo` を示すので、主張は変わらない。
値を2つ渡す Enumerator には `_two` の版を足した。

## 意味論の範囲

意味論の誤りを直した。値を2つ渡す Enumerator（`each_with_index`・`with_index`・`each_with_object`）の `map`・`collect`・`flat_map`・
`collect_concat`・`filter_map`・`count`・`all?`・`any?`・`none?`・`take_while`・`find_index`・`uniq`・`to_h` は、2つの値を分けて
ブロックに渡す（`enumrValsE`・`Expr.splitYield`）。`map`・`collect`・`flat_map`・`filter_map` を覚えた Enumerator は、元のレシーバが値を
2つ渡す Enumerator なら自分も値を2つ渡す（`enumrFwdNames`・内部のメソッド `%two`）。テストプログラム `enumerator_values.rb`・
`enumerator_values_chain.rb`（`# spinel-refuses:`）・`spinel_bug_ewi_one_param.rb`（`# spinel-bug:`）を足した。

## 信頼する基盤

変えていない。
