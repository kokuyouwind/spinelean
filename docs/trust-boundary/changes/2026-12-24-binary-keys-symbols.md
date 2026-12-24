# バイナリの文字列のキーと式展開、識別子の形でない Symbol、ブロックつきの sum など（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-binary-keys-symbols.md](../../decisions/2026-12-24-binary-keys-symbols.md)。

## 補題と定理

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

- `lean/SpinelSem/SumLoopLemmas.lean`: `sumLoop_of_blockLoop`・`sumIterO_of_blockLoop`・`hashSumIterO_eq`（最後まで回る `sum` は、前と同じ
  繰り返しと等しい）、`sumLoop_brk`（`break` で抜ける）、`sumLoop_outOfFuel`（上限で尽きる）
- `lean/SpinelSem/Specs/SumUntilStop.lean`: `total_or_stop_call`（`stop` が配列にあれば -1、なければ合計）と、その補題 `sum_arr_brk`
- `lean/SpinelSem/DenoteProof.lean`: `sumLoop_congr`・`sumLoop_eventually`・`hashSumIterO_congr`・`hashSumIterO_eventually`

## 主張の変更

主要定理の主張は変えていない。途中の補題のうち、次の3つは文面が変わった。

- `binop_str`・`binop_str_any`: `[NoStrModArr op b]` を足した。右辺が配列の `%` を除く前提で、具体的な演算子か値からインスタンスで決まる
  （配列の `*` を除く `NoArrMul` と同じ形）。前は、この形の右辺も `evalBinOp`（対象外で止まる）と等しいという主張だった
- `blockSendO_sum_assoc`: 右辺の `hashIterO` が `hashSumIterO` になった（定義の展開）

## 意味論の範囲

- `interpByteO`・`byteJoinO`: バイナリの文字列を含む式展開のエンコーディング
- `byteKey?`・`keyForm`・`byteKeyObj`: ASCII でないバイナリの文字列の Hash のキー
- `symInspect?`・`hashKeyInspect`: Symbol の `inspect` と、Hash のキーの表示
- `sumLoop`・`sumIterO`・`hashSumIterO`: ブロックつきの `sum`
- `enumrCalcSizeE`: 組の数を返す Enumerator の `size`
- `strModArrO`: 配列を渡す `String#%`
- `enumMinmaxE`: ブロックつきの `minmax`

## 信頼する基盤

`harness/ast.rb`:

- 識別子の形でない Symbol のリテラルを読む（`symbol_name`）。正しい UTF-8 でない名前と、`%` で始まる2文字以上の名前（内部で使う）は断る
- クラスの定義の前に動くかもしれない所でクラスを使うファイルでは、定義の直前にクラスと同じ名前の定数への代入を足す（`late_consts_init`）
- `is_a?` と、`case/when`・`case/in` のクラスの読み方を1つの手続きにした（`is_a_of`）
