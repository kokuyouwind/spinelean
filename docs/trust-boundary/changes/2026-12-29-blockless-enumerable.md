# ブロックなしのメソッドが返す Enumerator

docs/decisions/2026-12-29-blockless-enumerable.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs/SealedSlots.program_output_cruby`・`program_output_spinel` | tests/programs/sealed_slots.rb の全体の出力（bin/spinelean が作る。2つのモードで違う） |
| `Specs/SealedSlots.place_low` | 任意の中身の凍結した配列への `slots[i] = name` は、`-(2^62) ≤ i < -長さ` なら、CRuby モードで IndexError になり、状態を変えない |
| `Specs/SealedSlots.place_in` | 同じ代入は、`-長さ ≤ i < 長さ` なら、両方のモードで FrozenError になり、状態を変えない |
| `Specs/RelayOrder.program_output` | tests/programs/relay_order.rb の全体の出力（bin/spinelean が作る） |
| `Specs/RelayOrder.running_order_joins` | 2つと1つの任意の文字列の配列を `chain` でつないで `to_a` すると、並べた順の新しい配列になり、もとの配列は変わらない |
| `arr_set_frozen_low`・`arr_set_frozen_in`（FrozenLemmas.lean） | 上の `place_low`・`place_in` のもとになる、組み込みの `[]=` の補題 |
| `enumrCallE_each`（EnumNextLemmas.lean） | 配列の `each` の Enumerator を回す式 |

`DenoteProof.lean` に、中身から作る `hash`（`hashFormPair_tame`）の補題を足し、Enumerator の表示（`showO_eventually`）の場合を足した。
`Tame.mapM` は、Value 以外のリストにも使えるように一般化した。

## 主張の変更

凍結した主張は変えていない。凍結していない補題を1つ変えた。

| 補題 | 変更 | 理由 |
| --- | --- | --- |
| `inspectTop_of_scalar`（PLemmas） | 前提 `∀ a, v ≠ .ref "Enumerator::Chain" a` と `∀ a, v ≠ .ref "Enumerator::Product" a` を足した（使っている証明はない） | 2つの `inspect` は、つないだものの配列をヒープから読むので、ヒープによらない `valInspect?` ではない |

`Specs/NumberLines` の2つの仕様の主張は、文面は同じ。対象の Ruby の読み方が変わったので、メソッド表 `methods` から代わりのクラスを除いた。

## 意味論の範囲

- Array・Hash・Range・Set・Struct・Enumerator と、Enumerable を include したクラスの、ブロックなしのメソッドが返す Enumerator
  （`select`・`sort_by`・`group_by`・`partition`・`each_entry`・`map!`・`delete_if` など）。`inspect`・`size`・`with_index`・`with_object`・
  `next`・`peek`・`rewind`・`+`・`dup`・`hash`・`==` が使える
- Enumerator が覚えたメソッドに返るブロックの値（`packRetIn?`）。途中で変わる組は対象外
- `Enumerator::Chain`・`Enumerator::Product`・`Enumerator::Yielder` の値。`chain`・`Enumerator::Product.new`・`Enumerator.product`
- `next` は、受け手から届くものの写しが前の `next` から変わらず、出力もないときだけ、回し直して求める。ほかは対象外
- `to_enum`・`enum_for`（組み込みの値と Struct。`size` の3つの場合を分ける）
- ArithmeticSequence を添字にした `Array#[]`・`slice`
- Hash・Set・Struct・Data の `hash` を中身から作る
- 受け手や引数にユーザーのオブジェクトを持つ Enumerator の表示
- 誤りの修正: 凍結した配列への `a[i] = v` の、負の範囲外の添字（`frozenStoreName`）
- テストプログラム: `relay_order.rb`・`enum_chain_product.rb`・`sealed_slots.rb`

## 信頼する基盤

- 減らしたもの: 代わりのクラス `Stored__sr` を作る `harness/source_rewrite_stored_enums.rb` と `harness/source_rewrite_enum_blockless.rb`、
  `harness/library_sources/small_calls.rb` の `__sr_chain`、`source_rewrite_generators.rb`・`source_rewrite_cursors.rb` の代わりの Yielder のクラス
- 足したもの: `harness/source_rewrite_enum_classes.rb`（`Enumerator::Chain.new` など、Enumerator のクラスを直接使う書き方）
- `harness/ast.rb`: ブロックなしの `rindex` は受け手が Array のとき、`transform_keys` は Hash のとき、`e + x` は e が Enumerator のとき、意味論の
  Enumerator を作る式に読む。添字が列になりうる `xs[e]` は `%aref_seq` に読む
- `harness/ast_block_twin.rb`: 受け手が Enumerator かもしれない `inspect` は、配列に入れた表示から作る
- `harness/source_rewrite.rb` の `sent_index`: `send`・`a.[]=(*[i, v])`・Method の値と、Array を継承したクラスのあるファイルの `a[i] = v` は、
  `freeze` のあるファイルでは、添字が負なら対象外で止める
- `harness/source_rewrite_value_ops.rb`: String の `sum` に `to_int` を持つ値を渡したら、対象外で止める
- 検査: `enum-maker-check`（`harness/enum_maker_check.rb`）
