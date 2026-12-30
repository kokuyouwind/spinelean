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
| `EnumrCallLemmas.lean` の `enumrCallE_*`・`denote_enumrCallE_*` | 覚えたメソッドを回す式を、名前ごとに1度だけ計算したもの。受け手が組み込みの値なら、`each_with_index` などは前と同じ式になる |
| `PlainRoot`・`PlainRoot.base`・`PlainRoot.step`（EnumPeekLemmas.lean） | 受け手をたどった元の値が、オブジェクトでも Set・Hash などでもないこと。`next` を前と同じ回し方で扱ってよい条件 |
| `*_enumr_sized`（8個） | Enumerator を作る補題の結論に「`to_enum` の大きさの印がない」を足した形。前の補題はその系として残した |

`DenoteProof.lean` に、中身から作る `hash`（`hashFormPair_tame`）の補題を足し、Enumerator の表示（`showO_eventually`）の場合を足した。
`Tame.mapM` は、Value 以外のリストにも使えるように一般化した。

## 主張の変更

凍結した主張は変えていない。凍結していない補題 12 個に前提を足した（弱める変更。2026-12-30 にユーザーが承認）。`scripts/StatementDump.lean` で main と全定数を照合した一覧。
どれも、新しく読めるようになった値では、元の主張が正しくなくなるため。

| 補題 | 足した前提 | 理由 |
| --- | --- | --- |
| `inspectTop_of_scalar`（PLemmas） | `v` が `Enumerator::Chain`・`Enumerator::Product` の番地でない（使っている証明はない） | 2つの `inspect` は、つないだものの配列をヒープから読むので、ヒープによらない `valInspect?` ではない |
| `plain_nextOkNil`（EnumPrimLemmas） | 受け手 `v` が、番地の値でもオブジェクトでもない（使う側では自動で埋まる） | 受け手が Set や利用者のオブジェクトなら、`next` は初めから回し直して調べる |
| `enumr_size_plain`・`enumr_size_arr`・`enumr_slice_size_arr`・`enumr_cons_size_arr`・`enumr_times_size`・`enumr_nil_size`（EnumrSizeLemmas）、`enumr_size_range`・`enumr_slice_size_range`（RangeSizeLemmas）、`enumr_slice_size_enumr`・`enumr_cons_size_enumr`（EnumrChainLemmas） | Enumerator に `to_enum` の大きさの印がない（`Env.lookup fs enumrUnsized = .nil`） | `[1, 2].to_enum(:each).size` は nil で、受け手の数ではない |

これらを使う仕様（`Specs/EnumeratorSizeSpec`・`EnumeratorChainSpec`・`IntRangeSizeSpec`）の主張は変わっていない。

補題の中で使う述語 `NextOkNil`・`NextOkNilD` は、`PlainRoot` を足して強めた。`enumrValsKinds`（特別に扱う名前の一覧）には、値の渡し方を分けるように
なった名前を足した。ほかに主張が変わったのは、定義の新しい形をそのまま書いた補題（`builtinEnumTarget_*`・`caseSelect_enumrVals_*`）、結論を強めた
`arr_size_arg_enumr`・`enumr_size_arg_enumr`、一般化した `Tame.mapM` だけ。

`Specs/NumberLines` の2つの仕様の主張は、文面は同じ。対象の Ruby の読み方が変わったので、メソッド表 `methods` から代わりのクラスを除いた。

## 意味論の範囲

- Array・Hash・Range・Set・Struct・Enumerator と、Enumerable を include したクラスの、ブロックなしのメソッドが返す Enumerator
  （`select`・`sort_by`・`group_by`・`partition`・`each_entry`・`map!`・`delete_if` など）。`inspect`・`size`・`with_index`・`with_object`・
  `next`・`peek`・`rewind`・`+`・`dup`・`hash`・`==` が使える
- Enumerator が覚えたメソッドに返るブロックの値（`packRetIn?`）。途中で変わる組は対象外
- `Enumerator::Chain`・`Enumerator::Product`・`Enumerator::Yielder` の値。`chain`・`Enumerator::Product.new`・`Enumerator.product`
- `next` は、受け手から届くものと前に渡したものの写しが前の `next` から変わらず、出力もないときだけ、回し直して求める。渡した後の `ensure` に効果があるもの
  （`runAfter`）、`each` が渡した値を後で変えるか別の値の中で渡すもの（`runStray`）と、ほかは対象外
- `to_enum`・`enum_for`（組み込みの値と Struct。`size` の3つの場合を分ける）
- ArithmeticSequence を添字にした `Array#[]`・`slice`
- Hash・Set・Struct・Data の `hash` を中身から作る
- 受け手や引数にユーザーのオブジェクトを持つ Enumerator の表示
- 誤りの修正: 凍結した配列への `a[i] = v` の、負の範囲外の添字（`frozenStoreName`）
- 誤りの修正: `split` に渡した、文面が空白1つで `x` の印のある正規表現（`reSplitProgOf?`）。補題の前提は増えていない
- 誤りの修正: `size` が個数を決めないクラスの、大きい `each_slice`・`each_cons`（`enumBufE`）
- テストプログラム: `relay_order.rb`・`enum_chain_product.rb`・`sealed_slots.rb`・`split_space_regexp.rb`・`to_enum_each_line.rb`・`next_beside_ensure.rb`・`each_slice_nil_size.rb`・
  `next_beside_kept_value.rb`・`struct_size_member_enum.rb`

## 信頼する基盤

- 減らしたもの: 代わりのクラス `Stored__sr` を作る `harness/source_rewrite_stored_enums.rb` と `harness/source_rewrite_enum_blockless.rb`、
  `harness/library_sources/small_calls.rb` の `__sr_chain`、`source_rewrite_generators.rb`・`source_rewrite_cursors.rb` の代わりの Yielder のクラス
- 足したもの: `harness/source_rewrite_enum_classes.rb`（`Enumerator::Chain.new` など、Enumerator のクラスを直接使う書き方）
- `harness/ast.rb`: ブロックなしの `rindex` は受け手が Array のとき、`transform_keys` は Hash のとき、`e + x` は e が Enumerator のとき、意味論の
  Enumerator を作る式に読む。添字が列になりうる `xs[e]` は `%aref_seq` に読む
- `harness/ast_block_twin.rb`: 受け手が Enumerator かもしれない `inspect` は、配列に入れた表示から作る
- `harness/source_rewrite.rb` の `sent_index`: `send`・`a.[]=(*[i, v])`・Method の値と、Array を継承したクラスのあるファイルの `a[i] = v` は、
  `freeze` のあるファイルでは、添字が負なら対象外で止める
- `harness/source_rewrite_value_ivars.rb`: 組み込みの値の `@x` の表を読む `__sr_slot` を `__sr_value_slot` に変え、Struct の書き換えの名前と分けた
- `harness/source_rewrite_value_ops.rb`: String の `sum` に `to_int` を持つ値を渡したら、対象外で止める
- `harness/library_sources/range_values.rb`: 終わりのない文字列の範囲は、次の文字列を、ブロックを呼ぶ前に作る
- `harness/library_sources/core_struct.rb`: `select`・`filter` を足し、`each` などの Enumerator にメンバーの数を渡す
- `harness/source_rewrite_cursors.rb`: `each_slice` の塊は、渡したら新しい配列にする。もとが `Enumerator.new` の `reverse_each` は `next` を読まない
- 検査の土台 `harness/enum_makers_prelude.rb`: 書き換えが置く `__sr_yielder` などの CRuby での定義（信頼する基盤ではない）
- 検査: `enum-maker-check`（`harness/enum_maker_check.rb`）。半分は、`next` の途中で値や受け手を変える形
- `harness/rewrite_mix_check.rb`: 組み込みのクラスを開き直したために CRuby の `require` が壊れて LoadError になる組み合わせは、比べない
