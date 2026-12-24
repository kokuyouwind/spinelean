# 値オブジェクトを Hash のキーにする

docs/decisions/2026-12-24-value-object-keys.md

## 補題と定理

- `lean/SpinelSem/OwnKeyLemmas.lean`: `hash`・`eql?` を定義したクラスのオブジェクトをキーにした表を、キーの表す値から値への対応として読む
  `OwnMemo`。`h[k]` は対応の値（`OwnMemo.get`）、`h.store(k, v)` は対応の更新 `memoSet`（`OwnMemo.store`）。表から探すとき、`eql?` は `hash` の形が
  同じキーにだけ呼ばれる（`ownKeyFind_table`）
- `lean/SpinelSem/Specs/PointMemo.lean`: 座標のオブジェクト `Point.new(x, y)` をキーにした覚え書き `remember` の仕様（`remember_call`）。
  入れた値が、別に作った `Point.new(x, y)` で引ける。`hash` と `eql?` の仕様は `point_hash`・`point_eql`、全体の出力は `program_output`
- `DenoteProof.lean`: 有限個の呼び出しで結果が決まる計算 `Tame` を足し、`eval` と `denote` の一致のうち、メソッドを呼び返す組み込みの場合を
  1つの形で示す（`binopD_cases` を置き換えた）

## 主張の変更

凍結した主張（`Correct.lean`）は変えていない。クラスが `==`・`eql?`・`hash` を定義できるようになったので、組み込みの比べ方だけで済むことを
前提に足した補題がある（弱める変更）。

| 補題 | 足した前提 |
|---|---|
| `dispatch_hash`（HashLemmas）・`denote_const_hash`（InputLemmas） | 最初の引数が、`hash`・`eql?` を定義したクラスのオブジェクトでない（型クラス `PlainKeyArg`。数・文字列・Array などは自動で見つかる） |
| `dispatch_array`（HeapLemmas。文面は同じで、型クラス `EnumBuiltin` の条件が増えた） | 名前が `include?`・`count`・`delete`・`rindex`・`assoc`・`rassoc` でない。これらには `dispatch_array_search`（比べるものにユーザーのクラスのオブジェクトがない）と `dispatch_array_count`（引数なし）を使う |
| `eqH_hash_plain`・`binopM_hash_eq`・`binop_hash_eq`（HashEqLemmas）、`hashSendO_merge`（HashMoreLemmas）、`same_map_call`（Specs/HashEq） | キーが `refKey` でない（Array・Hash・Set でない）を、`formKey` でない（それに加えて Struct・Data と、`hash`・`eql?` を定義したクラスのオブジェクトでもない）に強めた |
| `add_observer_ins` など17本（Specs/Observable） | Hash のキーにするオブジェクト（観測する側）のクラスが、`hash`・`eql?` を定義していない（`hashObjKeyOk` を `plainKeyOk` に替えた。PlainKeyLemmas） |
| `binopD_ref_ne`（RubyMLemmas） | 右辺を新しい定義に合わせた（同じオブジェクトどうしの `==` で、クラスが `==` を定義していれば、それを呼ぶ） |

前の主張のままでは成り立たない。たとえば `h[k]` は、`k` のクラスが `hash` を定義していれば、そのメソッドを呼ぶ。

## 意味論の範囲

新しく意味論の中に入ったもの:

- `==`・`eql?`・`hash` のクラスでの定義。`hash` の値は、数でなく、何から計算したかの形で持つ
- それらを定義したクラスのオブジェクトと、Struct・Data のオブジェクトを、Hash のキー・Set の要素・`uniq`・`tally`・`group_by` の値にすること
- 要素の `==` を呼ぶ配列の `include?`・`index`・`count`・`delete`・`rindex`・`assoc`・`rassoc`

ヒープの印に `HeapObj.defines`（クラスが `==`・`eql?`・`hash` を定義している）を足した。

対象外のまま: 決定の記録の「入れなかったもの」。

テストプログラムは tests/programs/value_object_keys.rb・struct_keys.rb・value_object_search.rb・point_memo.rb・own_eq_case.rb。ランダムな差分テストは
`harness/value_key_check.rb`（`make check` の `value-key-check`）。

## 信頼する基盤

- `hash` の形が違う Array・Struct・Data どうしは、`hash` の数も違うとみなす（ぶつからない）。Array・Hash のキーで前から置いていた仮定を、
  `hash` メソッドが `[@x, @y].hash` のように返す値にも使う。直に返した数や計算した数には使わない
- `harness/ast.rb` の読み替え: `x.hash` を `%hash`、`hash` メソッドの中の計算を `%hash_mix`、リテラルでないキーのある Hash リテラルを `%hash_lit` の
  内部の呼び出しに読む。`def ==` は、前からの書き換えで読めないときだけ、メソッドの定義として読む
