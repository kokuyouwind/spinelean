# ものの同一性・`frozen?`・`encoding`・入れ子の `==`

docs/decisions/2026-12-27-object-identity.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`same_labels_call`** | `[a] == [b]` は、`a` と `b` が同じオブジェクトでも別のオブジェクトでも、番号が同じかを返す。前からあったオブジェクトは変わらない（Specs/SameLabels.lean、どちらのモードでも） |
| **`internO_ok`・`internO_again`** | 凍結した String の表が正しければ（`FstrOk`）、`"s".freeze` は中身 `s` の凍結した String を返し、もう一度呼ぶと同じものを返す。表は正しいまま（ObjectIdentityLemmas.lean） |
| `nestEqO_tame`・`nestFindO_tame`・`nestConvO_tame` | 入れ子の `==` と、`==` で探す手順は、fuel を増やすと同じ値に落ち着く（DenoteProof.lean） |
| `conv_fstr`・`conv_lit_cruby`・`conv_lit_spinel`・`conv_made`・`conv_nest_eq` | 読む側が作る `nil.%conv(…)` の値（ObjectIdentityLemmas.lean） |

## 主張の変更

主要定理の主張は変えていない。次の主張を、意味論と読み方が変わったのに合わせて直した。

- **`evalSend_exc_exception_msg`**（ExceptionLemmas.lean）
  - 前: `e.exception("m")` は `.exc c "m" r`
  - 後: `.exc c "m" (dropExcId r)`
  - 理由: `e.exception("m")` は別のオブジェクトなので、例外の番号 `r` を引き継いではいけない。番号のない `r` では `dropExcId r = r` で、前の主張と同じ
- **`Value.builtinSend`**（RubyMLemmas.lean。`dispatch_of_noObj` の前提が使う）
  - 前: Symbol では `<=>` のほかの名前で真
  - 後: `%fresh` でも偽
  - 理由: Symbol の `%fresh`（読む側だけが使う内部の名前）が String をヒープに作るようになった。Ruby のメソッドの名前では前と同じ
- **`guest_name_nil`**（Specs/DefaultName.lean）
  - 前: 状態は、凍結した `"guest"` を1つ足したもの
  - 後: 前提 `FstrOk st.heap` を足し、状態は `internO "guest" st` のもの（表になければ1つ足し、あれば足さない）
  - 理由: 凍結したリテラルは、2回目から同じオブジェクトになる。前の主張は、呼ぶたびに新しい String ができることを言っていて、CRuby とも Spinel とも違った
- **`tagged_nil`**（Specs/TaggedName.lean）
  - 前提 `FstrOk st.heap` を足した。結論は同じ。理由は上と同じ（Spinel ではリテラルも表のもの）

`FstrOk` は空のヒープで成り立ち（`FstrOk.nil`）、`internO` で保たれる。表の行を作るのは `internO` だけで、Ruby の定数の名前は `%` で始まらない。

## 意味論の範囲

- `equal?`・`frozen?`: 組み込みのメソッドが返す String（`strMade` の表）、凍結した String の表、番号のある例外、Proc・Method・Enumerator・Mutex・Queue・例外・MatchData
- 自作の `==`: 配列・Hash・Struct の中のオブジェクトにも呼ぶ。`include?`・`index`・`rindex`・`count`・`delete`・`assoc`・`rassoc`・`key`・`value?`・
  `any?(v)`・`all?(v)`・`none?(v)`・`one?(v)`・`grep(v)` も。比べる途中で中身が変わったら対象外
- `String#encoding`: Spinel モードの ASCII だけの String。`Method#==` の受け手の同一性
- 直した誤り: Enumerable を include したオブジェクトを Set の演算に渡すと、ArgumentError になっていた。Hash と Struct の引数も読む

テストは array_delete_order.rb・made_string_identity.rb・names_only_in_text.rb・nested_equality_raises.rb・nested_own_equality.rb・set_block_order.rb・set_enumerable_args.rb・set_enumerable_mutating.rb・symbol_text_copy.rb・method_receiver_identity.rb・same_labels.rb と `make object-identity-check`。

## 信頼する基盤

- `strMade`（Eval.lean）の表: 組み込みのメソッドが返す String が、新しいか、いつも同じか、凍結しているか。CRuby 4.0.4 と固定した Spinel の動きを写した
- `harness/exception_identity.rb`: `equal?` を書くプログラムの例外に番号をつける位置
- `harness/nested_eq.rb`: 自作の `==` を持つプログラムの `==` と、`==` で探すメソッドの読み方
- `harness/fresh_strings.rb`・`harness/string_flow.rb`: 同一性か凍結が見えうる位置の String だけを `%made`・`%fstr` に読む。見落とすと対象外で止まる
- `harness/ast.rb` の `binary_text?`: ASCII-8BIT の String を値で持ちうるプログラムかどうか。`compares_objects?`: オブジェクトを比べうるプログラムのクラスをヒープに置く
