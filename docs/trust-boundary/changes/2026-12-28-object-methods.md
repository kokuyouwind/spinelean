# オブジェクトが Object・Struct・Enumerable から継ぐメソッド

docs/decisions/2026-12-28-object-methods.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `inspectOutO_tame`・`toSConvO_tame` | 表示の文字列を作る変換は、評価器の結果と翻訳の結果で同じになる（DenoteProof.lean。`denote_correct` の証明の中で使う） |
| `Specs.SeatRecords.program_output` | tests/programs/seat_records.rb の全体の出力。`Data` の `eql?`、Struct の `values_at`・`===`・`<=>`、自作の Enumerable の `grep`・`grep_v` を使う |

## 主張の変更

主要定理の主張は変えていない。次の補題に前提を足した。

- **`table_inspect_obj_default`**（クラスに `inspect` がなければ、`%inspect` は既定の表示の印を返す。InspectLemmas.lean）
  - 足した前提: `(shownName? c).isSome = true`、`ms.find? (methodKey c "instance_variables_to_inspect") = none`、`ms.any isLibraryMark = false`
  - 理由: 元の名前に戻せないクラス、出す変数を自分で決めるクラス、書き換えが入れた標準ライブラリのクラスは、既定の表示ではなくなった。
    3つともメソッド表の計算で決まるので、使う側では `by decide +kernel` で済む

## 意味論の範囲

- 自作のクラス・Struct・Data のオブジェクトの `to_s`・`inspect` を値として使える（番地は入力 `$%address`）
- `eql?`・`===`・`<=>`・`is_a?`・`values_at` など Object・Struct・Data が持つメソッドと、Enumerable の `cycle`・`grep`・`grep_v`・`to_set`
- 名前だけの呼び出しは、メソッドがないと NameError になる
- 組み込みの値に、ないメソッドを呼んだときの例外の文は、その名前がトップレベルの def なら `private method …` になる

- 同じオブジェクトどうしの Data の `eql?` は、中身の `eql?` を呼ばずに true（CRuby と同じ）。同じかわからず、自作の `eql?` があれば対象外
- `Set.new(e)` が `e.each` に渡すブロックは、CRuby と同じく nil を返す（ブロックの値を見る `each` で、集める数が変わっていた）

## 信頼する基盤

- `harness/ast_address.rb`: 番地を値として使うプログラムかを文面から決め、`$%address` を足す。差分テストは 2 組の値で動かして比べる
- `harness/ast_private.rb`: rescue の節のはじめで、例外の文を直す文を足す。同じ形の文を自分で書いた例外があれば読まない。rescue のあるメソッドが先に動きうる、後で定義する名前の例外を捕まえたら、対象外で止める
- `harness/ast.rb` の `late_vcall?`: 名前だけの呼び出しを分けて読む所を決める
- 書き換え（copies・namespaces・implicit・core・block_arguments・literal_forms）の直し
- `harness/ast.rb`: `self.puts(x)` のように、受け手を `self` と書いた Object の private のメソッドの呼び出しは、対象外で止める
- `harness/rewrite_output.rb`・`harness/source_rewrite_input_prelude.rb`: 書き換えた後の文面を CRuby で動かすとき、変数の順の控えを表示に出さない（意味論と同じ）
- 番地が違うと結果も違うプログラムは、`changed-programs` でも 2 組の番地で動かして見分ける。片方だけ対象外になったら、対象外で止まったほうの出力を使う
- 検査: `object-method-check`（`harness/object_method_check.rb`）、`missing-method-check`
- `harness/source_rewrite_block_delivery.rb`: 受け手が文面からわからない `map`・`each` に `{ |x = 0| … }` を渡し、ファイルにブロックなしの `each_slice`・`each_cons` があれば、受け手が Enumerator のとき対象外で止める（配列を使い回す CRuby と違う値になっていた）
- `harness/ast.rb` の `late_member?`: モジュールの中の名前だけの呼び出しも、クラスを開き直して後から定義する名前なら `%vcall` に読む（NameError になる）
- `harness/random_compare.rb`・`harness/changed_programs.rb`: 2 組の番地の片方が対象外や時間切れで止まっても、最後まで動いたほうの結果を CRuby と比べる
