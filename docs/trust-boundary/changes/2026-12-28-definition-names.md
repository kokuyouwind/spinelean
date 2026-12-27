# メソッドの定義のしかたをさらに読む（2026-12-28）

決定の記録は [docs/decisions/2026-12-28-definition-names.md](../../decisions/2026-12-28-definition-names.md)。

## 補題と定理

足していない。定理の対象の Ruby ファイルの生成物は `FromRuby/SpanRecord.lean` だけが変わった（ブロックのない `to_h` だけを使うファイルで、`to_h` の定義からブロックの枝を省くため）。その仕様 `Specs/SpanRecord.lean` の主張と証明はそのまま通る。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読む側だけで、`initialize` を書いた Data、alias で付けた演算子、`alias new`、トップレベルの `public`、条件の中の `initialize` などを読む。

## 信頼する基盤

段 `DataBasePass`（`harness/source_rewrite_data_bases.rb`）と、その上のクラスの定義 `harness/library_sources/core_data.rb` を足した。信頼する判定のうち、次が増えた。

- Data のクラスをふつうのクラスに直しても、見える違い（`ancestors`・`frozen?`・`clone` など）を尋ねる文がファイルにないこと
- `Data.define` の `new` の順番の引数を、呼ぶところでキーワードに直してよいこと（受け手のクラスが文面から決まるときだけ）
- `o.send(m, …)` の m が組み込みのメソッドの名前のとき、中で演算子を呼ぶものの一覧（`OperatorPass::INSIDE`）
- `allocate` に続く `send(:initialize, …)` が、組み込みの `new` と同じに動くこと（間に文のないとき）
- トップレベルの `def f` を Object の公開のメソッドとして定義し直してよいこと

確かめているのは `harness/struct_base_check.rb`・`harness/definition_check.rb`・`harness/changed_programs.rb`。
