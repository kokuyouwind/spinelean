# 書き換えの印で止まる形を減らす（2026-12-29）

決定の記録は [docs/decisions/2026-12-29-mark-stops.md](../../decisions/2026-12-29-mark-stops.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換えと読み方（`harness/`）。前後が CRuby で同じに動くことを信頼する。

- `source_rewrite_value_ivars.rb`（`ValueIvarPass`）: String・Array・Hash・Struct のインスタンス変数を、同一性で引く表 `$__sr_slots` に持つこと。
  表に写すのは `dup`・`clone`・`Hash#merge`・`Hash#compact` だけで、ほかの複製のしかたのあるファイルは書き換えない
- `source_rewrite_reflection.rb`・`source_rewrite_ivar_lists.rb`: 計算した名前（`"@#{k}"`）になりうるのは、ファイルに書いた名前と数字だけと見て、
  ほかの名前が来たら対象外で止めること
- `source_rewrite_record_keywords.rb`（`RecordKeywords`）: クラスを値にした `new` のキーワードを、Struct と Data が断る順（足りない名前、知らない名前）
- `source_rewrite_convert.rb`・`source_rewrite_pack.rb`: `String.new(s, encoding: e, capacity: c)` は s、e、c の順に変換し、e はその場で名前を
  確かめること。`pack` は形の文字の順に、要素を1つずつ変換すること
- `source_rewrite_core.rb` の例外の文面: 継承したクラスの値を1つも作っていなければ、文面に出る組み込みのクラスの名前はそのクラス自身の名前
- `source_rewrite_builtin_keywords.rb`・`source_rewrite_class_blocks.rb`・`source_rewrite_constant_lookups.rb`・`source_rewrite_keyword_box.rb`・
  `source_rewrite_keyword_calls.rb`・`source_rewrite_lacks.rb`・`source_rewrite_modules.rb`・`source_rewrite_send.rb`・`ast.rb` の `read_each_way`:
  形を増やしたか、止める条件を狭めた
- `ast_implicit.rb`: 外へ飛ぶ `return`・`break` を持つ Proc のあるファイルの `Integer(x)` を止める（前からの違う値の直し）

確かめているのは `harness/mark_stop_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
