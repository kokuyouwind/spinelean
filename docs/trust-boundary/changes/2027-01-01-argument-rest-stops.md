# 引数の残りの形と freeze で止まる条件をさらに狭める（2027-01-01）

決定の記録は [docs/decisions/2027-01-01-argument-rest-stops.md](../../decisions/2027-01-01-argument-rest-stops.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換えと読み方（`harness/`）。前後が CRuby で同じに動くことを信頼する。足した段は `OwnFreezePass`
（`source_rewrite_own_freeze.rb`）だけ。判定と書き換えのうち、次が増えた。

- `ast.rb`: その場で作った String の上の StringIO だけで、その String を取り出さないファイルでは、StringIO の中身は凍結しないこと
- `source_rewrite_files.rb`・`library_sources/files.rb`: `x.freeze` は、IO と Dir のほかでは組み込みの freeze であること。`File.open` は名前の String を写すこと
- `source_rewrite_own_freeze.rb`: 自分で定義した `freeze`・`frozen?` は、別の名前にしても、そのメソッドを持つ値への呼び出しだけが使うこと。上のクラスに定義のない `super` は
  組み込みの freeze であること
- `source_rewrite_error_fields.rb`: 例外の `name`・`args`・`receiver`・`key`・`private_call?` は、`new` に渡した値だけで決まること
- `source_rewrite_data_splat.rb`・`source_rewrite_struct_keywords.rb`: 空の `**h` は何も渡さないこと。Data と Struct の `new` の引数の数の例外の文
- `source_rewrite.rb`: `**h` のある呼び出しの同じキーは、左から順に Hash へ入れた結果と同じであること
- `source_rewrite_block_calls.rb`・`library_sources/block_calls.rb`: `Array.new` の引数の数ごとの動き
- `source_rewrite_to_ary.rb`: ブロックが受け取る値を分ける決まり（必須の引数か、2つ以上の引数があるときだけ分け、必須の引数を先に、既定値を左から入れる）
- `source_rewrite_plain_forms.rb`: どこにも渡さない `...` は `*, **` と同じであること

- `source_rewrite_missing.rb`: 開き直した組み込みのクラスとモジュールには、書いた def のほかに元のメソッドもあること
- `exception_names.rb`・`exception_identity.rb`: `name` の印のある例外には、番号をつけないこと

main に前からあった違う値を3種類直した（決定の記録の「決めたこと」の後）。

確かめているのは `harness/argument_rest_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
