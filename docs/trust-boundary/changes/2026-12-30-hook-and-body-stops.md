# フックとクラスの本体で止まるテストを減らす（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-hook-and-body-stops.md](../../decisions/2026-12-30-hook-and-body-stops.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換えと読み方（`harness/`）。前後が CRuby で同じに動くことを信頼する。

- `ast.rb` の読み方 `hooks` と `source_rewrite_hook_bodies.rb` の `HookWritePass`: フックの本体を、フックが動くところの文に書き下しても同じこと
- `source_rewrite_namespaces.rb`: 引数がふつうの値の `%` と `+`・`to_sym` に、クラスの仮の名前が出ないこと。本体にある定数を、祖先の同じ名前より先に選ぶこと
- `source_rewrite_modules.rb`: include も extend も prepend もないクラスは、何度開いてもモジュールの写しの呼び先が変わらないこと
- `source_rewrite_dynamic_defs.rb`: 組み込みのクラスの中の条件つきの def が動いたかどうかを、変数で決めること。条件の中のクラスを継承する文の前で、NameError を起こすこと
- `source_rewrite_module_values.rb`: クラスかモジュールの値を、答えが値の種類だけで決まる呼び出しに渡すこと
- `source_rewrite_visibility.rb`: `public_send` に広げて渡す配列を、受け手の後に1度だけ評価すること
- `source_rewrite_top_names.rb`: 最後の def までに def しかないファイルでは、後に書いた def を先に呼ばないこと

確かめているのは `harness/hook_body_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
