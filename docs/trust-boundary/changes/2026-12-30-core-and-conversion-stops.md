# 組み込みクラスの開き直し・継承と、変換・演算子の書き換えをやめる条件を狭める（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-core-and-conversion-stops.md](../../decisions/2026-12-30-core-and-conversion-stops.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換えと AST の読み方（`harness/`）。前後が CRuby で同じに動くことを信頼する。足した段はない。
`source_rewrite_list_changes.rb` は ListPass の続きで、写しで追えない定義がどのクラスのメソッドを変えうるかを求める。
判定のうち、次が増えた。

- `source_rewrite_core.rb`: Integer・String に足した `==` の `super` は Comparable の `==` で、`<=>` が 0 を返すかだけを見ること。計算した名前が、足したメソッドと別に扱う名前のどれでもなければ、`send` は組み込みのメソッドを呼ぶこと
- `source_rewrite_core_singleton.rb`: Symbol と文字列のリテラルがメソッドの名前になるのは、名前を渡して呼ぶところと、名前がわからない呼び出しだけであること
- `source_rewrite_core_facts.rb`・`source_rewrite_core_ivars.rb`・`source_rewrite_core_bases.rb`・`source_rewrite_core_init.rb`: 前の段が足したクラスのメソッドは、値を作る前には呼ばれないこと。クラスの名前の表示は、継承の書き換えで変わらないこと
- `source_rewrite_list_changes.rb`: 条件つきの def・メソッドの中の `define_method`・`class_eval` のブロックが変えるのは、書いてある場所の self から求めたクラスだけであること
- `source_rewrite_plain_forms.rb`: 値だけの ensure は何もしないこと。`x op= v` は `x = x op (v)` と同じこと
- `source_rewrite_implicit.rb`: 整数どうしの `%`、添字1つの `[]`、自作のクラスの `new` は、定義し直した数の演算子を呼ばないこと
- `source_rewrite_convert.rb`・`source_rewrite_operators.rb`: 文字列の `==` は、右辺が to_str を持つときだけ右辺の `==` に聞き、`===` には聞かないこと
- `source_rewrite_to_proc.rb`: 書き出し・Proc を作ること・文字列の例外のほかに何もしない to_proc は、いつ呼んでも引数の配列を変えないこと
- `source_rewrite_uncalled.rb`: 値を捨てる `K.new` にしか名前が出てこないクラスの def は、だれも呼べないこと
- `source_rewrite_error_makers.rb`: 後で書く例外クラスは、名前を変えていなければ `to_s` で見分けられること
- `ast_implicit.rb`: Comparable の `==` は、`<=>` の前に同じものかを見ること

main に前からあった違う値を5つ直した（to_str と自作の `==` を持つ値と文字列の比較、to_str を持つ Comparable の値どうしの `==`、`f(*a, &x)` の to_proc が `a` を書き換える形、値で raise する例外と後で書く例外クラス、Symbol から作った Proc に渡すキーワード）。

確かめているのは `harness/core_stop_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`・`harness/rewrite_mix_check.rb`。
