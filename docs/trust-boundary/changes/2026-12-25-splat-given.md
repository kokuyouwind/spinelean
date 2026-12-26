# 空の `*xs` を渡したときの、引数の数の例外の文（2026-12-25）

docs/decisions/2026-12-25-splat-given.md

## 主張の変更

変えていない。

## 意味論の範囲

`lean/` は変えていない。`*xs` の前だけで受け取れる数より2つ以上多い呼び出しは、意味論の対象外にした。テストプログラムは `splat_wrong_count.rb`。

## 信頼する基盤

`PlainFormPass`・`SplatPass` と `harness/ast.rb` の `splat_call` が、`SourceRewrite.overfull?` で上の呼び出しを見分けて止める。

上限は、同じ名前の def のうちいちばん小さいもの。受け手のクラスは見分けないので、合っている呼び出しを止めることはあるが、違う値は出さない。
