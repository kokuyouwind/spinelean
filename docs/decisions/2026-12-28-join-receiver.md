# 2026-12-28 配列でない値の join と自作の to_s

main の全体チェックで、種を変えた `core-class-check`（種 122804）が見つけた誤りの直し。前からあったもので、意味論（Eval.lean）は変えない。

`class Range; def to_s …; end` のように `to_s` を定義し直したファイルでは、`x.join` を、中身の `to_s` を呼んで文字列にしてから
つなぐ文面に書き換える。`x` が配列でないときも先に `to_s` を呼んでいたので、`(1..3).join` で CRuby では動かない本体が動いた。
CRuby の `join` は Array だけが持つ。配列でなければ文字列にせず、そのまま `join` を呼ぶ。

見つけた形を `core-class-check` の決まったプログラムに足し、`source_rewrite_implicit.rb` を変えた PR で `core-class-check` も流す。
