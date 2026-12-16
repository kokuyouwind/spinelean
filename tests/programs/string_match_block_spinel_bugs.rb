# ブロックつきの String#match に String のパターンや位置を渡す（docs/decisions/2026-12-16-struct-string-more.md）
# spinel-bug: reports/2026-12-16-string-match-block-string.md
p("hello".match("l") { |m| m[0] + "!" })
p("hello".match("l", 3) { |m| m.begin(0) })
p("hello".match(/l/, 3) { |m| m.begin(0) })
