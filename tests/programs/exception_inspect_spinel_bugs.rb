# 改行を含むメッセージの Exception#inspect（意味論は CRuby に合わせる。docs/decisions/2026-12-13-exception-methods.md）
p RuntimeError.new("a\nb")
p RuntimeError.new("a\nb").inspect
