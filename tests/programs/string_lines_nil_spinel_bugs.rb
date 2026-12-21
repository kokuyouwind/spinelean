# 空の String の each_line(nil)（意味論は CRuby に合わせる）
# CRuby は空の String でも全体を1行として渡す（"".lines(nil) は [""]）。Spinel は何も渡さない
# （docs/decisions/2026-12-12-string-blocks.md）
"".each_line(nil) { |l| p l }
p "".lines(nil)
