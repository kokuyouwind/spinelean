# 16 進の表示。数でない値の to_s に基数を渡すと ArgumentError になる（docs/decisions/2026-12-25-keyword-calls.md）
def radix_label(x)
  x.to_s(16)
rescue ArgumentError
  "?"
end

p radix_label(255), radix_label(nil), radix_label(:up)
