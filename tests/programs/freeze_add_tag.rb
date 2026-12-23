# 凍結した配列を渡すと、メソッドの中の << が FrozenError になり、配列は変わらない（docs/decisions/2026-12-22-freeze.md）
def add_tag(tags, t)
  tags << t
end
tags = [1, 2]
add_tag(tags, 3)
tags.freeze
begin
  add_tag(tags, 4)
rescue FrozenError => e
  puts e.message
end
p tags
