# spinel-bug: reports/2026-12-22-gsub-block-break.md
# gsub・gsub!・sub! のブロックの値つきの break（docs/decisions/2026-12-22-string-block-more.md）。抜けた値を返し、受け手は書き換えない
v = +"hello"
p v.gsub("l") { |m| break m * 3 }
p v.gsub!("l") { |m| break m * 3 }
p v.sub!("l") { |m| break m * 3 }
p v
v << "!"
p v
