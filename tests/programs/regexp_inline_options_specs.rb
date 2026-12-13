# 中に書くオプションで書いたメソッドと、その仕様（docs/decisions/2026-12-14-regexp-inline-options.md）

# 「note:」を大文字・小文字を問わずに見つけ、後ろを返す
def note_body(line)
  line[/(?i:note):\s*(.*)/, 1]
end

# 拡張子を大文字・小文字を問わずに確かめる（`(?i)` から後ろだけ）
def image?(name)
  name.match?(/\.(?i)(?:png|jpe?g)\z/)
end

p note_body("NOTE: buy milk")
p note_body("Note:x")
p note_body("nothing")
p image?("cat.PNG")
p image?("dog.JPeg")
p image?("doc.txt")
