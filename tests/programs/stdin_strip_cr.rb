# 標準入力を1文字ずつ読み、"\r" を除いて出す（`tr -d '\r'`）。任意の標準入力について出力を証明する（docs/decisions/2026-12-24-stdin-pieces.md）
# input: {}
# input: {"stdin": "a\r\nb\r\n\r\n"}
# input: {"stdin": "あ\r\n\rb"}
# input: {"stdin": "no newline"}
while (c = $stdin.getc)
  print c unless c == "\r"
end
