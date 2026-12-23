# 標準入力から、# で始まる行を除いて出す。任意の標準入力について出力を証明する（docs/decisions/2026-12-23-stdin-env.md）
# input: {}
# input: {"stdin": "a\n# b\n\n  # c\n#\nあ\n"}
# input: {"stdin": "#!/bin/sh\necho 1 # one"}
# input: {"stdin": "#"}
while (line = gets)
  puts line unless line.start_with?("#")
end
