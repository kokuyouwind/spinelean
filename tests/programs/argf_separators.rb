# ARGF.gets と ARGF.readlines に区切りを渡す（docs/decisions/2026-12-24-stdin-pieces.md）
# input: {}
# input: {"stdin": "a,b\nc,d\n\n\ne\nf,\nあい,う"}
p ARGF.gets(","), ARGF.gets(","), ARGF.gets("")
p ARGF.gets(2), ARGF.gets(1)
p ARGF.readlines(",", chomp: true)
p ARGF.gets(nil), ARGF.readlines("")
