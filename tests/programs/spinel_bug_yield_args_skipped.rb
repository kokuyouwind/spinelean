# spinel-bug: reports/2026-12-01-blockless-yield-skips-args.md
# ブロックなしで呼ばれたメソッドの yield(e) は、Ruby では e を評価してから LocalJumpError になる。
# Spinel は e を評価しない（出力も例外も起きない）。CRuby と Lean の両モードは "arg" を出力して LocalJumpError。
def arg
  puts "arg"
  1
end

def f
  yield(arg)
end

f
