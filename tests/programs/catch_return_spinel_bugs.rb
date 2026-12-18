# return で抜けた catch（docs/decisions/2026-12-18-catch-throw-method.md）。CRuby は抜けた catch のタグを外すので、あとの
# throw :q は UncaughtThrowError（メッセージ "uncaught throw :q"）。Spinel はメッセージが空になる（タグが残っている）
# spinel-bug: reports/2026-12-18-catch-return-stale-tag.md
def h
  catch(:q) { return 9 }
  0
end
p h
begin
  throw :q, 1
rescue UncaughtThrowError => e
  p e.message
end
p :after
