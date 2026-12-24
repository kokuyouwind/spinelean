# spinel-bug: reports/2026-12-24-uncaught-throw-inspect.md
# 識別子の形でない Symbol を throw したときの例外の文（docs/decisions/2026-12-24-binary-keys-symbols.md）
begin
  throw :"no no"
rescue UncaughtThrowError => e
  p e.message
end
