# loop の中の ensure の節で `raise ..., cause: nil` をした例外の cause（docs/decisions/2026-12-22-exception-cause.md）。
# Spinel は、ensure の節に入ったときの例外を cause に入れることがある
# spinel-bug: reports/2026-12-22-loop-raise-cause-nil.md
def f
  loop do
    begin
      raise "a"
    ensure
      raise IOError, "b", cause: nil
    end
    begin; raise "d"; rescue => s; end; raise s
  end
end
begin
  f
rescue => e
  p e, e.cause
end
