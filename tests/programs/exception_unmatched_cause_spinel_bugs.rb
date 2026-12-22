# 例外のクラスに当たらない rescue の節を通り抜けた例外の cause（docs/decisions/2026-12-22-exception-cause.md）。Spinel は nil にする
# spinel-bug: reports/2026-12-22-unmatched-rescue-drops-cause.md
def load_config
  begin
    raise "no file"
  rescue
    raise ArgumentError, "bad config"
  end
rescue IOError
  p :io
end
begin
  load_config
rescue => e
  p e, e.cause
end
