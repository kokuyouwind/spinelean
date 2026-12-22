# 例外を別の例外に包んで投げ直し、cause で元のメッセージを読む（docs/decisions/2026-12-22-exception-cause.md）
def cause_message(m)
  begin
    begin
      raise ArgumentError, m
    rescue
      raise TypeError, "wrapped"
    end
  rescue => e
    e.cause.message
  end
end
puts cause_message("low")
