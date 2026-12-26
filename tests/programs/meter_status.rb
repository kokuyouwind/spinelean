# 上限が決まっていないメーターも扱う（docs/decisions/2026-12-25-numeric-edges.md）
def status(reading, limit)
  order = reading <=> limit
  if order.nil?
    :unknown
  elsif order > 0
    :over
  else
    :ok
  end
end
p status(3.5, 3.0), status(2.5, 3.0), status(2.5, nil), status(2.5, "none")
