# 計測値を小数点以下 15 桁に丸める（docs/decisions/2026-12-26-numeric-methods.md）
def trimmed(reading)
  reading.round(15)
end
p trimmed(0.1 + 0.2), trimmed(10.6), trimmed(-0.0), trimmed(1.0e20)
