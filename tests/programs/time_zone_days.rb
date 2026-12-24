# input: {"zone": 0}
# input: {"zone": 32400}
# input: {"zone": -12600}
# 環境の時差がどれでも同じになる、ローカル時間の計算（docs/decisions/2026-12-25-time-zone-input.md）

def day_start(year, month, day) = Time.new(year, month, day).to_i

def day_length(year, month, day)
  day_start(year, month, day + 1) - day_start(year, month, day)
end

p day_length(2024, 2, 28)
p Time.at(0).utc_offset
