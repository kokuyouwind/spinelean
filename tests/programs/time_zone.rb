# input: {"zone": 0}
# input: {"zone": 32400}
# input: {"zone": -12600}
# input: {"zone": 19815}
# input: {"zone": -86340}
# 環境の時差を渡して動かす、ローカル時間の Time（docs/decisions/2026-12-25-time-zone-input.md）

def show
  puts yield.inspect
rescue ArgumentError => e
  puts "#{e.class}: #{e.message}"
end

show { Time.at(0) }
show { Time.new(2024, 2, 29) }
show { Time.new(2024, 2, 29, 12, 30, 15.5) }
show { Time.new(2024) }
show { Time.local(1969, 12, 31, 23, 59, 59) }
show { Time.mktime(2000, 1, 1) }
show { Time.local(2000, 13, 1) }
show { Time.new("2024-05-06 07:08:09") }
show { Time.new(2023, 2, 31) }
show { Time.new(2023, 2, 31, 24, 0, 0) }
show { Time.at(0).utc_offset }
show { Time.at(0).utc? }
show { Time.at(0).utc.getlocal }
show { Time.at(0).utc.localtime.hour }
show { Time.utc(2000, 1, 1).getlocal.utc_offset }
show { Time.new(2000, 1, 1, 0, 0, 0,"+09:00").getlocal }
show { Time.at(0) == Time.utc(1970, 1, 1) }
show { Time.new(1, 1, 1) }
show { Time.new(9999, 12, 31, 23, 59, 59) }
show { Time.new(100000, 1, 1) }
show { Time.at(-100_000_000_000) }
show { Time.at(0).ctime }
show { Time.at(0).isdst }
show { Time.at(0).round }
show { Time.at(0) + 1.5 }
