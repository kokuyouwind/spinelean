# input: {"clock": [5000000000, 5250000000, 9000000000]}
# 時計の番号と単位を変数で渡す。Signal の名前と番号は Linux のもの（docs/decisions/2026-12-29-file-streams.md）
CLOCK = Process::CLOCK_MONOTONIC

def reading(unit) = Process.clock_gettime(CLOCK, unit)

units = %i[millisecond float_second second]
kinds = units.map { |u| reading(u).class }
p kinds
begin
  reading(:minute)
rescue ArgumentError => e
  puts e.message
end
p Signal.signame(15), Signal.signame(2.9), Signal.signame(100)
p Signal.list["KILL"], Process::WNOHANG
begin
  Signal.signame("INT")
rescue TypeError => e
  puts e.message
end
