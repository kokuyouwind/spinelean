# 時計の値そのものは毎回違うので出さない（docs/decisions/2026-12-25-current-time-input.md）

def expired?(deadline) = !deadline.nil? && Time.now >= deadline

t = Time.now
p t.year > 2000, t.nsec.between?(0, 999_999_999), t.utc?, t.utc_offset
p Time.now >= t, Time.now - t < 60, (Time.now - t).class
p Time.now.utc.strftime("%Y-%m-%d").size, Time.now(in: "+09:00").utc_offset, Time.new.is_a?(Time)
p expired?(nil), expired?(Time.now + 60), expired?(Time.at(0))

start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
elapsed = Process.clock_gettime(Process::CLOCK_MONOTONIC) - start
p start.class, elapsed >= 0, elapsed < 60
p Process.clock_gettime(Process::CLOCK_REALTIME, :second) > 946_684_800
%i[millisecond microsecond nanosecond].each { |unit| p unit }
p Process.clock_gettime(Process::CLOCK_MONOTONIC, :millisecond).class
p Process.clock_gettime(Process::CLOCK_MONOTONIC, :nanosecond).class
p Process.clock_gettime(Process::CLOCK_MONOTONIC, :float_millisecond).class
