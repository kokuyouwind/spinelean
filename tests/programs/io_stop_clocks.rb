# 時計の番号にメソッドを呼ぶ
p Process::CLOCK_MONOTONIC.class
begin
  raise Errno::EACCES, "f"
rescue Errno::EACCES => e
  p e.message
end
p defined?(Process::CLOCK_MONOTONIC), Errno::EPIPE.to_s
