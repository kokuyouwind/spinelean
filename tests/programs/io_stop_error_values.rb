# 値として渡すシステムコールの例外クラス
def make(k, *a) = k.new(*a)
[Errno::ENOENT, Errno::EPIPE, ArgumentError].each do |k|
  raise make(k, "m")
rescue => e
  p e.class, e.message
end
begin
  raise Errno::ENOENT, true
rescue => e
  p e.message
end
p Errno::ENOENT.name
