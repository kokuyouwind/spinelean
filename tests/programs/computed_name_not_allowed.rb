# 計算した名前が、インスタンス変数の名前でない形
# spinel-bug: reports/2026-12-29-ivar-get-computed-bad-name.md
def read(o, k) = o.instance_variable_get("@#{k}")

class Holder
  def initialize = @a = 1
end

o = Holder.new
p read(o, "a"), read(o, "b")
begin
  p read(o, "not a name")
rescue NameError => e
  puts e.message
end
begin
  o.instance_variable_get(3)
rescue TypeError => e
  puts e.message
end
