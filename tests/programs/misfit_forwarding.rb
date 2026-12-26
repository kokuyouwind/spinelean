# `...` で受け取るメソッドは、`*xs` で渡す引数がいくつでも受け取る
class Status
  def report(code, track = 0) = puts("#{code},#{track}")
  def kw(code, track = 0, sector: 1) = puts("#{code},#{track},#{sector}")
end

class Drive
  def initialize = @status = Status.new
  def kw(...) = @status.kw(...)
  def lead(a, ...) = @status.report(a, ...)
end

d = Drive.new
block = [18]
d.lead(5, *block)
d.lead(5, *[])
d.lead(*[6, 7])
d.kw(26, *block, sector: 3)
