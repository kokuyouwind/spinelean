# 値で受けて raise する例外と、後で書く例外クラス（docs/decisions/2026-12-30-core-and-conversion-stops.md）

class Marked < StandardError
  def initialize(text = "none") = super(block_given? ? yield(text) : text)
end
def go(k, m)
  raise k, m
rescue => x
  p x.class, x.message
end
go(Marked.new("f"), "again")
go(RuntimeError, "r")
class Second < StandardError
  def initialize(t) = super("<#{t}>")
end
class AppError < StandardError; end
go(AppError, "boom")
go(Second, "s")
go(Marked, "t")
def g0(k)
  raise k
rescue => x
  p x.message
end
g0(AppError)
g0(Marked)
