# もう入っているインスタンス変数への ||= をするスレッド（docs/decisions/2026-12-30-block-and-file-stops.md）

class Cache
  def initialize = @list = [1]
  def list = @list ||= [2]
end
c = Cache.new
p 2.times.map { Thread.new { c.list } }.map(&:value)
