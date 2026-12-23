# spinel-bug: reports/2026-12-23-singleton-instance-of.md
# モジュールの関数として定義した instance_of? は、組み込みの instance_of? ではなく定義したものを呼ぶ
module Asks
  def self.instance_of?(n) = n + 1
end
puts Asks.instance_of?(3)
