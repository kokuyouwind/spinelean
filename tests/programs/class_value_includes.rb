# クラスの値の include? と大小の比較（docs/decisions/2026-12-31-class-value-send.md）
module Audited; end
module Unused; end
class Base; end
class Leaf < Base; include Audited; end

def try
  yield
rescue TypeError => e
  [e.class, e.message]
end

[Base, Leaf].each do |k|
  p k.include?(Audited), k.include?(Unused), k.include?(Kernel), k.include?(Comparable)
  p try { k.include?(Base) }, try { k.include?(3) }, try { k.include?(nil) }
end
