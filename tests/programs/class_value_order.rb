# クラスの値どうしの大小の比較（docs/decisions/2026-12-31-class-value-send.md）
class Base; end
class Leaf < Base; end
class Other; end

[Base, Leaf, Other].each do |k|
  p k < Base, k <= Base, k > Leaf, k >= Leaf, k <=> Base, k <=> 3
  p Base > k, Leaf <= k, k < Integer, Object > k
  p k.send(:<, Base), k.send(:<=>, Leaf)
end
