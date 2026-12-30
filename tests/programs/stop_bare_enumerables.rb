# each のない Enumerable のオブジェクトを渡した Set の演算（docs/decisions/2026-12-30-block-and-file-stops.md）

class Bag
  include Enumerable
end

def try
  p yield
rescue NoMethodError, ArgumentError => e
  p [e.class, e.message]
end

b = Bag.new
s = Set[1]
try { s | b }
try { s & b }
try { s.merge([4], b) }
try { s }
try { s.subset?(b) }
try { s == b }
try { Set[] - b }
try { b.to_set }
