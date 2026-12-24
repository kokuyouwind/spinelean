# 組み込みの値に、CRuby にもないメソッドを呼んだときの NoMethodError と、respond_to?
# （docs/decisions/2026-12-24-out-of-model.md）
def try(x)
  p yield(x)
rescue NoMethodError => e
  puts e.message
end

def values = [3, 1.5, "s", :s, nil, true, [1], { a: 1 }]

values.each { |x| try(x) { |v| v.digits } unless x == 3 }
try(3) { |v| v.upcase }
try("s") { |v| v.keys }
try(nil) { |v| v.length }
try([1]) { |v| v.keys }

p 3.respond_to?(:succ)
p 3.respond_to?(:upcase)
p 1.5.respond_to?(:nan?)
p "s".respond_to?("upcase")
p "s".respond_to?(:keys)
p nil.respond_to?(:to_a)
p [1].respond_to?(:each)
p({ a: 1 }.respond_to?(:each_pair))
p({ a: 1 }.respond_to?(:push))
p :s.respond_to?(:puts)
