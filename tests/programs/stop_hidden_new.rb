# 組み込みのクラスの new を途中で隠し、また見せる。リテラルと組み込みのメソッドが作る値は変わらない
def made
  p yield
rescue NoMethodError => e
  puts e.message
end

made { Array.new(1, 3) }
class Array
  private_class_method :new
end
made { Array.new(2, 0) }
p [1, 2].map { |v| v + 1 }, "a b".split
class Array
  public_class_method :new
end
made { Array.new(2, 0) }
