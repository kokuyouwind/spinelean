# 配列を展開する引数の隣で、`&x` が to_proc を呼ぶ
class Conv
  def to_proc(*)
    p :converted
    proc { |x| [:called, x] }
  end
end
class Broken
  def to_proc = raise("conversion")
end
def many = (p :many; [1, 2])
def take(*xs, &b) = [xs, b.call(5)]
p take(*many, &Conv.new)
begin
  take(*many, &Broken.new)
rescue => e
  p e.message
end
