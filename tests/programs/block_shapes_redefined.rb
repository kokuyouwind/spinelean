# `nil?` を定義し直しても、ブロックがあるかの答えは変わらない（docs/decisions/2026-12-29-block-shapes.md）
class NilClass
  def nil? = false
end

class Asker
  def ask(x, &b) = [x, block_given?]
end
p Asker.new.ask(1), Asker.new.ask(2) { 3 }

# Hash の `select!.each` は、キーと値を2つの値として渡す
stock = { a: 1, b: 2 }
p stock.select!.each { |*pair| pair.last > 1 }, stock
