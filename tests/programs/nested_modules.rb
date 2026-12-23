# クラス・モジュールの中に書いたクラス・モジュールと、開き直したクラス（docs/decisions/2026-12-23-module-rewrite.md）
module Shop
  TAX = 10

  class Error < StandardError; end

  Line = Struct.new(:name, :price)

  class Cart
    LIMIT = 3 # Cart の中だけの定数

    def initialize
      @lines = []
    end

    def add(name, price)
      raise Error, "too many: #{name}" if @lines.size >= LIMIT
      @lines << Line.new(name, price)
      self
    end

    def total = @lines.sum { |l| l.price + l.price * TAX / 100 }
  end

  module Format
    MARK = "*"

    class Error < StandardError; end

    def self.show(cart) = "#{MARK} #{cart.total}"
  end

  def self.open(price)
    Cart.new.add("first", price)
  end
end

# `class A::B` の書き方で開き直す
class Shop::Cart
  attr_reader :lines

  def names
    @lines.map do |l|
      # 名前だけ
      l.name
    end
  end
end

cart = Shop.open(100)
cart.add("second", 200)
puts cart.total
puts Shop::Format.show(cart)
puts cart.names.join(",")
puts Shop::TAX + Shop::Cart::LIMIT
p cart.lines.first
p cart.class, Shop::Line.new("x", 1) == Shop::Line.new("x", 1)
puts "#{cart.class} #{Shop::Error.name}"
begin
  cart.add("third", 1).add("fourth", 2)
rescue Shop::Format::Error => e
  puts "format: #{e.message}"
rescue Shop::Error => e
  puts "#{e.message} (#{e.class})"
  p e
end
puts ::Float::INFINITY > cart.total
