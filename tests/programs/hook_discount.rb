# included の本体と、文字列の class_eval でメソッドを作るクラスと、どれが呼ばれるかが実行時に決まる proc。
module Discountable
  OFF = 30

  def self.included(base)
    base.instance_variable_set(:@label, "#{base.name}: #{OFF} off")
    base.class_eval do
      def discounted = price > OFF ? price - OFF : 0
    end
  end
end

class Item
  include Discountable
  attr_reader :price

  def initialize(price) = @price = price
  def self.label = @label

  %w[2 3].each do |count|
    class_eval "def times#{count} = price * #{count}"
  end
end

def discounted_price(price) = Item.new(price).discounted

def pack_price(item) = item.times3

steps = [->(price, by = 1) { price + by }, proc { |price, *more| price * (more.size + 2) }]

p Item.label
p discounted_price(100), discounted_price(20)
p pack_price(Item.new(5)), Item.new(5).times2
p steps.map { |step| step.call(10) }, steps[1].call(10, :a, :b)
