# 例外の receiver・args・key と、受け手が持たないメソッドの呼び出し（docs/decisions/2026-12-25-error-fields.md）
class Box
  attr_accessor :item

  def initialize(item)
    @item = item
  end

  def inspect = "#<Box #{@item.inspect}>"

  def fill(x)
    @item = x
  end
end

def report
  yield
  puts "ok"
rescue KeyError => e
  puts "#{e.message} / key #{e.key.inspect} of #{e.receiver.inspect}"
rescue NoMethodError => e
  puts "#{e.message} / #{e.receiver.inspect} #{e.args.inspect}"
rescue FrozenError => e
  puts "#{e.message} / #{e.receiver.inspect}"
end

box = Box.new(1)
prices = { apple: 120 }
report { box.fill(2) }
report { box.push(1, "a") }
report { box.item = 5 }
report { prices.fetch(:pear) }
report { prices.fetch(:apple) }
report { prices.freeze[:pear] = 1 }
report { [1].freeze << 2 }

# 起こし直しても、受け手と引数は変わらない
def twice(x)
  x.zork(1, 2)
rescue NoMethodError
  raise
end

begin
  twice(box)
rescue NoMethodError => e
  p e.args, e.receiver
end

# 自分で起こした例外は、受け手を持たない
begin
  begin
    raise KeyError, "none"
  rescue KeyError => e
    e.key
  end
rescue ArgumentError => e
  p e.message
end

p((box.missing_name(1) rescue "no such method"))
