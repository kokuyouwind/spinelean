# 名前から定数を引く const_get・const_defined? と、public_send での代入（docs/decisions/2026-12-27-constant-lookups.md）
def try
  p yield
rescue NameError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

module Paper
  A4 = 210
  A5 = 148
  module Roll
    WIDE = 914
  end
  def self.pick(n) = const_get(n)
end

class Stock
  LIMIT = 9
  class Bin
    SIZE = 4
  end
  FULL = const_defined?(:LIMIT)
end

class Cold < Stock
  include Paper
  LIMIT = 3
end

# 文字列で決まる名前。自分、include したモジュール、上のクラスの順に見る
%w[LIMIT A4 FULL Bin Nope low].each do |n|
  try { [n, Cold.const_defined?(n)] }
end
%i[LIMIT A5 FULL].each { |n| try { Cold.const_get(n) } }
try { Cold.const_get("A" + 5.to_s) }
try { Cold.const_get("Nope".to_s) }
try { Cold.const_get("low".to_s) }
try { Paper.pick(:A5) }

# 第2引数が false なら、自分のものだけ
p Cold.const_defined?(:A4, false), Cold.const_defined?(:LIMIT, false), Cold.const_defined?(:String), Stock.const_defined?(:String, false)
try { Cold.const_get("A4".to_s, false) }

# `::` でつないだ名前
p Object.const_get("Stock::Bin::SIZE"), Paper.const_get("Roll::WIDE")
%w[Paper::Roll::WIDE Paper::A4 Stock::Bin::NONE].each { |n| p Object.const_defined?(n) }

# public_send での代入
class Dial
  attr_accessor :level
  def mark=(v)
    @level = [v]
    :ignored
  end
end

d = Dial.new
p d.public_send(:level=, 5), d.level
p d.public_send(:mark=, 7), d.level
