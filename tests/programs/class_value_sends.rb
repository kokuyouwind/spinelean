# クラスの値への send・new・superclass と、継承したクラスの関数の self（docs/decisions/2026-12-31-class-value-send.md）
class Base
  def initialize(v = 0) = @v = v
  def v = @v
  def self.make = new(1)
  def self.tag(x = 3) = [name, x]
end
class Leaf < Base
  def self.tag(x) = [x]
end

def try
  yield
rescue NoMethodError, ArgumentError, TypeError => e
  [e.class, e.message]
end

NAMES = %w[make tag superclass nope]

# 名前だけで呼ぶ継承した関数の self は、呼んだクラス
p [Leaf, Base].map { |k| k.send(:make).class }
p [Leaf, Base].map(&:make).map(&:class)
p [Leaf, Base].map { |k| k.send(NAMES[0]).class }

[Base, Leaf].each do |k|
  p try { k.send(:tag) }, try { k.send("tag", 7) }, try { k.public_send(:tag, 7, 8) }
  p try { k.send(NAMES[2]) }, try { k.send(NAMES[3], 1) }, k.send(:new, 5).v
end
