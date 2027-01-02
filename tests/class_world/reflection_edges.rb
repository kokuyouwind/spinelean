# クラスとメソッドの情報の、間違えやすい形（docs/decisions/2027-01-02-world-reflection.md）

def try
  p yield
rescue StandardError => e
  puts "#{e.class}: #{e.message}"
end

module Plain; def plain = 1; end
module Quiet; def self.append_features(klass) = nil; end
module Hidden; X = 1; private_constant :X; end
class Ice; def f = 1; end
Ice.freeze

# 凍結より先に調べるものと、後に調べるもの
try { Ice.private_constant }
try { Ice.include(Quiet) }
try { Ice.include(Plain) }
try { Ice.include(String) }
try { Ice.send(:undef_method, :none) }
try { Ice.singleton_class.const_set(:Y, 1) }
try { class << Ice; class Inner; end; end }

# 自分の定数は、prepend したモジュールより先
class Own; X = 2; prepend Hidden; end
try { Own.constants }

class Box; class Part; end; send("private_" + "constant", :Part); end
try { class Box::Part < String; end }
try { Box.singleton_class.allocate }

# send で呼ぶ一覧と parameters
class Pair; def a = 1; def b(x) = x; end
try { Pair.new.send(:public_methods, false).sort }
try { Pair.instance_method(:b).send(:parameters) }
try { Pair.instance_methods(false).map { |m| "#{m}!" }.sort }

class Top; def self.f = :top; end
class Mid < Top; def self.f = :mid; end
class Low < Mid; end
try { Low.singleton_class.instance_method(:f).super_method.owner }

class Any; def self.respond_to_missing?(m, all) = true; end
try { Any.method(:x).owner }

class Echo
  def respond_to_missing?(m, all) = m == :foo
  def method_missing(m, *args) = super
  def bare = missing_name
end
try { Echo.new.bare rescue $!.class }
try { Echo.new.method(:foo).call rescue $!.class }
