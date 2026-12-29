# main と1つのオブジェクトだけが持つメソッド（docs/decisions/2026-12-29-definition-rest.md）
class Shop
  def open = greet
end

def greet = "hello"
def self.loud = greet
p loud, Shop.new.open
def self.greet(n = 1) = "main #{n}"
p greet, self.greet(2), loud, Shop.new.open
[3].each { |n| p greet(n) }

module Shout
  def cry = super + "!"
end

class Cat
  prepend Shout
  def cry = "meow"
end
p Cat.new.class
tom = Cat.new
kit = tom.dup
def (tom).cry = "purr"
def tom.nap = "zzz"
twin = tom.clone
p tom.cry, kit.cry, twin.cry, twin.nap, tom.class, twin.class

# def より前に動くブロック
def try
  p yield
rescue NameError => e
  puts "#{e.class}: #{e.message}"
end
try { later }
def later = :now
try { later }
