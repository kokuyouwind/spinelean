# 本当にない名前の呼び出しと respond_to?（docs/decisions/2026-12-25-missing-methods.md）
class Shelf
  attr_accessor :size

  def initialize(size)
    @size = size
  end

  def self.empty = new(0)
end

class Crate < Shelf
  def lid = :shut
end

Box = Struct.new(:width, :height)

def tried
  yield
  puts "ran"
rescue NoMethodError => e
  puts e.message
end

tried { [Shelf.new(1)].each { |x| x.lid } }
tried { [Crate.new(1)].each { |x| x.lid } }
tried { [Box.new(1, 2)].each { |x| x.lid } }
tried { [Shelf].each { |x| x.lid } }
tried { [Integer].each { |x| x.lid } }
tried { [3, "s"].each { |x| x.lid } }
tried { [Shelf.new(1)].each { |x| x.__send__(:lid) } }
tried { [3].each { |x| x =~ /a/ } }

[Shelf, Crate, Integer].each { |k| p [k.respond_to?(:empty), k.respond_to?(:new), k.respond_to?(:lid)] }
[Shelf.new(1), Crate.new(2), Box.new(3, 4), 5, nil].each { |x| p [x.respond_to?(:lid), x.respond_to?(:size), x.respond_to?(:width)] }

shelf = Shelf.new(4)
p shelf === shelf, shelf === Shelf.new(5)
p (shelf <=> shelf), (shelf <=> Shelf.new(5))
