# モジュールの本体に書いた文（ローカル変数・表への登録・出力・private_constant・attr_accessor・2つ目の本体）と、
# クラスの本体のローカル変数（docs/decisions/2026-12-24-module-body.md）
module Units
  LIMIT = 3
  private_constant :LIMIT
  @table = {}

  def self.define(name, rate) = @table[name] = rate

  puts "body"
  define(:mm, 1)
  define(:cm, 10)

  def self.rate(name) = @table[name]

  n = LIMIT * 2
  SIX = n
  3.times { |i| n += i }
  puts n
  puts "loaded" unless @table.empty?

  attr_accessor :unit

  def self.size = @table.size
  def in_mm(x) = x * Units.rate(unit)
end

module Units
  define(:m, 1000)
  @sealed = true
  def self.sealed? = @sealed
end

class Ruler
  include Units
  base = 4
  sizes = [1, 2].map { |k| k * base }
  p sizes
  SIZES = sizes.freeze
end

r = Ruler.new
r.unit = :cm
p r.in_mm(5), Units.rate(:m), Units.size, Units::SIX, Units.sealed?, Ruler::SIZES
