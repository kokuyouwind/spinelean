# private にしたモジュールの関数を呼んだときの文面（docs/decisions/2026-12-27-core-inheritance-review.md）
module Rates
  def self.base = 3
  def self.shown = base + 1
  private_class_method :base
end

p Rates.shown
begin
  Rates.base
rescue NoMethodError => e
  puts e.message
end
