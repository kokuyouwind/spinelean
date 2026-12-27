# 値にしたクラスの const_defined?（docs/decisions/2026-12-27-constant-lookups.md）
module Sized
  WIDTH = 4
end

class Box
  LIMIT = 9
  include Sized
end

class Crate < Box
  STACK = 2
end

[Box, Crate, Box.new.class].each do |k|
  p k.const_defined?(:LIMIT), k.const_defined?(:STACK), k.const_defined?("WIDTH"), k.const_defined?(:String), k.const_defined?(:Nope)
end
begin
  [5][0].const_defined?(:LIMIT)
rescue NoMethodError => e
  puts e.message
end
