# 自作の new と allocate を持つ例外クラス（docs/decisions/2026-12-30-class-body-stops.md）

class Named < StandardError
  def self.new(*) = super("made")
end

class Bare < StandardError
  def self.allocate = raise("not called")
  attr_accessor :tag
end

begin
  raise Named.new("x")
rescue Named => e
  p e.class, e.message
end
begin
  raise Bare.new("z"), "w"
rescue Bare => e
  p e.message, e.tag
end
