# 組み込みのクラスの `def self.=~` と、本体の include
module Loud
  def loud = :loud
end
class String
  include Loud
  def self.=~(x) = [:own, x]
end
p String =~ 2, "a".loud, "ab" =~ /b/
