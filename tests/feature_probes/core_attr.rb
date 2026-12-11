class A
  attr_accessor :v
  def initialize; @v = 1; end
end
a = A.new
a.v = 5
puts a.v
