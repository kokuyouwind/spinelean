class A
  def f; 3; end
  alias g f
end
puts A.new.g
