module M
  def hi; 7; end
end
class A
  include M
end
puts A.new.hi
