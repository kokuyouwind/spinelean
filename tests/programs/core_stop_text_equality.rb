# 文字列の `==` は、右辺が to_str を持てば、右辺の `==` に聞く
class Any
  def to_str = "any"
  def ==(o) = true
end
class Plain
  def ==(o) = true
end
p "a" == Any.new, "a" == Plain.new, "a" != Any.new
