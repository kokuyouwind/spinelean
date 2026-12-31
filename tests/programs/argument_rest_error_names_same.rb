# 例外の name と equal? を一緒に読む。プログラムが作った例外の name は、文面からは決まらない（docs/decisions/2027-01-01-argument-rest-stops.md）
begin
  raise NameError, "undefined method 'fake' for nil"
rescue NameError => e
  p e.name
end
begin
  nil.real
rescue NameError => e
  p e.name
end
x = [1]
p x.equal?(x), x.equal?(x.dup)
