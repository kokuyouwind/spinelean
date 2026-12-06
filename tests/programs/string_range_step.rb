# 段階119: String の Range の step・%（CRuby 4.0.4 の range_step の String の枝。step_i_iter と rb_str_upto_each）
acc = []
("a".."k").step(3) { |c| acc << c }
p acc
p ("a".."k").step(3).to_a, ("a"..."j").step(3).to_a
p (("a".."k") % 4).to_a
p ("a".."e").step(1).to_a, ("a".."e").step(10).to_a
p ("08".."15").step(3).to_a, ("9".."11").step(2).to_a
p ("y".."ad").step(2).to_a, ("a".."zz").step(100).to_a
p ("e".."a").step(2).to_a, ("a"..."a").step(2).to_a, ("a".."a").step(2).to_a
p ("a"..).step(5).first(3), ("8"..).step(4).first(3)
out = []
("a".."e").step { |c| out << c }
p out
r = ("a".."e").step(2) { |c| c }
p r
p ("a".."z").step(5) { |c| break c + c if c == "k" }
neg = []
("a".."e").step(-1) { |c| neg << c }
("a".."e").step(0) { |c| neg << c }
p neg
p ("a".."e").step(2).map { |c| c.upcase }
p ("a".."e").step(2).each_with_index.to_a
p ("a".."i").step(2).select { |c| c != "e" }
e = ("a".."e").step(2)
p e.next, e.next, e.next
begin
  e.next
rescue StopIteration
  p :stop
end
n = 0
("a".."zz").step(26) { |s| n += 1 }
p n
