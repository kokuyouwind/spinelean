# 段階17: Hash の基本（リテラル・Hash.new(d)・[]・[]=・+=・size・key? など・fetch・delete・keys・values・each・each_pair・break）
h = {1 => 10, 2 => 20}
puts h[1]
puts h[3] == nil
h[3] = 30
h[1] = 11
puts h.size
puts h.length
puts h.key?(2)
puts h.include?(5)
puts h.has_key?(3)
puts h.member?(1)
puts h.fetch(2)
puts h.fetch(9, 0)
h.each { |k, v| puts k * 100 + v }
puts h.keys.size
puts h.values[0]
puts h.delete(2)
puts h.delete(7) == nil
puts h.size
puts h.empty?
puts({}.empty?)
s = {"a" => 1}
s["b"] = 2
s["a"] += 5
puts s["a"]
puts s.size
s.each_pair { |k, v| puts k; puts v }
g = Hash.new(0)
g[5] += 1
g[5] += 1
puts g[5]
puts g[6]
c = h
c[4] = 1
puts h.size
x = h.each { |k, v| v }
puts x.size
r = h.each do |k, v|
  break k * 2 if v == 30
end
puts r
h.each { |k, v| h[k] = v + 1 }
puts h[1]
d = {1 => 2, 1 => 3}
puts d[1]
puts d.size
