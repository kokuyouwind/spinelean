# 凍結した String（docs/decisions/2026-12-22-freeze.md）
s = +"abc"
s.freeze
p s.frozen?, s, s.size, s + "d", s == "abc", "abc" == s, s.upcase, s[0]
def t; yield; rescue FrozenError => e; puts "#{e.class}: #{e.message}"; end
t { s << "d" }
t { s.upcase! }
t { s.gsub!("a", "b") }
t { s.tr!("x", "y") }
t { s.clear }
t { s.replace("z") }
t { s[0] = "q" }
t { s.squeeze! }
e = (+"").freeze
t { e.squeeze! }
u = +s
u << "z"
p u, u.frozen?, s.dup.frozen?
puts s, "#{s}!"
N = "lit".freeze
t { N << "x" }
p N.frozen?
p s.gsub(/b/) { |m| m * 2 }, s.each_char.to_a, s.bytes, s.scan(/./) { |q| puts q }
h = {"abc" => 1}; p h[s]
p [s, "b"].join("-"), [s].include?("abc"), s.to_s.frozen?
