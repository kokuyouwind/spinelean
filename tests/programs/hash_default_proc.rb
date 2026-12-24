# 後から入れる既定のブロック `h.default_proc = f`
h = { "a" => 1 }
f = ->(t, k) { [t.size, k] }
p((h.default_proc = f).equal?(f))
p h["a"], h["zz"], h.size
p h.default_proc.call({}, 2), h.default, h.default("q")

h.default_proc = proc { |t, k| t[k] = k.size }
h["four"] += 10
p h, h["xyz"], h.keys

w = { "x" => "y" }
w.default_proc = lambda { |_, k| return nil if k.empty?; k.upcase }
p w["ab"], w[""], w["x"], w.fetch("ab", 0), w.key?("ab")

w.default = 5
p w["ab"], w.default_proc, w.default
w.default_proc = nil
p w["ab"], w.default_proc
