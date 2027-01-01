# Array.new(*xs)（docs/decisions/2027-01-01-argument-rest-stops.md）
def try = (p yield) rescue p($!.class, $!.message)
def make(*args) = Array.new(*args)
def fill(*args) = Array.new(*args) { |i| i * 2 }
try { make }
try { make(2) }
try { make(2, :v) }
try { make([1, 2]) }
try { make(1, 2, 3) }
try { make(-1) }
try { make("a") }
try { make([1], 2) }
try { make(nil) }
try { make(0, 1) }
try { fill(3) }
try { fill }
a = make(2, +"t")
a[0] << "u"
p a
b = [1, 2]
c = make(b)
c << 3
p b, c
