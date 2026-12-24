# to_ary を定義したクラスのオブジェクトを、組み込みが配列に変換するところ（docs/decisions/2026-12-24-implicit-conversions.md）
$log = []
class Pair
  def initialize(a, b)
    @a = a
    @b = b
  end

  def to_ary
    $log << @a
    [@a, @b]
  end
end

class Wrong
  def to_ary = 5
end

def try
  p yield
rescue TypeError => e
  puts "#{e.class}: #{e.message}"
end

def add(xs, x) = xs + x

w = Pair.new(1, [2])
try { [0] + w }
try { [1, 0] - w }
try { [0] | w }
try { [1, 0] & w }
try { [0].concat(w, [3], Pair.new(8, 9)) }
try { [1, 1] <=> w }
try { [7, 8].zip(w) }
try { Array(w) }
try { [w, [5, w]].flatten }
try { [w].flatten(1) }
try { [[3, 4], w].transpose }
try { [Pair.new(1, "b"), 6].join("-") }
try { add([], w) }
a, b = w
p a, b
xs = [1, 2, 3]
xs[1, 1] = w
xs = xs + w
p xs
puts w, [w], 4
[Wrong.new, nil, 3].each do |x|
  try { [0] + x }
  try { (c, d = x; [c.class, d]) }
end
p w.to_ary, $log
