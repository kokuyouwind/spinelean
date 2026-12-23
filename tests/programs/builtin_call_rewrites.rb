# 読む前に、このファイルに置いた定義の呼び出しなどに書き換える、組み込みのメソッドの呼び出し
h = { a: 1, b: 2 }
p h.fetch(:a) { 0 }, h.fetch(:z) { |k| k.to_s * 2 }, [5, 6].fetch(1) { 0 }, [5, 6].fetch(9) { |i| i + 1 }, [5, 6].fetch(-1) { 0 }
p h.merge({ b: 3, c: 4 }) { |k, old, new| [k, old, new] }, h
h.merge!({ a: 5 }) { |_, old, new| old + new }
h.update({ b: 1 }, { b: 2 }) { |_, old, new| old * 10 + new }
p h

def first_missing(h, keys)
  keys.each { |k| h.fetch(k) { return k } }
  nil
end

p first_missing(h, %i[a q b]), first_missing(h, [:a])
[1, 2].product([3, 4]) { |a, b| print a * b, " " }
puts
p "x\ny\n".lines(chomp: true)
"x\ny".each_line(chomp: true) { |l| p l }
p 2.5.round(half: :even), 3.5.round(half: :even), 2.5.round(half: :down), -2.5.round(half: :up)
p Hash[[[1, 2], [3, 4]]], Hash["k", 1], Hash[h] == h
p Integer.sqrt(0), Integer.sqrt(2), Integer.sqrt(99), Integer.sqrt(100)
list = [1, 2]
copy = list.clone
copy << 3
p list, copy, copy.frozen?, list.freeze.clone.frozen?, list.clone(freeze: false).frozen?, copy.clone(freeze: true).frozen?
p Rational(3, exception: false), Complex(2, exception: false)
row = [1]
row.push(2, k: 3)
p row, "ab".match(/(?<q>a)/).named_captures(symbolize_names: true)
begin
  nil.clone(freeze: false)
rescue ArgumentError => e
  puts e.message
end
begin
  fail "stop"
rescue => e
  puts e.message
end
$stdout.puts "done"
$stdout.flush
