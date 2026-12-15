# Spinel の builtins/enumerator.rb（2026.10.25、2814693f6）の Enumerator を1つずつ回す helper を、
# spinelean の Ruby に書き写したもの（MIT ライセンス、Copyright (c) 2026 Yukihiro Matsumoto）。
# Spinel は break するブロックを Enumerator に渡す `enum.m(args) { ... }` を `__enumw_m(enum, args) { ... }` に書き換える。
# 書き換えたところはない（String の部品を回す __enumw_str_*_with_index と each_slice・each_cons は写していない）。
# 仕様: lean/SpinelSem/Specs/EnumwHelpers.lean（配列を受け手にしたとき、状態を変えないブロックなら組み込みの
# map・select・reject・filter_map・inject・each_with_object と同じ結果になること、など）
def __enumw_map(recv)
  acc = []
  recv.each { |x| acc << yield(x) }
  acc
end

def __enumw_select(recv)
  acc = []
  recv.each { |x| acc << x if yield(x) }
  acc
end

def __enumw_reject(recv)
  acc = []
  recv.each { |x| acc << x unless yield(x) }
  acc
end

def __enumw_filter_map(recv)
  acc = []
  recv.each do |x|
    v = yield(x)
    acc << v if v
  end
  acc
end

def __enumw_each_with_object(recv, memo)
  recv.each { |x| yield x, memo }
  memo
end

def __enumw_inject0(recv)
  first = true
  acc = nil
  recv.each do |x|
    if first
      acc = x
      first = false
    else
      acc = yield(acc, x)
    end
  end
  acc
end

def __enumw_inject1(recv, init)
  acc = init
  recv.each { |x| acc = yield(acc, x) }
  acc
end

def __enumw_with_index(recv, off = 0)
  i = off
  recv.each do |x|
    yield x, i
    i += 1
  end
  recv
end

def __enumw_each_entry(recv)
  recv.each { |x| yield x }
  recv
end

xs = [3, 1, 4, 1, 5]
p __enumw_map(xs) { |x| x * 2 }
p __enumw_select(xs) { |x| x > 2 }
p __enumw_reject(xs) { |x| x > 2 }
p __enumw_filter_map(xs) { |x| x * 10 if x.odd? }
p __enumw_each_with_object(xs, []) { |x, m| m << x + 1 }
p __enumw_inject0(xs) { |a, x| a + x }
p __enumw_inject0([]) { |a, x| a + x }
p __enumw_inject1(xs, 100) { |a, x| a - x }
__enumw_with_index(xs, 1) { |x, i| puts "#{i}: #{x}" }
__enumw_each_entry(xs) { |x| print x }
puts
p __enumw_map(xs) { |x| break x * 100 if x == 4; x }
p __enumw_map(xs.each) { |x| x + 1 }
p __enumw_with_index(xs.each, 0) { |x, i| break i if x == 1 }
p xs.map { |x| x * 2 } == __enumw_map(xs) { |x| x * 2 }
