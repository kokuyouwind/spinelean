# Spinel の builtins/enumerable.rb（2026.10.25、2814693f6）の Enumerable のメソッドの Ruby の定義を、
# spinelean の Ruby に書き写したもの（MIT ライセンス、Copyright (c) 2026 Yukihiro Matsumoto）。
# Spinel はこのファイルの `def m` を、受け手を最初の引数にとるトップレベルの関数に書き換え（`self` と受け手なしの呼び出しが
# その引数になる）、`recv.m(args) { }` を `__enum_m(recv, args) { }` に書き換えてコンパイルする。ここではその書き換えた後の形を
# 書く（受け手の引数を recv、受け手なしの each を recv.each、__no_false を __enum___no_false にした）。
# 書き換えたところ: min_by・max_by は n つきの枝（コンパイラの組み込み __enum_count_int を呼ぶ）を写さず、n なしの枝だけにした。
# コメントは省いた。写していないもの: each_with_object・cycle・each_with_index・inject・reduce（__enum_pairs・Enumerator.new・
# first などを使う形）。
# 仕様: lean/SpinelSem/Specs/EnumerableDefs.lean（配列を受け手にしたとき、状態を変えないブロックなら組み込みのメソッドと
# 同じ結果になること）
def __enum_tally(recv, hash = nil)
  __enum___no_false(recv, hash, "Hash")
  if hash
    recv.each { |x| hash[x] = hash.fetch(x, 0) + 1 }
    hash
  else
    counts = {}
    recv.each { |x| counts[x] = counts.fetch(x, 0) + 1 }
    counts
  end
end

def __enum_partition(recv)
  if block_given?
    yes = []
    no = []
    recv.each { |x| (yield(x) ? yes : no) << x }
    [yes, no]
  else
    recv.each
  end
end

def __enum_group_by(recv)
  if block_given?
    groups = {}
    recv.each { |x| (groups[yield(x)] ||= []) << x }
    groups
  else
    recv.each
  end
end

def __enum_min_by(recv)
  if block_given?
    best = nil
    best_key = nil
    found = false
    recv.each do |x|
      key = yield x
      if found
        c = key <=> best_key
        raise ArgumentError, "comparison of #{key.class} with #{(best_key.nil? || best_key == true || best_key == false || best_key.is_a?(Numeric) || best_key.is_a?(Symbol)) ? best_key.inspect : best_key.class} failed" if c.nil?
        if c < 0
          best = x
          best_key = key
        end
      else
        best = x
        best_key = key
        found = true
      end
    end
    best
  else
    recv.each
  end
end

def __enum_max_by(recv)
  if block_given?
    best = nil
    best_key = nil
    found = false
    recv.each do |x|
      key = yield x
      if found
        c = key <=> best_key
        raise ArgumentError, "comparison of #{key.class} with #{(best_key.nil? || best_key == true || best_key == false || best_key.is_a?(Numeric) || best_key.is_a?(Symbol)) ? best_key.inspect : best_key.class} failed" if c.nil?
        if c > 0
          best = x
          best_key = key
        end
      else
        best = x
        best_key = key
        found = true
      end
    end
    best
  else
    recv.each
  end
end

def __enum_minmax_by(recv)
  if block_given?
    min = nil
    max = nil
    min_key = nil
    max_key = nil
    found = false
    recv.each do |x|
      key = yield x
      if found
        c = key <=> min_key
        raise ArgumentError, "comparison of #{key.class} with #{(min_key.nil? || min_key == true || min_key == false || min_key.is_a?(Numeric) || min_key.is_a?(Symbol)) ? min_key.inspect : min_key.class} failed" if c.nil?
        if c < 0
          min = x
          min_key = key
        end
        c = key <=> max_key
        raise ArgumentError, "comparison of #{key.class} with #{(max_key.nil? || max_key == true || max_key == false || max_key.is_a?(Numeric) || max_key.is_a?(Symbol)) ? max_key.inspect : max_key.class} failed" if c.nil?
        if c > 0
          max = x
          max_key = key
        end
      else
        min = x
        max = x
        min_key = key
        max_key = key
        found = true
      end
    end
    [min, max]
  else
    recv.each
  end
end

def __enum_minmax(recv)
  min = nil
  max = nil
  found = false
  if block_given?
    recv.each do |x|
      if found
        c = yield(x, min)
        raise ArgumentError, "comparison of #{min.class} with #{(x.nil? || x == true || x == false || x.is_a?(Numeric) || x.is_a?(Symbol)) ? x.inspect : x.class} failed" if c.nil?
        min = x if c < 0
        c = yield(x, max)
        raise ArgumentError, "comparison of #{max.class} with #{(x.nil? || x == true || x == false || x.is_a?(Numeric) || x.is_a?(Symbol)) ? x.inspect : x.class} failed" if c.nil?
        max = x if c > 0
      else
        min = x
        max = x
        found = true
      end
    end
    [min, max]
  else
    recv.each do |x|
      if found
        c = x <=> min
        raise ArgumentError, "comparison of #{min.class} with #{(x.nil? || x == true || x == false || x.is_a?(Numeric) || x.is_a?(Symbol)) ? x.inspect : x.class} failed" if c.nil?
        min = x if c < 0
        c = x <=> max
        raise ArgumentError, "comparison of #{max.class} with #{(x.nil? || x == true || x == false || x.is_a?(Numeric) || x.is_a?(Symbol)) ? x.inspect : x.class} failed" if c.nil?
        max = x if c > 0
      else
        min = x
        max = x
        found = true
      end
    end
    [min, max]
  end
end

def __enum_filter_map(recv)
  if block_given?
    out = []
    recv.each do |x|
      v = yield x
      out << v if v
    end
    out
  else
    recv.each
  end
end

def __enum_flat_map(recv)
  if block_given?
    out = []
    recv.each do |x|
      v = yield x
      if v.is_a?(Array)
        out.concat(v)
      else
        out << v
      end
    end
    out
  else
    recv.each
  end
end

def __enum_count(recv)
  if block_given?
    n = 0
    recv.each { |x| n += 1 if yield(x) }
    n
  else
    n = 0
    recv.each { |x| n += 1 }
    n
  end
end

def __enum_any?(recv)
  if block_given?
    found = false
    recv.each do |x|
      if yield(x)
        found = true
        break
      end
    end
    found
  else
    found = false
    recv.each do |x|
      if x
        found = true
        break
      end
    end
    found
  end
end

def __enum_all?(recv)
  if block_given?
    result = true
    recv.each do |x|
      unless yield(x)
        result = false
        break
      end
    end
    result
  else
    result = true
    recv.each do |x|
      unless x
        result = false
        break
      end
    end
    result
  end
end

def __enum_none?(recv)
  if block_given?
    result = true
    recv.each do |x|
      if yield(x)
        result = false
        break
      end
    end
    result
  else
    result = true
    recv.each do |x|
      if x
        result = false
        break
      end
    end
    result
  end
end

def __enum_one?(recv)
  if block_given?
    n = 0
    recv.each do |x|
      n += 1 if yield(x)
      break if n > 1
    end
    n == 1
  else
    n = 0
    recv.each do |x|
      n += 1 if x
      break if n > 1
    end
    n == 1
  end
end

def __enum_find(recv)
  if block_given?
    found = nil
    recv.each do |x|
      if yield(x)
        found = x
        break
      end
    end
    found
  else
    recv.each
  end
end

def __enum_find_index(recv)
  if block_given?
    idx = nil
    i = 0
    recv.each do |x|
      if yield(x)
        idx = i
        break
      end
      i += 1
    end
    idx
  else
    idx = nil
    i = 0
    recv.each do |x|
      if x
        idx = i
        break
      end
      i += 1
    end
    idx
  end
end

def __enum_take_while(recv)
  if block_given?
    out = []
    recv.each do |x|
      break unless yield x
      out << x
    end
    out
  else
    recv.each
  end
end

def __enum_drop_while(recv)
  if block_given?
    out = []
    dropping = true
    recv.each do |x|
      dropping = false if dropping && !yield(x)
      out << x unless dropping
    end
    out
  else
    recv.each
  end
end

def __enum_grep(recv, pattern)
  out = []
  if block_given?
    recv.each { |x| out << yield(x) if pattern === x }
  else
    recv.each { |x| out << x if pattern === x }
  end
  out
end

def __enum_grep_v(recv, pattern)
  out = []
  if block_given?
    recv.each { |x| out << yield(x) unless pattern === x }
  else
    recv.each { |x| out << x unless pattern === x }
  end
  out
end

def __enum___no_false(recv, opt, what)
  raise TypeError, "no implicit conversion of false into #{what}" if !opt && !opt.nil?
end

xs = [3, 1, 4, 1, 5, 9, 2, 6]
p __enum_partition(xs) { |x| x.odd? }
p __enum_group_by(xs) { |x| x % 3 }
p __enum_min_by(xs) { |x| (x - 4).abs }
p __enum_max_by(xs) { |x| -x }
p __enum_minmax_by(xs) { |x| x % 4 }
p __enum_minmax(xs)
p __enum_minmax(xs) { |a, b| b <=> a }
p __enum_minmax([])
p __enum_filter_map(xs) { |x| x * 10 if x.even? }
p __enum_flat_map(xs) { |x| x > 4 ? [x, x] : x }
p __enum_count(xs) { |x| x > 2 }
p __enum_count(xs)
p __enum_any?(xs) { |x| x > 8 }
p __enum_all?(xs) { |x| x > 0 }
p __enum_none?(xs) { |x| x > 9 }
p __enum_one?(xs) { |x| x == 4 }
p __enum_any?([nil, false])
p __enum_find(xs) { |x| x > 4 }
p __enum_find_index(xs) { |x| x > 4 }
p __enum_take_while(xs) { |x| x < 5 }
p __enum_drop_while(xs) { |x| x < 5 }
p __enum_tally(xs)
p __enum_tally(xs, { 1 => 10 })
p __enum_grep(xs, 2..4)
p __enum_grep(xs, 2..4) { |x| x * 100 }
p __enum_grep_v(xs, 2..4)
p __enum_min_by(["bb", "a", "ccc"]) { |s| s.length }
begin
  __enum_min_by([1, "a"]) { |x| x }
rescue ArgumentError => e
  puts e.message
end
begin
  __enum_minmax([2, :a])
rescue ArgumentError => e
  puts e.message
end
begin
  __enum_tally(xs, false)
rescue TypeError => e
  puts e.message
end
p __enum_partition(xs) { |x| x > 3 } == xs.partition { |x| x > 3 }
p __enum_min_by(xs) { |x| x % 5 } == xs.min_by { |x| x % 5 }
p __enum_group_by(xs) { |x| x.even? } == xs.group_by { |x| x.even? }
