# 段階80: chunk_while・slice_when のブロックが例外で止まる形と、Array#rotate・rotate!（docs/decisions/2026-12-04-slice-raise-rotate.md）
# 例外の前に閉じた区切りをブロックに渡すかどうかは CRuby と Spinel で違う（reports/2026-12-04-slice-when-eager-raise.md）ので、
# ここで例外を起こすのは、ブロックの値を捨てる map だけにする（違いの回帰は tests/programs/spinel_bug_slice_when_eager_raise.rb）

def run_sizes(xs)
  xs.chunk_while { |a, b|
    raise ArgumentError, "negative" if b < 0
    a <= b
  }.map { |r| r.size }
end

def print_runs(xs)
  xs.slice_when { |a, b|
    raise ArgumentError, "negative" if b < 0
    b < a
  }.each { |r| puts r.sum }
end

def turn(xs, k)
  xs.rotate(k)
end

def turn_back(xs, k)
  ys = xs.rotate(k)
  ys.rotate!(-k)
  ys
end

p run_sizes([1, 2, 3, 1, 2])
p run_sizes([-4, 1, 1, 0])
begin
  p run_sizes([1, 2, 0, -2, 5])
rescue ArgumentError => e
  puts "error: #{e.message}"
end
print_runs([3, 1, 2, 5, 4])
p turn([1, 2, 3, 4, 5], 2)
p turn([1, 2, 3, 4, 5], -1)
p turn([1, 2, 3], 9223372036854775807)
p turn([], 3)
p turn_back([1, 2, 3, 4], 7)
xs = [1, 2, 3]
p xs.rotate!
p xs
p xs.rotate
p [[1, 2], [3]].rotate(-3)
