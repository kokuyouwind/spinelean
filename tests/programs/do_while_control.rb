# 段階15: begin ... end while / until の中の next と break、空の本体、
# rescue のない begin ... end（文の並びをまとめるだけ）
i = 0
begin
  i += 1
  next if i == 2
  puts i
end while i < 4

j = 0
begin
  j += 1
  break if j == 3
  puts j
end while true
puts j

begin end while false

n = 5
begin
  n -= 1
  next if n % 2 == 1
  puts n
end until n <= 0

k = 10
begin k += 1 end while false
puts k

x = begin
  k += 1
  k * 2
end
puts x

y = 0
y = begin; y += 10; end until y > 30
puts y

m = 0
begin
  m += 1
  [1, 2, 3].each { |z| next if z == 2; m += z }
end while m < 20
puts m

def first_square_over(limit)
  i = 0
  begin
    i += 1
    return i if i * i > limit
  end while true
end
puts first_square_over(50)

# 値として使う: break の値か、条件が偽になって終われば nil
j = 0
r = (begin
  j += 1
  break j * 7 if j == 3
end while true)
puts r
r2 = (begin; j += 1; end while j < 10)
puts r2 == nil
