# bin/spinelean add の確認用（harness/spinelean_add_check.rb）。tests/programs/fib.rb と同じ。fib(20) は全体の出力の定理を
# decide +kernel で証明すると重すぎるので、add は --by-spec を案内する（段階26）

def fib(n)
  if n < 2
    n
  else
    fib(n - 1) + fib(n - 2)
  end
end

puts fib(20)
