# FizzBuzz（BalasRuby 段階2の目標プログラム。仕様の証明は lean/SpinelSem/StringExamples.lean）
def fizzbuzz(i)
  if i % 15 == 0
    "FizzBuzz"
  elsif i % 3 == 0
    "Fizz"
  elsif i % 5 == 0
    "Buzz"
  else
    i.to_s
  end
end

def fizzbuzz_upto(n)
  i = 1
  while i <= n
    puts fizzbuzz(i)
    i = i + 1
  end
end

fizzbuzz_upto(20)
