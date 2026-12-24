# int64 の外の整数を使い、rescue で例外を受け止めるプログラム
BIG = 9223372036854775808

def report
  p yield
rescue RangeError => e
  puts "RangeError: #{e.message}"
rescue ZeroDivisionError, TypeError, ArgumentError => e
  puts "#{e.class}: #{e.message}"
end

report { BIG / 0 }
report { BIG % 0 }
report { BIG + nil }
report { BIG - BIG }
report { BIG.to_s.reverse.to_i }
report { BIG.chr }
report { (-18446744073709551616).chr }
report { 300.chr }
report { -1.chr }
report { 65.chr }

tries = 0
begin
  tries += 1
  raise ArgumentError, "try #{tries}" if tries < 3
  p BIG * 2
rescue ArgumentError => e
  puts e.message
  retry
end
