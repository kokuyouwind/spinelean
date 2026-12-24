# 64 ビットに収まらない Integer を、添字・個数・幅として渡したときの例外（docs/decisions/2026-12-24-boundary-ints.md）。
def report
  p yield
rescue RangeError, ArgumentError, IndexError => e
  puts "#{e.class}: #{e.message}"
end

big = 2**70
xs = [1, 2, 3]
report { xs[big] }
report { xs[-big] }
report { xs.at(2**63) }
report { xs[2**63 - 1] }
report { xs.first(2**63) }
report { xs.take(2**63 - 1) }
report { xs.rotate(2**63) }
report { xs * (2**63) }
report { xs.each_slice(2**63 - 1).to_a }
report { "abc"[big] }
report { "abc"[0, big] }
report { "abc"[0, 2**63 - 1] }
report { "x".ljust(2**63) }
report { "x".ljust(2**63 - 1) }
report { "x".rjust(-2**63) }
report { -1 >> 2**63 }
