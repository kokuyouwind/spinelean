# spinel-bug: reports/2026-12-30-beginless-range-step.md
# 始まりのない Range の step・% は、終わりか幅が数でなければ例外になる。文面は、幅の有無とブロックの有無で違う
def try
  p yield
rescue => e
  puts "#{e.class}: #{e.message}"
end

all = [nil..nil][0]
low = [..3][0]
words = ["a".."e"][0]
try { all.include?("x") }
try { all.step(2) }
try { all % 2 }
try { low.step(0).begin }
try { low.step("a") }
try { low.step { |x| p x } }
try { (nil..nil).step { |x| p x } }
try { ("b".."b").step([1]) { |x| p x } }
