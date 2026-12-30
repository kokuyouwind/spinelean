# 端のない Range と、数でない値の cover?・step・%
def try
  p yield
rescue => e
  puts "#{e.class}: #{e.message}"
end

all = [nil..nil][0]
low = [..3][0]
words = ["a".."e"][0]
try { all.cover?(:any) }
try { all.include?(2.5) }
try { low.step(2) }
try { low % 0.5 }
try { words.step(0.0) { |x| p x } }
try { words.step([1]) { |x| p x } }
try { words % 2 }
try { (1..10) % 3 }
try { (1..5).cover?(2...4) }
try { (1..5).cover?(2..) }
try { (1..5).cover?("3") }
try { (1..5) === nil }
