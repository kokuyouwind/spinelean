# 記号を範囲に収め、行を欄に分け、固定長の枠に書き込む（docs/decisions/2026-12-28-string-symbol-rest.md）
def shelf(name) = name.clamp(:b, :y)

def shelved?(name) = name.between?(:b, :y)

def fields(line, count) = line.split(nil, count)

def stamp(frame, at, text)
  frame[at, text.length] = text
  frame
end

p shelf(:a), shelf(:cat), shelf(:zoo), shelved?(:cat)
p fields(" red  green blue ", 2)
f = "....".b
p stamp(f, 1, "ab"), stamp(f, -1, "\xFF".b)
p f.slice!(1, 2), f
begin
  shelved?(3)
rescue ArgumentError => e
  puts e.message
end
begin
  stamp("ab".freeze, 0, "c")
rescue FrozenError => e
  puts e.message
end
