# 書き換えできる String を含む配列の sort・min・max・include?・count・delete（docs/decisions/2026-12-08-mutable-str-array.md）

words = "pear fig apple".split(" ")
sorted = words.sort
words[1] << "s"
p sorted
p words.min
p words.max

names = []
["bob", "al", "cy"].each { |n| names << n.dup }
p names.include?("al")
p names.include?("dan")
p names.count("cy")
names[0] << "by"
p names.sort
p names.max

mixed = ["m", +"k", "z"]
p mixed.sort
p mixed.min
p mixed.max
mixed.delete("k")
p mixed

big = names.max
big << "!"
p names
