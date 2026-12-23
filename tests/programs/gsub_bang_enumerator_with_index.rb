# 書き換えできる String の gsub! の Enumerator の with_index・each_with_index・each（ブロックの値で置き換える。
# docs/decisions/2026-12-22-sort-enumerator-rest.md）
x = +"hello"
p x.gsub!("l").with_index { |m, i| "#{m}#{i}" }
p x
p x.gsub!(/[0-9]/).with_index(5) { |m, i| (m.to_i + i).to_s }
p x
p x.gsub!("l").each_with_index { |m, i| i.to_s }
p x
p x.gsub!("o").each { |m| m.upcase }
p x
p x.gsub!("z").with_index { |m, i| i.to_s }
p x
