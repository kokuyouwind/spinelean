# slice_before・slice_after が返す Enumerator と Enumerator.produce（docs/decisions/2026-12-24-builtin-blocks.md）
lines = ["# one", "a", "b", "# two", "c"]
parts = lines.slice_before { |line| line.start_with?("#") }
parts.each { |part| puts "#{part[0]}: #{part.size - 1}" }
p parts.map(&:size)

runs = [1, 2, 4, 5, 7].slice_after { |x| x.even? }
p runs.first(2)
p runs.to_a

# 初めの2つがそろったら、後ろの要素は調べない
found = (1..9).slice_after { |x| puts "see #{x}"; x % 2 == 0 }.first(2)
p found

p Enumerator.produce(1) { |x| x * 3 }.first(5)
p Enumerator.produce([0, 1]) { |a, b| [b, a + b] }.take(5)
p Enumerator.produce(10) { |x| raise StopIteration if x < 8; x - 1 }.take_while { |x| x > 0 }

none = nil
p none&.chunk_while { |a, b| b == a + 1 }
