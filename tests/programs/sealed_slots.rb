# 凍結した配列への `a[i] = v`（docs/decisions/2026-12-29-blockless-enumerable.md）。添字1つの負の範囲外だけは、凍結より先に添字を調べる
# known-diff: 固定した版の Spinel は、負の範囲外の添字でも凍結を先に調べて FrozenError にする

def place(slots, i, name)
  slots[i] = name
end

def seat(slots, i, name)
  place(slots, i, name)
  "ok"
rescue => e
  "#{e.class}: #{e.message}"
end

slots = ["ann", "bob", "cid"].freeze
[-9, -4, -3, 0, 2, 3].each { |i| puts seat(slots, i, "dan") }

def span(slots, i, n)
  slots[i, n] = ["eve"]
  "ok"
rescue => e
  "#{e.class}: #{e.message}"
end

puts span(slots, -9, 1)
puts span(slots, 0, -1)
puts seat(["ann"], -2, "dan")
puts seat(["ann"], -1, "dan")
p slots
