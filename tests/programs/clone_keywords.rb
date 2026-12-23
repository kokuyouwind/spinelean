# clone と clone(freeze:)、String.new と Hash.new の capacity:
list = [1].freeze
copy = list.clone(freeze: false)
copy << 2
p list, copy, list.clone.frozen?
h = { a: 1 }
g = h.clone(freeze: true)
p g, g.frozen?
begin
  3.clone(freeze: false)
rescue ArgumentError => e
  puts e.message
end
p String.new("ab", capacity: 32), Hash.new(5, capacity: 8)[:x]
