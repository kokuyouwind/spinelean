# input: {}
# input: {"args": ["2"], "random": [0, 0, 0]}
# input: {"args": ["2"], "random": [2, 1, 1]}
# どう混ぜても、配ったカードに抜けも重なりもない（docs/decisions/2026-12-25-random-input.md）

def deal(cards, size)
  cards.shuffle.each_slice(size).to_a
end

if ARGV.empty?
  puts "usage: random_deal SIZE"
else
  hands = deal([1, 2, 3, 4], ARGV[0].to_i)
  p hands.map(&:size)
  p hands.flatten.sort
end
