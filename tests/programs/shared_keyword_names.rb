# 組み込みと同じ名前の、キーワード引数を取る自作のメソッドと、half: のある round の桁（docs/decisions/2026-12-25-misfit-calls.md）
class Track
  def round(*digits, half: :none) = [:track, digits, half]
  def step(by:, to: 0) = [:track, by, to]
  def lines(chomp: false) = [:track, chomp]
end

[Track.new, 2.5, 15, -7].each { |x| p x.round(half: :even), x.round(-1, half: :down) }
# Spinel は、組み込みの値と自作の値が混じる変数から step(by:) を呼ぶと TypeError になる
[Track.new].each { |x| p x.step(by: 2, to: 6).to_a }
p 1.step(by: 2, to: 6).to_a, 1.5.step(by: 2, to: 6).to_a
[Track.new, "a\nb"].each { |x| p x.lines(chomp: true) }

[nil, 1.7, "a", :x, 1.0 / 0].each do |d|
  [25, 2.25].each do |x|
    p x.round(d, half: :up)
  rescue TypeError, RangeError => e
    p e.message
  end
end
