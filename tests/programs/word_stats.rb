# 段階45: 残りの Enumerable・each_with_object・step（定理の対象。lean/SpinelSem/Specs/WordStats.lean）
class WordList
  include Enumerable

  def initialize(words)
    @words = words
  end

  def each
    @words.each { |w| yield w }
    self
  end
end

list = WordList.new(%w[pear fig apple kiwi plum])
p list.group_by { |w| w.length }
p list.map { |w| w.length }.each_with_object({}) { |n, h| h[n] = h.fetch(n, 0) + 1 }
p list.min_by { |w| w.length }
p list.sort_by { |w| w }
list.each_slice(2) { |s| p s }
p list.find { |w| w.length > 4 }
evens = []
0.step(8, 4) { |i| evens << i }
p evens
