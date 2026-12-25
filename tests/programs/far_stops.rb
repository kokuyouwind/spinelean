# 開き直した Array の中の to_enum と、条件の中で開き直した String（docs/decisions/2026-12-25-splat-and-super.md）
class Array
  def each_far(limit)
    return to_enum(:each_far, limit) unless block_given?

    each { |x| yield x if x > limit }
    self
  end
end

def label(name) = [name.partition("o"), name.upcase]

p [0, 3, 8, 24].each_far(5).to_a
p [0, 3, 8].each_far(1).map { |x| x * 2 }
[4, 9].each_far(4) { |x| p x }
p label("dock")
if ARGV.size < 5
  class String
    def partition(sep) = "#{self} without #{sep}"
  end
end
p label("dock")
