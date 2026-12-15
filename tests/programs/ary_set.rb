# Spinel の packages/set/set.rb（2026.10.25、2814693f6）の、配列で持つ Set の核を spinelean の Ruby に書き写したもの
# （MIT ライセンス、Copyright (c) 2026 Yukihiro Matsumoto）。長いコメントは省いた。書き換えたところ:
# - クラスの名前を Set から ArySet にした（意味論は組み込みの Set を別に持つので、同じ名前にすると定義し直しになる）
# - compare_by_identity（@ident）・freeze の検査（check_frozen）・引数の検査（check_enum）・String を凍らせて入れるところ
#   （push_member）を外した。find_member・remove_member は eql? で比べる枝だけを残した
# - initialize(enum) の「enum の要素を順に add する」は、同じことをする merge(enum) に移した
#   （意味論は initialize の中で自分のメソッドを呼ぶ形を扱わない）。ArySet.new(xs) は ArySet.new.merge(xs) と書く
# - 和・積・差は、もとが演算子の別名（alias union |、alias intersection &、alias difference -）で書いているので、
#   別名のほうの名前で定義した（意味論はユーザーのクラスの演算子のメソッドを扱わない）
# 仕様: lean/SpinelSem/Specs/ArySet.lean（要素が重複しないこと、include? が所属の判定であること、
# 和・積・差の所属の法則。要素は Integer・String・Symbol・nil・true・false を混ぜてよい）
class ArySet
  def initialize
    @data = []
  end

  def merge(enum)
    enum.to_a.each { |x| add(x) }
    self
  end

  def find_member(x)
    @data.any? { |e| e.eql?(x) }
  end

  def remove_member(x)
    @data.delete_if { |e| e.eql?(x) }
  end

  def add(x)
    @data.push(x) unless include?(x)
    self
  end

  def delete(x)
    remove_member(x)
    self
  end

  def include?(x)
    find_member(x)
  end

  def size
    @data.size
  end

  def to_a
    @data.dup
  end

  def intersection(other)
    r = ArySet.new
    other.to_a.each { |x| r.add(x) if include?(x) }
    r
  end

  def union(other)
    r = ArySet.new.merge(@data)
    other.to_a.each { |x| r.add(x) }
    r
  end

  def difference(other)
    r = ArySet.new.merge(@data)
    other.to_a.each { |x| r.delete(x) }
    r
  end
end

a = ArySet.new.merge([3, 1, 4, 1, 5])
b = ArySet.new.merge([5, 9, 2, 6, 5, 3])
p a.to_a
p a.size
p a.include?(4)
p a.include?(2)
p a.union(b).to_a
p a.intersection(b).to_a
p a.difference(b).to_a
a.add(9).add(3)
p a.to_a
a.delete(1)
p a.to_a
s = ArySet.new.merge(["b", "a", "b", :a, nil, true, false, nil])
t = ArySet.new.merge([:a, "c", false, 1])
p s.to_a
p s.include?("a")
p s.include?(:b)
p s.union(t).to_a
p s.intersection(t).to_a
p s.difference(t).to_a
