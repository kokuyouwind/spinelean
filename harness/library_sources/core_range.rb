# `class R < Range` の親の代わりに使うクラス（docs/decisions/2026-12-24-core-bases.md）。中に本物の Range を1つ持つ。
# 使うメソッドだけを CoreBasePass（harness/source_rewrite_core_bases.rb）がファイルの先頭に入れる。1行に1つの文だけを書く。
class Range__sr_base
  include Enumerable
  def initialize(first, last, open = false)
    @__sr_range = open ? (first...last) : (first..last)
    nil
  end
  def __sr_range = @__sr_range
  def begin = @__sr_range.begin
  def end = @__sr_range.end
  def exclude_end? = @__sr_range.exclude_end?
  def each
    __sr_out_of_model("each without a block on a subclass of Range") unless block_given?
    @__sr_range.each { |v| yield v }
    self
  end
  def reverse_each
    __sr_out_of_model("reverse_each without a block on a subclass of Range") unless block_given?
    @__sr_range.reverse_each { |v| yield v }
    self
  end
  def to_a = @__sr_range.to_a
  def entries = @__sr_range.to_a
  def size = @__sr_range.size
  def count(*n, &b) = n.empty? && b.nil? ? @__sr_range.count : __sr_out_of_model("Range#count of a value or with a block on a subclass")
  def first(*n) = @__sr_range.first(*n)
  def last(*n) = @__sr_range.last(*n)
  def min(*n, &b) = b.nil? ? @__sr_range.min(*n) : __sr_out_of_model("min with a block on a subclass of Range")
  def max(*n, &b) = b.nil? ? @__sr_range.max(*n) : __sr_out_of_model("max with a block on a subclass of Range")
  def minmax(&b) = b.nil? ? @__sr_range.minmax : __sr_out_of_model("minmax with a block on a subclass of Range")
  def include?(v) = @__sr_range.include?(v)
  def member?(v) = @__sr_range.include?(v)
  def cover?(v) = @__sr_range.cover?(v.is_a?(Range__sr_base) ? v.__sr_range : v)
  def to_s = @__sr_range.to_s
  def inspect = @__sr_range.inspect
  def ==(v) = v.is_a?(Range__sr_base) ? @__sr_range == v.__sr_range : @__sr_range == v
  def eql?(v) = v.is_a?(Range__sr_base) ? @__sr_range.eql?(v.__sr_range) : @__sr_range.eql?(v)
  def hash = @__sr_range.hash
end
