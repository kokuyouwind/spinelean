# `respond_to_missing?` と `==` の両方を定義したクラスを、組み込みの値の右に置いて比べる
# （docs/decisions/2026-12-27-answered-equality.md）。to_ary・to_str・to_hash に答えるクラスでは、`[1] == x` が x の `==` を呼ぶ。
# その形は読まない（make implicit-method-check の answer が確かめる）。ここでは、答えないクラスの `==` が呼ばれないことを見る
class Tag
  def initialize(name)
    @name = name
  end

  def respond_to_missing?(name, all = false)
    name == :label
  end

  def ==(other)
    puts "Tag#=="
    other.is_a?(Array)
  end
end

tag = Tag.new("a")
puts [1] == tag
puts [1] != tag
puts "a" == tag
puts({ 1 => 2 } == tag)
puts tag == [1]
puts tag != "a"
puts [[1]] == [tag]
