# to_enum(:m)・enum_for(:m) のいろいろな形（docs/decisions/2026-12-24-to-enum.md）
class Tree
  include Enumerable

  def initialize(value, kids = [])
    @value = value
    @kids = kids
  end

  def each(&block)
    return enum_for(:each) unless block

    block.call(@value)
    @kids.each { |kid| kid.each(&block) }
    self
  end
end

tree = Tree.new(1, [Tree.new(2, [Tree.new(5)]), Tree.new(3)])
p tree.each.to_a, tree.each.with_index(1).to_a
p tree.map { |v| v + 1 }, tree.sort, tree.include?(5)
p tree.each.select { |v| v.odd? }, tree.each.first(2)

# 引数・キーワード引数・__method__・値を2つずつ渡すもの
class Grid
  def initialize(rows)
    @rows = rows
  end

  def each_cell(skip = nil)
    return to_enum(__method__, skip) unless block_given?

    @rows.each { |row| row.each { |v| yield v unless v == skip } }
  end

  def scaled(by:)
    return to_enum(:scaled, by: by) unless block_given?

    each_cell { |v| yield v * by }
  end

  def each_with_place
    return enum_for(:each_with_place) unless block_given?

    @rows.each_with_index { |row, i| yield row.sum, i }
  end
end

grid = Grid.new([[1, 2], [3, 4]])
p grid.each_cell.to_a, grid.each_cell(3).to_a
p grid.scaled(by: 10).to_a, grid.scaled(by: 2).map { |v| v + 1 }
grid.each_with_place.each { |sum, i| puts "#{i}: #{sum}" }
r = grid.each_cell.each { |v| break v * 100 if v > 2 }
p r

# トップレベルのメソッドと、組み込みの値
def powers(base, limit)
  return to_enum(:powers, base, limit) unless block_given?

  v = 1
  while v <= limit
    yield v
    v *= base
  end
end

p powers(2, 100).to_a
p powers(3, 100).each_slice(2).to_a
p [4, 5, 6].to_enum(:each_with_index).to_a
p [4, 5, 6].to_enum.with_index(1).to_a
p "abc".enum_for(:each_char).map { |c| c * 2 }
