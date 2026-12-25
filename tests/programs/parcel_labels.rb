# 組み込みと同じ名前の send・class を定義したクラスと、ブロックの引数に分かれる to_ary（docs/decisions/2026-12-25-own-names.md）。
# 仕様は lean/SpinelSem/Specs/ParcelLabels.lean
class Label
  def initialize(kind, text)
    @kind = kind
    @text = text
  end

  def class = @kind
  def send(to) = { to: to, text: @text }
  def to_s(open = "<") = "#{open}#{@text}"
end

class Crate
  def initialize(name, count)
    @name = name
    @count = count
  end

  def to_ary = [@name, @count]
end

def kind_of(kind, text) = Label.new(kind, text).class
def recipient(text, to) = Label.new(:post, text).send(to)[:to]
def carried(text, to) = Label.new(:post, text).send(to)[:text]
def counts(a, b) = [Crate.new("pens", a), Crate.new("cups", b)].map { |_name, count| count }
def first_count(a, b) = counts(a, b).first
def last_count(a, b) = counts(a, b).last

p kind_of(:air, "books"), recipient("books", "Osaka"), carried("books", "Osaka"), first_count(3, 4), last_count(3, 4)
puts Label.new(:air, "books"), Label.new(:air, "books").to_s("[")
