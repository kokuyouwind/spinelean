# 凍結したオブジェクトへの書き込みと Object.new が、同じファイルにある形。FrozenError の文を読まなければ、どちらも読める
class Guarded
  def memo
    @z ||= nil
  end
end

class Label
  def inspect = "label"

  def rename(name)
    @name = name
  end
end

other = Object.new
p other.is_a?(Guarded)
frozen = Guarded.new.freeze
begin
  frozen.memo
  p :written
rescue FrozenError => e
  p e.class
end
label = Label.new.freeze
p label
begin
  label.rename("x")
rescue FrozenError
  puts "frozen"
end
