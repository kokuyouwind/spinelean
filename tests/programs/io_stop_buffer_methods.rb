# IO::Buffer に足したメソッド
class IO::Buffer
  def twice = size * 2
  def ask(o) = o.hidden
  protected def hidden = 3
end
b = IO::Buffer.new(4)
p b.twice, b.ask(b), b.empty?
begin
  b.hidden
rescue NoMethodError => e
  p e.class
end
p b.respond_to?(:hidden), IO::Buffer.method_defined?(:hidden)
