# `Object.new` のクラスを値として使う（docs/decisions/2026-12-24-respond-to.md）
def kind(x) = x.class

plain = Object.new
items = [plain, 1, "s", nil]
p items.map(&:class), items.map { |x| kind(x) == Object }
puts "#{plain.class} #{kind(plain).name}"
p plain.instance_of?(Object), 1.instance_of?(Object), items.include?(plain), { kind(plain) => 1 }
begin
  1 + plain
rescue TypeError => e
  puts e.message
end
p((Integer(plain) rescue $!.message))

class Runner
  def initialize(&body) = @body = body
  def run(o) = o.instance_exec(&@body)
  def kinds = [1].map { self.class }
end
p Runner.new { self.class }.run(plain), plain.instance_eval { self.class }, Runner.new { 0 }.kinds
