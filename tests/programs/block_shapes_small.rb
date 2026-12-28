# ブロックと引数の小さな形（docs/decisions/2026-12-29-block-shapes.md）
xs = [3, 1, 2]
p xs.map!.with_index(1) { |x, i| x * i }, xs
xs.map!.with_index { |x, i| i == 1 ? xs[0] : x + 1 }
p xs, xs.reject!.each { |x| x > 5 }, xs

begin
  5.tap(1) { |x| x }
rescue ArgumentError => e
  puts e.message
end

module Shop
  class Till
    def self.name_of(n) = "till #{n}"
  end
end
p Shop::Till.class_eval { name_of(1) }
p Shop::Till.class_exec(2) { |n| next name_of(n) if n > 1; :none }

pick = ->(extra) { next 1, size: 2, **extra }
p pick.call({}), pick.call({ color: 3 })

buffer = +"A"
p [66].pack("C", **{ buffer: buffer }), buffer
begin
  [1].pack("C", buf: buffer)
rescue ArgumentError => e
  puts e.message
end

p proc { |_a, _a| _a }.call(1, 2), proc { |_x, _x| 1 }.parameters, lambda { _1 }.parameters
def code_of(text, found = (text =~ /-(\d+)/), number = $1) = [found, number]
p code_of("a-12"), code_of("none"), code_of("b-3", 0)

# 呼ぶところがどれもブロックを渡さない `&b` と `...`
class Mail
  def self.send_to(name, &style) = deliver(name, &style)
  def self.deliver(name, &style) = style ? style.call(name) : "to #{name}"
end
p Mail.send_to("a")
def forward(...) = receive(...)
def receive(*list, **options) = [list, options]
p forward(1, 2), forward(1, size: 3), forward
