# 凍結したオブジェクトの class・equal?・ブロックつきの sort（docs/decisions/2026-12-22-freeze.md、2026-12-22-class-values.md）
x = [3, 1, 2].freeze
p x.class, x.equal?(x.freeze), x.equal?(x.dup), x.dup.frozen?
p x.sort { |a, b| b <=> a }
begin
  x.sort! { |a, b| a <=> b }
rescue => e
  p e.class, e.class == FrozenError, e.is_a?(RuntimeError)
end
s = (+"q").freeze
t = +"q"
p s.equal?(s), s.to_s.equal?(s), s.equal?(t), s == t, s.equal?(+"r")
p (+s).frozen?, (+s).equal?(s)
puts s.encoding.to_s, (+"é").freeze.encoding.to_s
h = { "k" => 1 }.freeze
p h.equal?(h.freeze), h.class, h.equal?({ "k" => 1 })
