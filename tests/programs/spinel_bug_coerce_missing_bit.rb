# spinel-bug: reports/2026-12-24-coerce-missing-bit.md
# `1 & m` の coerce が返した左辺が `&` を持たないとき、CRuby は TypeError、Spinel は NoMethodError
class Money
  def coerce(other) = [Money.new, self]
end

begin
  1 & Money.new
rescue TypeError, NoMethodError => e
  puts "#{e.class}: #{e.message}"
end
