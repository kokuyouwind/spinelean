# `:a.to_s` の後の `+` は、もとの String に影響しない（docs/decisions/2026-12-27-object-identity.md）
class Tag
  def self.string = +"tag"
end

name = :abc
s = name.to_s
t = +s
t += "!"
p s, t, +name.id2name, name
p Tag.string.equal?(Tag.string)

begin
  begin
    raise "first"
  rescue RuntimeError
    raise TypeError, "second"
  end
rescue TypeError => e
  copy = e.exception("copy")
  p copy.equal?(e), copy.message, copy.cause
end
