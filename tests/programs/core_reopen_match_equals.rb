# `==` を定義し直した MatchData に届く `!=`・`===`・case
# docs/decisions/2026-12-28-core-reopen-rest.md
class MatchData
  def ==(other) = other == 1 || other == self[0]
end

m = "abc".match(/b/)
other = "abc".match(/c/)
p m == 1, m != 1, m == "b", m != "c"
p m === 1, m === "b", m === 2
p m == other, other != m

[1, "b", "c", 2.0].each do |x|
  case x
  when m then puts "match"
  when 2 then puts "two"
  else puts "none"
  end
end
