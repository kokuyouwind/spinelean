# `Regexp.new`・`Regexp.escape`・`Regexp.union`・`Regexp.last_match` と、式展開のある正規表現（docs/decisions/2026-12-24-module-body.md）
WORD = Regexp.new("[a-z]+")
p WORD, "12 ab cd".scan(WORD), WORD.source
p Regexp.new("ab", Regexp::IGNORECASE).match?("xAB"), Regexp.new("a.b", Regexp::MULTILINE | Regexp::IGNORECASE)
p Regexp.new("A b", "ix"), Regexp.new("a", true), Regexp.compile("q+")

def field(text, name)
  text =~ /#{name}=(\d+)/ ? Regexp.last_match(1).to_i : nil
end
p field("w=3 h=14", "h"), field("w=3", "h")

def count(text, sep)
  text.split(Regexp.new(Regexp.escape(sep))).size
end
p count("a.b.c", "."), count("a||b", "||")

p Regexp.escape("a.b c\n[x]-#"), Regexp.escape(:ab)
keys = %w[a.b c]
r = Regexp.union(*keys)
p r, "xa.b".match?(r), "axb".match?(r), Regexp.union("x|y", "z"), Regexp.union(keys)

def split_at(text)
  return nil unless text =~ /(?<l>\w+)-(?<r>\w+)/
  m = Regexp.last_match
  [Regexp.last_match(0), Regexp.last_match(:l), m[:r], m.pre_match]
end
p split_at("go ab-cd"), split_at("none")

case "v12"
when Regexp.new("^v(\\d+)$") then puts "version"
end
p "a1b22".gsub(Regexp.new("\\d+"), "#")
