# StringScanner（docs/decisions/2026-12-23-library-rewrite.md）
require "strscan"

s = StringScanner.new("x1 = 42 + y")
tokens = []
until s.eos?
  if s.skip(/\s+/)
    next
  elsif (t = s.scan(/[0-9]+/))
    tokens << [:int, t.to_i]
  elsif (t = s.scan(/[a-z][a-z0-9]*/))
    tokens << [:name, t]
  else
    tokens << [:op, s.getch]
  end
end
p tokens

s = StringScanner.new("key: value; rest")
p s.check(/([a-z]+): /), s.pos
p s.scan(/([a-z]+): /), s[1], s.matched, s.pos
p s.scan_until(/;/) == "value;", s.pos, s.charpos
p s.scan(/z/), s.matched
puts s.rest, s.rest_size
s.reset
p s.exist?(/;/), s.match?(/key/), s.peek(3)
s.terminate
p s.eos?, s.getch
