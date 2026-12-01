def shift_char(ch, n)
  code = ch.ord
  if code >= 97 && code <= 122
    ((code - 97 + n) % 26 + 97).chr
  else
    ch
  end
end

def caesar(s, n)
  out = ""
  s.each_char { |ch| out << shift_char(ch, n) }
  out
end

puts caesar("hello, world", 3)
