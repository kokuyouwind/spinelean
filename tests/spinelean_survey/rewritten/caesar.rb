# tests/spinelean_survey/caesar.rb を check の案どおりに書き換えたもの（段階34: each_char → chars.each、String の << → s = s + t）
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
  s.chars.each { |ch| out = out + shift_char(ch, n) }
  out
end

puts caesar("hello, world", 3)
