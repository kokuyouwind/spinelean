# `$~` を書くメソッドと `$1` を一緒に使う（docs/decisions/2026-12-24-last-match.md）
SIZES = [/(\d+)px/, /(\d+)em/]

def field(line, key)
  "seed" =~ /s(.)/
  value = line[key]
  [value, $1]
end
p field("w=10px", /=(\d+)/)
p field("w=10px", /h/)
p field("w=10px", 0), field([7, 8], 1), field({ "w" => 3 }, "w")

def kind(word)
  found = case word
          when "none" then :none
          when *SIZES then [:size, $1]
          when /^#(.)/, Integer then [:color, $1]
          end
  [found, $~ && $~[0]]
end
p kind("12px"), kind("3em"), kind("#f00"), kind(5), kind("none"), kind("?")

def cut(text)
  p text.partition(/-(.)/), $1
  p text.rpartition(/-(.)/), $1
  p text.start_with?(/(b)/), $~
  p text.start_with?(/z/, /a(.)/), $1
  p text.byteindex(/c/), $~.pre_match
  rest = text.dup
  p rest.slice!(/b(-)/), $1, rest
  p text.gsub(/[bc]/).with_index(1) { |m, i| "#{i}#{$~[0]}" }, $~[0]
end
cut("ab-c-d")
p "ab-c".match(/(z)/) { |m| m[1] }, $~
p "ab-c".match(/-(c)/) { |m| m[1] }, $1
