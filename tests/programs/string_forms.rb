# String のメソッドの、書き換えて読む形（docs/decisions/2026-12-25-string-forms.md）

# 分けてつないだ文字列を、後で書き換える
def slug(title)
  s = title.split(nil).map { |w| w.downcase }.join("-")
  s << "."
  s.delete_suffix!(".")
  s
end

# 初めの空白までを名前、残りを値にする
def command(line)
  name, rest = line.split(" ", 2)
  name << ":"
  [name, rest]
end

def checksum(text)
  text.each_byte.with_index(1).sum { |b, i| b * i } % 256
end

def paragraphs(text)
  text.lines("", chomp: true).map { |x| x.split("\n").join(" ") }
end

# シェルの引用符で囲む
def quoted(word)
  "'" + word.gsub("'", "'\\\\''") + "'"
end

# split と文字列の sub は `$~` を変えるが、`$1` はブロックごとに決まる
def camel(name)
  words = name.sub("__", "_").split(/_|-/)
  words[0] + words.drop(1).map { |w| w.gsub(/\A(.)/) { $1.upcase } }.join
end

def tagged(a, b)
  s = a + b
  s << "!"
  t = s[0, 2]
  t.upcase!
  [s, t, a]
end

p slug("  Hello  Big World "), slug("")
p command("add  one two"), command("  quit now")
p checksum("abc"), checksum("")
p paragraphs("a\nb\n\n\nc\n"), paragraphs("")
puts quoted("it's"), quoted("ok")
p camel("read__line-count"), camel("x")
p tagged("ab", "cd")

names = %w[a b].map { |x| x + "1" }
names.each { |x| x << "?" }
p names, "%03d" % 7

t = +"a.b.c"
p t.sub!(".") { |m| "<#{m}>" }, t.gsub!("z") { "?" }, t
p "héy".each_codepoint.to_a, "héy".each_byte.size, "a b ".split(" ", -1)
"ab".each_byte.with_index { |b, i| puts "#{i}: #{b}" }
"x\n\ny".each_line("") { |l| p l }
