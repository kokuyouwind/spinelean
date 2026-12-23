# String#encoding（docs/decisions/2026-12-23-string-encoding.md）: CRuby と Spinel が同じ encoding を答える作り方。
# US-ASCII になるもの（CRuby だけ）は string_encoding_us_ascii.rb
require "stringio"

class Note
  attr_reader :text

  def initialize(text)
    @text = text
  end

  def report
    @text.encoding.name
  end
end

def enc(s) = s.encoding

s = "abc"
p s.encoding
puts s.encoding
puts "enc: #{s.encoding}"
p s.encoding == Encoding::UTF_8, s.encoding == Encoding::BINARY
p Encoding::UTF_8, Encoding::US_ASCII, Encoding::ASCII_8BIT
p s.upcase.encoding, s[0].encoding, (s + "é").encoding, (s * 0).encoding
# UTF-8 の文字列に数の文字列をつないでも、式展開しても UTF-8
n = 12
p ("n = " + n.to_s).encoding, "#{n}".encoding, "n = #{n}".encoding, format("%03d", n).encoding
b = +""
b << n.to_s
b << "!"
p b, b.encoding
# メソッドの引数・インスタンス変数・配列・Hash を通しても追える
puts enc("x"), enc(b), Note.new("memo").report, Note.new(s).text.encoding
%w[a b].each { |w| puts w.encoding }
h = { "k" => "v" }
puts h["k"].encoding, h.keys.first.encoding
# 作り方が ASCII-8BIT のもの
puts String.new.encoding, "abc".b.encoding, "abc".dup.force_encoding(Encoding::BINARY).encoding
puts "abc".b.force_encoding(Encoding::UTF_8).encoding
# 値を使うところが数の文字列を調べるだけなら、ほかの文字列は追える
puts n.to_s.length, [1, 2].map(&:to_s).join("-")

io = StringIO.new(+"hello\n")
p io.external_encoding
p io.gets.encoding
