# 標準入力を、1文字・バイト数・区切り・段落・上限で読む（docs/decisions/2026-12-24-stdin-pieces.md）
# input: {}
# input: {"stdin": "key: あい\nsize=3;b=2;\n\n\nabcdefg\nxyz\n12,34,56"}
# input: {"stdin": "k:v\n\n\n\n1;2\n"}
# input: {"stdin": "あ:いう;えお\n漢字\n\nかな,カナ,\n"}
class Tokens
  def initialize
    @seen = 0
  end

  # 区切りまで読んで、書き換える
  def field(sep)
    s = $stdin.gets(sep)
    return "(end)" if s.nil?

    @seen += 1
    s.chomp!(sep)
    s << "/#{@seen}"
    s
  end

  def seen = @seen
end

t = Tokens.new
puts t.field(":")
puts t.field(";")
p $stdin.getc
p STDIN.gets("", chomp: true)
p $stdin.eof?
p $stdin.gets(4)
begin
  print STDIN.readchar, "|"
  puts $stdin.readline("e", chomp: true)
rescue EOFError => e
  puts "#{e.class}: #{e.message}"
end
$stdin.each_char do |c|
  break if c == "\n"
  print c.upcase, "."
end
puts
$stdin.each_line(",", chomp: true) { |f| puts "<#{f}>" }
p $stdin.gets(nil), $stdin.getc, t.seen
