# Object にメソッドを足したファイルの中のファイルと、名前の終わりを調べる一時フォルダのパス（docs/decisions/2026-12-30-block-and-file-stops.md）

require "tmpdir"

class Object
  def me = self
  def tag = "t#{1 + 1}"
  def pair(x) = [x, x * 2]
end

Dir.mktmpdir do |d|
  n = File.join(d, "a.txt")
  File.write(n, "ab\ncd\n")
  File.open(n) do |f|
    p f.tag, f.me.class, f.pair(2), f.me.gets
  end
  p n.end_with?("a.txt"), 5.tag
end
