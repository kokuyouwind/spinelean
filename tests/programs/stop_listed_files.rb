# 一時フォルダの中のファイルの名前を、ブロックの最後の文で表示する（docs/decisions/2026-12-30-block-and-file-stops.md）

require "tmpdir"

Dir.mktmpdir do |d|
  Dir.mkdir(File.join(d, "sub"))
  File.write(File.join(d, "sub", "b.rb"), "x")
  File.write(File.join(d, "a.rb"), "yy")
  p Dir.glob("**/*.rb", base: d).sort
end
