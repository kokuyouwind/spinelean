# 例外を捕まえるファイルで、入れ子のクラスを持つライブラリ（Errno）を読めるか
# （下のコメントの名前は書き換えが入れる名前の形だが、コメントの中なので書き換えをやめない: Files__sr）
require "tmpdir"

Dir.mktmpdir do |top|
  p((begin; Dir.children(File.join(top, "none")); rescue SystemCallError => e; e.class; end))
  File.write(File.join(top, "a"), "x\n")
  p Dir.children(top)
end
