# 例外を捕まえるファイルで、入れ子のクラスを持つライブラリ（Errno）を読めるか
require "tmpdir"

Dir.mktmpdir do |top|
  p((begin; Dir.children(File.join(top, "none")); rescue SystemCallError => e; e.class; end))
  File.write(File.join(top, "a"), "x\n")
  p Dir.children(top)
end
