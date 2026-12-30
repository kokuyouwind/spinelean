# Dir.chdir にそのまま渡すブロック
require "tmpdir"
def inside(dir, &block) = Dir.chdir(dir, &block)
root = File.join(Dir.tmpdir, "io_stop_dir_#{Process.pid}")
Dir.mkdir(root)
p(inside(root) { |d| [d == root, File.basename(d) == File.basename(root)] })
Dir.rmdir(root)
