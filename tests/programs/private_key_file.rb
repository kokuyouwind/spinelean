# input: {}
# input: {"args": ["save"], "clock": [0]}
# input: {"args": ["save"], "clock": [18]}
# どんな umask で起動しても、鍵のファイルはほかの人に見えない（docs/decisions/2026-12-25-file-stat.md）
# 仕様の証明: lean/SpinelSem/Specs/PrivateKeyFile.lean
require "tmpdir"

def save_key(path, key)
  File.write(path, key, perm: 0600)
  File.stat(path).mode & 077
end

if ARGV.empty?
  puts "usage: private_key_file save"
else
  Dir.mktmpdir do |dir|
    open_bits = save_key(File.join(dir, "id"), "secret")
    puts open_bits == 0 ? "private" : "open to others"
  end
end
