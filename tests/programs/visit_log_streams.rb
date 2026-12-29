# 同じ記録を標準出力とファイルに書く。前に動かしたときのファイルは、先に片づける
# （docs/decisions/2026-12-29-file-streams.md）
path = "visit_log_streams.txt"
File.delete(path) if File.exist?(path)

def report(io, names)
  io.puts "visits: #{names.size}"
  names.each { |n| io.puts "- #{n}" }
  io.puts
end

log = File.open(path, File::WRONLY | File::CREAT | File::EXCL)
[$stdout, log].each { |io| report(io, %w[miku rin]) }
[$stdout, log].each { |io| report(io, %w[len]) }
log.close

# 空行で区切った段落を読む
File.open(path) do |f|
  while (part = f.gets("", chomp: true))
    p part
  end
end
p File.readlines(path, chomp: true).size
File.delete(path) if File.exist?(path)
p File.exist?(path), File.basename("a/b.txt", ".txt"), File::PATH_SEPARATOR
