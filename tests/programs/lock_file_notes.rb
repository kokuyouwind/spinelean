# 標準出力を変数に入れた後で File を開き直し、ファイルとディレクトリの問い合わせを取り違えないかを見る
out = $stdout
out.puts "start"

class File
  def note = "note from #{path}"
end

lock = "lock_file_notes.txt"
File.write(lock, "abcdef\n")
File.delete(lock) if Dir.exist?(lock)
out.puts File.exist?(lock)
File.open(lock, "rb") do |f|
  out.puts f.note
  out.puts f.gets(3)
end
File.delete(lock) if File.exist?(lock)
out.puts File.exist?(lock)
