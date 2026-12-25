# spinel-bug: reports/2026-12-25-file-lineno-limit.md
# 長さの上限で行の途中までしか読まなかったときは、行番号が進まない。
# 消えた名前への File.lutime は ENOENT になる。
path = "file_limited_lines_#{Process.pid}.txt"
File.write(path, "ab\ncd\n\né")
f = File.open(path)
8.times { p f.gets("\n", 2), f.lineno }
f.rewind
f.each_line(3) { |x| p x, f.lineno }
f.rewind
p f.gets(nil, 99).size, f.lineno
f.close
File.delete(path)
begin
  File.lutime(Time.at(1), Time.at(2), path)
rescue Errno::ENOENT => e
  p e.class
end
