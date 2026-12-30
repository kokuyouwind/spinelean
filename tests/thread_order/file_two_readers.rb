# 2つのスレッドが同じファイルから読む。どちらが先に読むかで値が変わる
File.write("file_two_readers.tmp", "a\nb\n")
f = File.open("file_two_readers.tmp")
a = Thread.new { f.gets }
b = Thread.new { f.gets }
p a.value, b.value
f.close
File.delete("file_two_readers.tmp")
