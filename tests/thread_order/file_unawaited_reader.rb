# 待つ前に、作った側も同じファイルから読む
File.write("file_unawaited_reader.tmp", "a\nb\n")
f = File.open("file_unawaited_reader.tmp")
t = Thread.new { f.gets }
p f.gets
t.join
f.close
File.delete("file_unawaited_reader.tmp")
