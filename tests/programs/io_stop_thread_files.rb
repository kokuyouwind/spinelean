# すぐに待つスレッドの中で読み書きするファイル
File.write("io_stop_threads.tmp", "a\nbb\nc\n")
f = File.open("io_stop_threads.tmp")
t = Thread.new { f.gets }
p t.value
Thread.new { p f.gets }.join
p f.gets, f.eof?
f.close
p 5.instance_eval { self + 1 }
File.delete("io_stop_threads.tmp")
