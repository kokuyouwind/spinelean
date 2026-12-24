# main が $stop を書き換えるまで回り続けるスレッド
$stop = false
ready = Queue.new
t = Thread.new do
  n = 0
  loop do
    n += 1
    ready << true if n == 1
    break if $stop
    Thread.pass
  end
  n > 0
end
ready.pop
$stop = true
p t.value
