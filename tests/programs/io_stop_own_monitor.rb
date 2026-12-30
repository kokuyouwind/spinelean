# Thread の下に作る Monitor は、組み込みの Monitor とは別のクラス
class Thread::Monitor
  def enter = "own"
end
p Thread::Monitor.new.enter, Mutex.new.synchronize { 4 }
