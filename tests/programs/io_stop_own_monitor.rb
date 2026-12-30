# Thread の下に作る Monitor は、組み込みの Monitor とは別のクラス
require "monitor"
class Thread::Monitor
  def enter = "own"
end
p Thread::Monitor.new.enter, Monitor.new.synchronize { 4 }
