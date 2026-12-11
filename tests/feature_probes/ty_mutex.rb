m = Mutex.new
m.synchronize { puts 1 }
