# 作る側・中継・使う側の3つを、Queue でつなぐ（docs/decisions/2026-12-24-thread-queue.md）
# 仕様の証明: lean/SpinelSem/Specs/ThreadRelay.lean
def relay(a, b)
  source = Queue.new
  sink = Queue.new
  out = []
  middle = Thread.new do
    while (x = source.pop)
      sink << [x, :seen]
    end
    sink.close
  end
  last = Thread.new do
    while (y = sink.pop)
      out << y[0]
    end
    :done
  end
  source << a << b
  source.close
  middle.join
  done = last.value
  out << done
  out
end

p relay(1, 2)
p relay("a", 2.5)
