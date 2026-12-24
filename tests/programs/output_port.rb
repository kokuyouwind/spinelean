# 標準出力を値として渡す・差し替える（docs/decisions/2026-12-24-standard-streams.md）
class Tee
  def initialize(port) = (@port = port; @log = [])
  def log = @log
  def write(*xs)
    @log << xs.size
    xs.each { |x| @port.write(x) }
  end
end

def report(io, total)
  io.puts "total", [total, [nil]]
  io << "done" << "\n"
  io.write("a", 1)
end

p report($stdout, 3), $stdout, $stdout.is_a?(IO)
p report($stderr, 4)
$stderr.puts "not in the output"
warn "nor this"

tee = Tee.new(STDOUT)
$stdout = tee
puts "x", 2
print "y", "\n"
5.display
putc "\n"
$stdout = STDOUT
p tee.log, "a\n".chomp($/)
