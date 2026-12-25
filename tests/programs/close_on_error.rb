# ブロックの途中で例外になっても、ファイルは閉じられ、それまでに書いた分は残る（docs/decisions/2026-12-25-program-files.md）
# 仕様の証明: lean/SpinelSem/Specs/CloseOnError.lean
def write_log(path, fails)
  log = nil
  begin
    File.open(path, "w") do |f|
      log = f
      f.write("start\n")
      raise "stopped" if fails
      f.write("done\n")
    end
  rescue RuntimeError
  end
  [log.closed?, File.read(path)]
end

path = "/tmp/close_on_error_#{Process.pid}.log"
p write_log(path, false)
p write_log(path, true)
File.delete(path)
