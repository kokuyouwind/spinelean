# frozen_string_literal: true

# 書き換えの前後を比べるランダムな差分テスト（core_class_check.rb・super_check.rb・splat_check.rb・helper_check.rb・builtin_keyword_check.rb・proc_check.rb・generator_check.rb・method_table_check.rb・own_new_check.rb・visibility_check.rb）が、プログラムを動かす手続き

# 別のプロセスで動かした stdout と、最後まで動いたか
def output(source)
  r, w = IO.pipe
  pid = fork do
    r.close
    $stdout.reopen(w)
    $stderr.reopen(File::NULL)
    Process.setrlimit(Process::RLIMIT_CPU, 5)
    TOPLEVEL_BINDING.eval("def __sr_out_of_model(*) = ($stdout.flush; exit!(3))\n#{source}")
    $stdout.flush
    exit!(0)
  rescue Exception # rubocop:disable Lint/RescueException
    exit!(1)
  end
  w.close
  out = r.read
  Process.wait(pid)
  [out, $?.exitstatus]
end
