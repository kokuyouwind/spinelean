# frozen_string_literal: true

# 書き換えの前後を比べるランダムな差分テスト（これを require_relative する *_check.rb）が、プログラムを動かす手続き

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

# プログラム sources を、書き換えの前と後の CRuby と、意味論で動かして比べる。結果を表示し、違いがあれば終了ステータス 1 で終わる
def compare_rewrites(title, sources, note)
  queue = Queue.new
  sources.each { queue << _1 }
  queue.close
  found = Queue.new
  Array.new(Etc.nprocessors) { Thread.new { while (s = queue.pop) do found << compare_rewrite(s) end } }.each(&:join)
  found = Array.new(found.size) { found.pop }
  tally = found.map(&:first).tally
  tally.default = 0
  puts "#{title}: #{sources.size} 本: 一致 #{tally[:same]}、意味論の対象外 #{tally[:stopped]}、読めない #{tally[:unread]}、違い #{tally[:different]}（#{note}）"
  failures = found.filter_map(&:last)
  puts failures.min_by(&:size) if failures.any?
  abort "#{title}: 一致したものが少なすぎます" if tally[:same] < sources.size / 5
  exit 1 if failures.any?
end

def compare_rewrite(source)
  want, status = output(source)
  text = SourceRewrite.apply(source)
  after, ended = text == source ? [want, status] : output(text)
  return [:different, "#{source}--- 書き換えた後\n#{text}\nCRuby: #{want} (#{status})\n書き換えた後: #{after} (#{ended})"] unless (after == want && ended == status) || (ended == 3 && want.start_with?(after))

  begin
    ast = SpinelAst.program(source, "rewrite")
  rescue SpinelAst::Unsupported
    return [:unread, nil]
  end
  got = run_lean(JSON.generate(ast, max_nesting: false), "cruby", timeout: 30)
  return [:stopped, nil] if got.exc == "LeanOutOfModel" && want.start_with?(got.stdout.b)

  got.stdout.b == want && (got.status == 0) == (status == 0) ? [:same, nil] : [:different, "#{source}\nCRuby: #{want.inspect} (#{status})\n意味論: #{got.stdout.inspect} #{got.exc}"]
end
