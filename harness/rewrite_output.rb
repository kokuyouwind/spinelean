# frozen_string_literal: true

# 書き換えの前後を比べるランダムな差分テスト（これを require_relative する *_check.rb）が、プログラムを動かす手続き

require "etc"

# 別のプロセスで動かした stdout と、最後まで動いたか
def output(source) = ProgramServer.use { _1.output(module_values(source)) }

# モジュール M の値 `M__sr_v`（harness/source_rewrite_module_values.rb）は、CRuby では M そのもの
def module_values(text)
  code = text.b
  names = code.scan(/\bmodule\s+([A-Z]\w*)/n).flatten.uniq
  names.empty? ? text : code.gsub(/\b(#{Regexp.union(names)})__sr_v\b/n) { $1 }.force_encoding(text.encoding)
end

# プログラムを動かすための、何も読み込んでいない小さい Ruby。検査のプロセスは大きく、プログラムごとに fork するとメモリの写しに
# 時間がかかるので、小さいプロセスを1つ起動しておいて、そこから fork する（docs/decisions/2026-12-26-faster-large-programs.md）
class ProgramServer
  @lock = Mutex.new
  @idle = []

  # 空いているものを1つ借りる（スレッドで並べる検査では、スレッドの数だけ起動する）。fork した子は、親のものを使わない
  def self.use
    server = @lock.synchronize do
      @idle.clear unless @pid == $$
      @pid = $$
      @idle.pop
    end || new
    yield(server).tap { @lock.synchronize { @idle << server } }
  end

  # 小さい Ruby の側。長さの行と文面を受け取り、終了ステータスと長さの行と stdout を返す。親が終わると入力が閉じるので終わる
  def self.serve(input, answers)
    while (size = input.gets)
      out, status = run(input.read(size.to_i).force_encoding(Encoding::UTF_8)) { [input, answers].each(&:close) }
      answers.write("#{status.inspect} #{out.bytesize}\n", out)
      answers.flush
    end
  end

  def self.run(source)
    r, w = IO.pipe
    pid = fork do
      yield
      r.close
      $stdout.reopen(w)
      $stderr.reopen(File::NULL)
      Process.setrlimit(Process::RLIMIT_CPU, 5)
      # ast.rb が読む、組み込みのモジュールの値の名前（source_rewrite_module_values.rb）
      [Comparable, Enumerable, Kernel, Module].each { |m| Object.const_set("#{m}__sr_v", m) }
      TOPLEVEL_BINDING.eval("def __sr_out_of_model(*) = ($stdout.flush; exit!(3))\ndef __sr_marshal_leaf(x) = Marshal.dump(x)\ndef __sr_marshal_unleaf(x) = Marshal.load(x)\ndef __sr_env = ($__sr_env ||= ENV.to_h)\nclass Numeric; def __sr_kw_step(*kw, &b) = step(**kw.each_slice(2).to_h, &b); end\n#{source}")
      $stdout.flush
      exit!(0)
    rescue Exception # rubocop:disable Lint/RescueException
      exit!(1)
    end
    w.close
    out = r.read.b
    Process.wait(pid)
    [out, $?.exitstatus]
  end

  def initialize
    from_us, @to = IO.pipe
    @from, to_us = IO.pipe
    [@to, @from].each(&:binmode)
    main = "require #{__FILE__.dump}; Encoding.default_external = #{Encoding.default_external.name.dump}; ProgramServer.serve(IO.for_fd(3, \"rb\"), IO.for_fd(4, \"wb\"))"
    # 子の子にして、検査が Process.waitall で自分の子を待つときに、これを待たないようにする
    Process.wait(fork { spawn(RbConfig.ruby, "-e", main, 3 => from_us, 4 => to_us, in: File::NULL, out: File::NULL) && exit!(0) })
    [from_us, to_us].each(&:close)
  end

  def output(source)
    @to.write("#{source.bytesize}\n", source)
    @to.flush
    status, size = @from.gets.split
    [@from.read(size.to_i).b, status == "nil" ? nil : status.to_i]
  end
end

# items の1つずつに block を動かした結果の並び。読む側（harness/ast.rb）は Ruby で書いてあるので、スレッドではなくプロセスで分ける
def in_processes(items, jobs = Etc.nprocessors)
  pipes = Array.new(jobs) do |k|
    r, w = IO.pipe
    pid = fork do
      r.close
      w.binmode.write(Marshal.dump((k...items.size).step(jobs).map { |i| [i, yield(items[i])] }))
      w.close
      exit!(0)
    end
    w.close
    [r.binmode, pid]
  end
  parts = pipes.map do |r, pid|
    text = r.read
    Process.wait(pid)
    abort "比べている途中でプロセスが止まりました" unless $?.success?
    Marshal.load(text)
  end
  parts.flatten(1).sort_by(&:first).map(&:last)
end

# プログラム sources を、書き換えの前と後の CRuby と、意味論で動かして比べる。結果を表示し、違いがあれば終了ステータス 1 で終わる
def compare_rewrites(title, sources, note)
  found = in_processes(sources) { |x| compare_rewrite(x) }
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
  return [:different, "#{source}--- 書き換えた後\n#{text}\nCRuby: #{want.dup.force_encoding("UTF-8")} (#{status})\n書き換えた後: #{after.dup.force_encoding("UTF-8")} (#{ended})"] unless (after == want && ended == status) || (ended == 3 && want.start_with?(after))

  begin
    ast = SpinelAst.program(source, "rewrite")
  rescue SpinelAst::Unsupported
    return [:unread, nil]
  end
  got = run_lean(JSON.generate(ast, max_nesting: false), "cruby", timeout: 30)
  return [:stopped, nil] if got.exc == "LeanOutOfModel" && want.start_with?(got.stdout.b)

  got.stdout.b == want && (got.status == 0) == (status == 0) ? [:same, nil] : [:different, "#{source}\nCRuby: #{want.inspect} (#{status})\n意味論: #{got.stdout.inspect} #{got.exc}"]
end
