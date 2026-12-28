#!/usr/bin/env ruby
# frozen_string_literal: true

# 読む側（harness/ast*.rb・source_rewrite*.rb・library_sources/）の変更で、読み方が変わったプログラムだけを動かして比べる
# （make check-pr の changed-programs。docs/decisions/2026-12-25-check-pr.md）。
#
#   $CRUBY harness/changed_programs.rb [--base REF] [-j N] [--list FILE] [FILE.rb ...]
#
# 1. tests/programs と Spinel のテスト（$SPINEL の2つ上の test/）を、基準のコミット（既定は origin/main との分かれ目）の harness/ と
#    いまの harness/ の両方で読む。書き換えの段は前の段の出力を読むので、変えたファイルの名前からは、どのプログラムに響くかを決められない
#    書き換えた文面も比べる。読めないものや、書き換えないまま読めるものの文面の誤りは、読み方が変わってから値の誤りになる
# 2. AST が変わったものを CRuby と意味論（CRuby モード）で動かして比べる。前は食い違っていなかったのに食い違うものがあれば失敗にする。
#    前からある違いの一覧（harness/known_differences.tsv）にあるものは、名前と理由を知らせるだけにする。
#    一致していたものが読めなくなった・対象外で止まるようになったときは、名前を知らせるだけにする（読まない側に倒す直しは正しいことがある）
# 3. 2 のものと、AST は同じか読めないままで、書き換えた文面が変わったものを harness/source_rewrite_check.rb に渡し、書き換えの前後が CRuby で同じに動くかを確かめる
#
# 読む側のファイルが変わっていなければ、何もしない。ファイルを渡すと、それだけを調べる。--list FILE で、変わったものの名前と前後の結果を書き出す。

require "rbconfig"
# 入れ子の深いテストの AST は、スレッドの既定のスタックに収まらない（harness/coverage.rb と同じ）
unless ENV["RUBY_THREAD_VM_STACK_SIZE"]
  exec({ "RUBY_THREAD_VM_STACK_SIZE" => "33554432", "RUBY_THREAD_MACHINE_STACK_SIZE" => "67108864" }, RbConfig.ruby, __FILE__, *ARGV)
end
require "digest"
require "etc"
require "fileutils"
require "json"
require "open3"
require "optparse"
require "pathname"
require_relative "pr_checks"
require_relative "known_differences"
ENV["LC_ALL"] = "C.UTF-8"
Encoding.default_external = Encoding::UTF_8

module ChangedPrograms
  ROOT = File.expand_path("..", __dir__)
  BUILD = File.join(ROOT, "build", "changed-programs")
  CACHES = [File.join(ROOT, ".cache", "readings"), ENV.fetch("SPINELEAN_SHARED_READINGS", "/mnt/project-files/readings")].freeze
  KEPT = 60
  UNREAD = "unread"
  RESULTS = { same: "一致", different: "不一致", out: "対象外", unread: "読めない", skipped: "比べられない" }.freeze

  module_function

  def git(*args)
    out, err, st = Open3.capture3("git", *args, chdir: ROOT, binmode: true)
    abort "changed-programs: git #{args.join(" ")} が失敗した\n#{err}" unless st.success?
    out
  end

  def base(ref) = git("merge-base", ref, "HEAD").strip

  def programs
    spinel = ENV.fetch("SPINEL") { abort "changed-programs: SPINEL が未設定" }
    dirs = [File.join(ROOT, "tests/programs"), File.join(File.dirname(File.dirname(spinel)), "test")]
    FileUtils.mkdir_p(File.dirname(CACHES.first))
    dirs.flat_map do |dir|
      Dir[File.join(dir, "*.rb")].sort.tap { abort "changed-programs: #{dir} にプログラムがない" if _1.empty? }
    end
  end

  # items を jobs 個のプロセスで分けて block に渡し、結果を items の順に返す。重いものが片寄らないように、手の空いたプロセスが次の番号を取る
  def in_processes(items, jobs)
    todo, feed = IO.pipe(binmode: true)
    pipes = Array.new(jobs) do
      r, w = IO.pipe(binmode: true)
      fork do
        r.close
        feed.close
        done = []
        while (i = todo.sysread(4).unpack1("N") rescue nil) # EOFError: 番号が尽きた
          done << [i, yield(items[i])]
        end
        w.write(Marshal.dump(done))
        w.close
        exit!(0)
      end
      w.close
      r
    end
    todo.close
    items.each_index { |i| feed.syswrite([i].pack("N")) }
    feed.close
    found = pipes.map { |r| Thread.new { r.read } }.flat_map do |t|
      abort "changed-programs: 途中で落ちたプロセスがある" if t.value.empty?
      Marshal.load(t.value)
    end
    Process.waitall
    found.sort_by(&:first).map(&:last)
  end

  # 古い基準の読む側には RequiredFiles がない
  def source(path) = defined?(RequiredFiles) ? RequiredFiles.read(path) : File.read(path)

  # 読む側のコード dir（harness/ の形のディレクトリ）で path を読む。読めなければ nil。例外で落ちたら、その説明の文字列。
  # name は起動するときのファイル名（`__FILE__` を表示するプログラムでは、CRuby に渡す名前とそろえる）
  def read(path, name = File.basename(path))
    SpinelAst.program(source(path), name)
  rescue SpinelAst::Unsupported
    nil
  rescue StandardError, SystemStackError => e
    "#{e.class}: #{e.message.lines.first}"
  end

  # 書き換えた文面を表す文字列
  def text(path)
    Digest::SHA256.hexdigest(SourceRewrite.apply(source(path)).b)
  rescue StandardError, SystemStackError
    "-"
  end

  # 別のプロセスで dir の読む側を使い、files のそれぞれの「AST のハッシュ（読めなければ UNREAD）:書き換えた文面のハッシュ」を返す
  def digests(dir, files, jobs)
    out, st = Open3.capture2(RbConfig.ruby, __FILE__, "--digests", dir, jobs.to_s, stdin_data: files.join("\n"), binmode: true)
    abort "changed-programs: #{dir} で読めなかった" unless st.success?
    out.split("\n")
  end

  def print_digests(dir, jobs)
    require File.join(dir, "ast")
    puts in_processes($stdin.read.split("\n"), jobs) { |f|
      ast = read(f)
      "#{ast ? Digest::SHA256.hexdigest(ast.is_a?(String) ? ast : JSON.generate(ast, max_nesting: 0)) : UNREAD}:#{text(f)}"
    }
  end

  # dir の読む側で files を読み、CRuby の結果と比べて RESULTS のどれかを返す
  def print_results(dir, jobs)
    # 意味論は、どちらの読む側にもいまのビルドを使う
    ENV["SPINELEAN_SEM"] ||= File.join(ROOT, "lean/.lake/build/bin/spinel-sem")
    require File.join(dir, "runners")
    puts in_processes($stdin.read.split("\n"), jobs) { result(_1) }
  end

  def results(dir, files, jobs)
    out, st = Open3.capture2(RbConfig.ruby, __FILE__, "--results", dir, jobs.to_s, stdin_data: files.join("\n"), binmode: true)
    abort "changed-programs: #{dir} の読み方で動かせなかった" unless st.success?
    out.split("\n").map(&:to_sym)
  end

  def result(path)
    ast = read(path, path)
    return :unread if ast.nil?
    return :different if ast.is_a?(String)

    args, stdin = %w[args stdin].map { |k| File.exist?("#{path}.#{k}") ? File.read("#{path}.#{k}") : "" }
    # 環境変数を空にするのは、ENV を使うものだけ（空だとロケールも決まらず、CRuby の inspect の結果が変わる）
    files = defined?(RequiredFiles) ? RequiredFiles.files(path) : [path]
    texts = files.map { File.binread(_1) }
    env = {} if texts.any? { _1.match?(/\bENV\b/n) }
    input = ProgramInput.new(args: args.split, stdin:, env:, zone: env.nil? && texts.any? { _1.match?(/\bTime\b/n) } ? 0 : nil)
    # 乱数・時計・番地を使うものは、2つの列で動かす。片方だけ対象外で止まっても、もう片方の出力も比べる
    sems = [SpinelAst.with_input(ast, input), SpinelAst.other_draws(ast, input)].compact.map { run_lean(JSON.generate(_1, max_nesting: 0), "cruby", timeout: 60) }.uniq(&:to_h)
    cut = sems.reject! { %w[Timeout LeanOutOfFuel].include?(_1.exc) }
    return :skipped if sems.empty? || sems.count { _1.exc != "LeanOutOfModel" } > 1

    # 時刻や乱数を使うものは CRuby でも毎回変わる
    want, again = Array.new(2) { run_cruby(path, input:, timeout: 30) }
    return :skipped if want.exc == "Timeout" || want.to_h != again.to_h
    kinds = sems.map do |sem|
      next want.stdout.b.start_with?(sem.stdout.b) ? :out : :different if sem.exc == "LeanOutOfModel"

      [want.stdout.b, want.status, want.exc] == [sem.stdout.b, sem.status, sem.exc] ? :same : :different
    end
    # 片方の列が最後まで動かなければ、残りが同じでも一致とは言えない
    found = %i[different out same].find { kinds.include?(_1) }
    cut && found == :same ? :skipped : found
  end

  # digests と同じ答え。読む側の中身・CRuby の版・プログラムの名前と中身が同じなら結果も同じなので、前に読んだものは、手元（.cache/）と、
  # あれば共有の置き場所から使う。どの PR の基準も main のどこかなので、ほかの PR が読んだものが使える
  def readings(dir, files, jobs)
    key = reader_key(dir)
    stores = CACHES.select { File.directory?(File.dirname(_1)) }
    known = stores.reduce({}) { |found, store| found.merge(kept(File.join(store, key))) }
    require_relative "required_files"
    # require_relative で読み込むファイルの場所と中身も、読み方を決める
    names = keys(files)
    left = files.zip(names).reject { |_, name| known.key?(name) }
    unless left.empty?
      read = left.map(&:last).zip(digests(dir, left.map(&:first), jobs))
      # 読んでいる間に中身が変わったものは、鍵と結果が違う版になりうる
      abort "changed-programs: 読んでいる間にプログラムが変わった" unless keys(left.map(&:first)) == left.map(&:last)
      known.merge!(read.to_h)
      stores.each { |store| keep(store, key, known) }
    end
    puts "changed-programs: #{files.size} 本のうち #{left.size} 本を読んだ（残りは前に読んだもの）"
    known.values_at(*names)
  end

  # 名前と、読み込むファイルも含めた中身を表す鍵
  def keys(files)
    files.map do |f|
      others = RequiredFiles.files(f).drop(1)
      top = File.dirname(File.realpath(f))
      # 同じファイルを読み込んでいても、読み込む場所が違えば、つなげた文面が違う
      whole = others.empty? ? [] : [RequiredFiles.read(f).b]
      Digest::SHA256.hexdigest([File.basename(f), File.binread(f), *whole, *others.flat_map { [Pathname(_1).relative_path_from(top).to_s, File.binread(_1)] }].join("\0"))
    end
  end

  # dir の ast.rb が読み込むファイル（library_sources/ は、書き換えが文面として読む）の中身と、CRuby の版。"all texts" は、どのプログラムも文面を残す形の印
  def reader_key(dir)
    files = ["ast.rb"]
    files.each { |f| files.concat(File.read(File.join(dir, f)).scan(/^\s*require_relative "([\w\/]+)"/).flatten.map { "#{_1}.rb" } - files) }
    files |= Dir.children(File.join(dir, "library_sources")).map { "library_sources/#{_1}" }
    Digest::SHA256.hexdigest([RUBY_DESCRIPTION, "all texts", *files.sort.flat_map { |f| [f, File.binread(File.join(dir, f))] }].join("\0"))
  end

  # 残してある読み方（プログラムの名前と中身のハッシュ → AST のハッシュ）。使ったものは、消す順の後ろに回す
  def kept(file)
    return {} unless File.exist?(file)

    FileUtils.touch(file)
    File.readlines(file, chomp: true).to_h(&:split)
  rescue SystemCallError
    {}
  end

  # 並行する書き込みとぶつからないように、別の名前で書いてから替える。使い回せないだけなので、失敗しても続ける
  def keep(dir, key, known)
    FileUtils.mkdir_p(dir)
    Dir.glob(File.join(dir, "*")).sort_by { File.mtime(_1) }[0...-KEPT]&.each { File.delete(_1) }
    tmp = File.join(dir, "#{key}.#{Process.pid}")
    File.write(tmp, known.map { |name, digest| "#{name} #{digest}\n" }.join)
    File.rename(tmp, File.join(dir, key))
  rescue SystemCallError => e
    warn "changed-programs: #{dir} に残せない（#{e.message}）"
  end

  # 基準のコミットの harness/ を build/ に取り出す
  def base_harness(commit)
    dir = File.join(BUILD, commit)
    return File.join(dir, "harness") if File.exist?(File.join(dir, "harness/ast.rb"))

    FileUtils.rm_rf(BUILD)
    FileUtils.mkdir_p(dir)
    Open3.capture2("tar", "-x", "-C", dir, stdin_data: git("archive", commit, "harness"), binmode: true)
    File.join(dir, "harness")
  end

  def compare(ref:, jobs:, list:, files:)
    commit = base(ref)
    touched = git("diff", "--name-only", commit, "--", "harness").split("\n") + git("ls-files", "--others", "--exclude-standard", "harness").split("\n")
    return puts("changed-programs: 読む側は変わっていない") if touched.grep(PrChecks::READER).empty?

    files = programs if files.empty?
    require_relative "required_files"
    versions = files.zip(keys(files)).to_h
    old, new = [base_harness(commit), __dir__].map { readings(_1, files, jobs) }
    abort "changed-programs: 読んだ数が合わない" unless [old, new].all? { _1.size == files.size }

    texts, changed = files.each_index.reject { old[_1] == new[_1] }.partition { |i| old[i].split(":")[0] == new[i].split(":")[0] }.map { |is| is.map { files[_1] } }
    puts "changed-programs: #{files.size} 本のうち、読み方が変わったもの #{changed.size} 本、書き換えた文面だけが変わったもの #{texts.size} 本"
    return if changed.empty? && texts.empty?

    before, after = [base_harness(commit), __dir__].map { results(_1, changed, jobs) }
    abort "changed-programs: 動かしている間にプログラムが変わった" unless keys(changed) == versions.values_at(*changed)
    rows = changed.zip(before, after)
    File.write(list, rows.map { |f, b, a| "#{f}\t#{RESULTS[b]}\t#{RESULTS[a]}\n" }.join) if list
    rows.map { |_, b, a| "#{RESULTS[b]} → #{RESULTS[a]}" }.tally.sort.each { |k, n| puts "  #{k}: #{n} 本" }
    rows.each { |f, b, a| puts "  一致しなくなった（#{RESULTS[a]}）: #{f}" if b == :same && %i[out unread].include?(a) }
    known, bad = rows.filter_map { |f, b, a| f if a == :different && b != :different }.partition { KnownDifferences[_1] }
    known.each { puts "  一覧にある違い（#{KnownDifferences[_1].reason}）: #{_1}" }
    puts bad.map { "  食い違う: #{_1}" }
    rewritten = system(RbConfig.ruby, File.join(__dir__, "source_rewrite_check.rb"), "-j", jobs.to_s, *changed, *texts)
    exit 1 unless bad.empty? && rewritten
    puts "changed-programs: ok"
  end
end

if $PROGRAM_NAME == __FILE__
  case ARGV
  in ["--digests", dir, jobs] then ChangedPrograms.print_digests(dir, Integer(jobs))
  in ["--results", dir, jobs] then ChangedPrograms.print_results(dir, Integer(jobs))
  else
    opts = { ref: "origin/main", jobs: Etc.nprocessors, list: nil, files: [] }
    OptionParser.new do |o|
      o.on("--base REF") { opts[:ref] = _1 }
      o.on("-j N", Integer) { opts[:jobs] = _1 }
      o.on("--list FILE") { opts[:list] = _1 }
    end.parse!
    opts[:files] = ARGV.map { File.expand_path(_1) }
    ChangedPrograms.compare(**opts)
  end
end
