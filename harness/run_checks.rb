# frozen_string_literal: true

# make check の検査を同時に流す（docs/decisions/2026-12-25-check-under-ten.md）。
#
#   $CRUBY harness/run_checks.rb 検査の名前...
#
# 前に流したときに長くかかったものから始める。短いものを先に流すと、最後に長い1本だけが残り、CPU が空く。
# 時間がわからない検査（足したばかりのもの）は最初に流す。1つでも失敗したら、残りも流したうえで終了ステータス 1 で終わる。

require "digest"
require "etc"
require "fileutils"
require "open3"

module RunChecks
  # 目標の時間（秒）。超えたら、失敗にはせずに、長い検査の名前と一緒に知らせる
  BUDGET = 540
  # 検査ごとの時間の記録。共有フォルダがあれば、ほかの環境で測ったものも使う
  TIMES = [ENV.fetch("SPINELEAN_CHECK_TIMES", "/mnt/project-files/check-times/latest.tsv"), File.expand_path("../.cache/check-times.tsv", __dir__)].freeze
  # 前提として別の検査を流す検査。前提のほうを別に流すと、同じ場所に2つ同時に書く
  INCLUDES = { "gem-check" => ["project-check"] }.freeze

  # 結果が、検査のプログラムと、ここに書いたファイルと、CRuby だけで決まる検査。どれも前に通ったときと同じなら流さない（WARM=0 では流す）
  FIXED = {
    "unicode-norm-tables" => %w[harness/unicode_norm_tables.rb lean/SpinelSem/UnicodeNormData.lean tests/utf8_probes/norm_all.txt],
    "unicode-tables" => %w[harness/unicode_tables.rb lean/SpinelSem/UnicodeData.lean tests/utf8_probes/case_all.txt]
  }.freeze

  module_function

  # 検査 name が通ったときの印のファイル。FIXED になければ nil
  def passed_marks(name)
    return unless (files = FIXED[name])

    texts = files.map { File.binread(File.expand_path("../#{_1}", __dir__)) }
    key = Digest::SHA256.hexdigest([RUBY_DESCRIPTION, *texts].map { Digest::SHA256.digest(_1) }.join)
    TIMES.map { File.join(File.dirname(_1), "passed", "#{name}-#{key}") }
  end

  def passed?(name) = ENV["WARM"] != "0" && passed_marks(name).to_a.any? { File.exist?(_1) }

  def mark_passed(name)
    passed_marks(name).to_a.each do |file|
      next unless file.start_with?(File.dirname(TIMES.last)) || Dir.exist?(File.dirname(file, 2))

      FileUtils.mkdir_p(File.dirname(file))
      FileUtils.touch(file)
    rescue SystemCallError
      nil
    end
  end

  def times
    file = TIMES.find { File.file?(_1) }
    return {} unless file

    File.readlines(file, chomp: true).to_h do |line|
      name, seconds = line.split("\t")
      [name, seconds.to_f]
    end
  end

  def save(found)
    text = found.sort.map { |name, seconds| "#{name}\t#{seconds.round(1)}\n" }.join
    TIMES.each do |file|
      FileUtils.mkdir_p(File.dirname(file)) if file == TIMES.last
      next unless Dir.exist?(File.dirname(file))

      File.write("#{file}.new", text)
      File.rename("#{file}.new", file)
    rescue SystemCallError
      nil
    end
  end

  def now = Process.clock_gettime(Process::CLOCK_MONOTONIC)

  def run(names, jobs)
    known = times
    names -= INCLUDES.values_at(*names).compact.flatten
    same, names = names.partition { passed?(_1) }
    puts "run-checks: 前に通ったときと入力が同じなので流さない: #{same.join(" ")}" if same.any?
    queue = Queue.new
    names.sort_by { |name| -known.fetch(name, Float::INFINITY) }.each { queue << _1 }
    queue.close
    lock = Mutex.new
    took = {}
    failed = []
    start = now
    workers = Array.new(jobs) do
      Thread.new do
        while (name = queue.pop)
          began = now
          out, status = Open3.capture2e("make", "--no-print-directory", "LEAN_DEP=", name)
          lock.synchronize do
            took[name] = now - began
            status.success? ? mark_passed(name) : failed << name
            puts out, "#{name}: #{took[name].round}秒#{"、失敗" unless status.success?}"
            $stdout.flush
          end
        end
      end
    end
    workers.each(&:join)
    [took, failed, now - start, known]
  end
end

if $PROGRAM_NAME == __FILE__
  # make から呼ばれたときの、並列の数などの引き継ぎを切る
  %w[MAKEFLAGS MFLAGS MAKELEVEL].each { ENV[_1] = nil }
  jobs = Integer(ENV.fetch("CHECK_JOBS", (Etc.nprocessors + 1).to_s))
  abort "run-checks: CHECK_JOBS は1以上にする（いまは #{jobs}）" unless jobs.positive?
  took, failed, total, known = RunChecks.run(ARGV.uniq, jobs)
  slow = took.max_by(5) { _2 }.map { |name, seconds| "#{name} #{seconds.round}秒" }.join("、")
  puts "run-checks: #{took.size} 個を #{total.round} 秒で流した。長いもの: #{slow}"
  puts "run-checks: 目標の #{RunChecks::BUDGET} 秒を超えた。長い検査を短くするか分ける" if total > RunChecks::BUDGET
  abort "run-checks: 失敗: #{failed.sort.join(" ")}" unless failed.empty?
  RunChecks.save(known.merge(took))
end
