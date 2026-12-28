#!/usr/bin/env ruby
# frozen_string_literal: true

# 手元で make check-pr（差分に当たる検査）が通ったことをコミットに記録する（docs/decisions/2026-12-23-local-ci.md・2026-12-25-check-pr.md）。
#
#   ruby harness/local_ci.rb          # make local-ci: make check-pr を流し、通ったら記録のコミットを足す
#   ruby harness/local_ci.rb verify   # HEAD が記録のコミットで、いまの中身について書かれているか（GitHub Actions が PR で呼ぶ）
#
# 記録は、ファイルを変えない空のコミットで、メッセージの末尾に `Local-CI: <ツリーのハッシュ> <要約>` を持つ。ツリーのハッシュは
# ファイル全体の中身で決まるので、記録のあとに何か1つでも変えると合わなくなる。

require "fileutils"
require "open3"
require "rbconfig"

module LocalCI
  ALL_OK = "make check-pr: all ok"
  # 検査を減らしたり、別の意味論を使わせたり、出力の最後の行を変えたり（MAKELEVEL）する環境変数。make check-pr には渡さない
  DROPPED_ENV = %w[MAKELEVEL MAKEFLAGS MFLAGS MAKEOVERRIDES GNUMAKEFLAGS LEAN_DEP SPINELEAN_SEM].to_h { |k| [k, nil] }.freeze

  module_function

  def capture(*cmd)
    out, err, st = Open3.capture3(*cmd)
    abort "local-ci: #{cmd.join(" ")} が失敗した\n#{err}" unless st.success?
    out.strip
  end

  # 検査の対象: コミットとツリーのハッシュ、コミットしていない変更
  def state = { commit: capture("git", "rev-parse", "HEAD"), tree: capture("git", "rev-parse", "HEAD^{tree}"),
                dirty: capture("git", "status", "--porcelain", "--untracked-files=all") }

  # HEAD の記録（[ツリーのハッシュ, 要約]）。なければ nil
  def record
    capture("git", "log", "-1", "--format=%(trailers:key=Local-CI,valueonly)")[/\A\h{40} .+/]&.split(" ", 2)
  end

  def recorded?(tree) = record&.first == tree

  # CRuby と Spinel が .github/workflows/check.yml で固定した版か
  def tools
    pins = File.read(".github/workflows/check.yml", encoding: "UTF-8")
    ruby = pins[/CRUBY_VERSION: "([^"]+)"/, 1] or abort "local-ci: check.yml に CRUBY_VERSION がない"
    rev = pins[/SPINEL_REV: "(\h{40})"/, 1] or abort "local-ci: check.yml に SPINEL_REV がない"
    abort "local-ci: CRuby #{ruby} で流す（いまは #{RUBY_VERSION}。CRUBY を確かめる）" unless RUBY_VERSION == ruby
    spinel = capture(ENV.fetch("SPINEL") { abort "local-ci: SPINEL が未設定" }, "--version")
    abort "local-ci: Spinel #{rev[0, 10]} で流す（いまは #{spinel}）" unless spinel.include?("(#{rev[0, 10]})")
    "CRuby #{ruby}, Spinel #{rev[0, 10]}"
  end

  # make check-pr を流す。出力は画面とログに出す。通ったかどうかを返す
  def check(log)
    last = nil
    File.open(log, "w") do |f|
      Open3.popen2e(DROPPED_ENV, "make", "check-pr", "CRUBY=#{RbConfig.ruby}") do |stdin, out, th|
        stdin.close
        out.each_line do |line|
          $stdout.write(line)
          f.write(line)
          last = line.chomp
        end
        return th.value.success? && last == ALL_OK
      end
    end
  end

  def run
    before = state
    abort "local-ci: コミットしていない変更がある。コミットしてから流す\n#{before[:dirty]}" unless before[:dirty].empty?
    return puts("local-ci: この中身では通っている。流し直さない") if recorded?(before[:tree])

    versions = tools
    FileUtils.mkdir_p("build/local-ci")
    log = "build/local-ci/#{before[:tree]}.log"
    start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    ok = check(log)
    minutes = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - start) / 60).ceil
    abort "local-ci: make check-pr が通らない（ログは #{log}）" unless ok
    abort "local-ci: 流している間に HEAD かファイルが変わったので、記録しない" unless state == before

    capture("git", "commit", "--allow-empty", "-m", "Record a passing make check-pr",
            "-m", "Local-CI: #{before[:tree]} #{ALL_OK} in #{minutes} min (#{versions})")
    puts "local-ci: 記録のコミット #{capture("git", "rev-parse", "--short", "HEAD")} を足した。push すると PR の local-ci が通る。" \
         "マージの直前に ruby harness/merge_ready.rb <PR の番号> を流す"
  end

  def verify
    tree = capture("git", "rev-parse", "HEAD^{tree}")
    return puts("local-ci: #{tree} #{record.last}") if recorded?(tree)

    abort "local-ci: このコミットには検査が通った記録がない。手元で make local-ci を流して push する" \
          "#{"（記録は別の中身 #{record.first} のもの）" if record}"
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  case ARGV
  in [] then LocalCI.run
  in ["verify"] then LocalCI.verify
  end
end
