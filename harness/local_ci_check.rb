#!/usr/bin/env ruby
# frozen_string_literal: true

# harness/local_ci.rb の検査。使い捨ての git リポジトリで、にせの make・Spinel を使って流し、
# 通った中身にだけ記録がつくことを確かめる（docs/decisions/2026-12-23-local-ci.md）。

require "fileutils"
require "open3"
require "rbconfig"
require "tmpdir"

REV = "a" * 40

def sh(*cmd) = system(*cmd, out: File::NULL, exception: true)

def fake(path, body)
  File.write(path, "#!/bin/sh\n#{body}\n")
  File.chmod(0o755, path)
end

# make: 渡してはいけない環境変数があれば失敗し、なければ環境変数 FAKE_MAKE の中身を実行する
def setup(dir)
  repo = File.join(dir, "repo")
  bin = File.join(dir, "bin")
  FileUtils.mkdir_p([File.join(repo, "harness"), File.join(repo, ".github/workflows"), bin])
  FileUtils.cp(File.join(__dir__, "local_ci.rb"), File.join(repo, "harness"))
  File.write(File.join(repo, ".github/workflows/check.yml"), "CRUBY_VERSION: \"#{RUBY_VERSION}\"\nSPINEL_REV: \"#{REV}\"\n")
  File.write(File.join(repo, ".gitignore"), "/build/\n")
  fake(File.join(bin, "make"), "echo run >> #{dir}/runs\n[ -z \"$LEAN_DEP$MAKELEVEL$MAKEFLAGS$SPINELEAN_SEM\" ] || exit 9\neval \"$FAKE_MAKE\"")
  fake(File.join(bin, "spinel"), "echo \"spinel 1 (${FAKE_SPINEL:-#{REV[0, 10]}})\"")
  Dir.chdir(repo) do
    sh("git", "init", "-q")
    sh("git", "config", "user.name", "t")
    sh("git", "config", "user.email", "t@example.com")
    sh("git", "add", "-A")
    sh("git", "commit", "-qm", "a")
  end
  repo
end

OK = "echo 'make check-pr: all ok'"

# ブロックに local-ci を流す関数を渡し、終わったあとの HEAD で verify が通るか（recorded）と、make check-pr を流した回数を確かめる
def scenario(name, recorded:, runs:)
  Dir.mktmpdir do |dir|
    repo = setup(dir)
    env = { "PATH" => "#{dir}/bin:#{ENV.fetch("PATH")}", "SPINEL" => "#{dir}/bin/spinel", "LEAN_DEP" => "x", "MAKEFLAGS" => "k",
            "MAKELEVEL" => "1", "SPINELEAN_SEM" => "x" }
    local_ci = lambda do |*args, **extra|
      Open3.capture2e(env.merge(extra.transform_keys(&:to_s)), RbConfig.ruby, "harness/local_ci.rb", *args, chdir: repo)
    end
    log = Dir.chdir(repo) { yield local_ci }
    out, st = local_ci.("verify")
    count = File.exist?("#{dir}/runs") ? File.readlines("#{dir}/runs").size : 0
    abort "FAIL #{name}（make check-pr は #{count} 回）\n#{log}\n#{out}" unless st.success? == recorded && count == runs
    puts "ok   #{name}"
  end
end

def commit(file)
  File.write(file, "")
  sh("git", "add", "-A")
  sh("git", "commit", "-qm", file)
end

scenario("通ったら記録する", recorded: true, runs: 1) { |c| c.(FAKE_MAKE: OK) }
scenario("記録があれば流し直さない", recorded: true, runs: 1) { |c| [c.(FAKE_MAKE: OK), c.(FAKE_MAKE: "exit 1")] }
scenario("落ちたら記録しない", recorded: false, runs: 1) { |c| c.(FAKE_MAKE: "#{OK}; exit 2") }
scenario("終了コード 0 でも要約行がなければ記録しない", recorded: false, runs: 1) { |c| c.(FAKE_MAKE: "echo hi") }
scenario("コミットしていないファイルがあれば流さない", recorded: false, runs: 0) do |c|
  File.write("new.txt", "")
  c.(FAKE_MAKE: OK)
end
scenario("流している間にファイルが変われば記録しない", recorded: false, runs: 1) { |c| c.(FAKE_MAKE: "echo >> .gitignore; #{OK}") }
scenario("流している間にコミットが進めば記録しない", recorded: false, runs: 1) do |c|
  c.(FAKE_MAKE: "git commit -q --allow-empty -m b; #{OK}")
end
scenario("固定した版の Spinel でなければ流さない", recorded: false, runs: 0) { |c| c.(FAKE_MAKE: OK, FAKE_SPINEL: "b" * 10) }
scenario("記録のあとに中身が変われば、記録は効かない", recorded: false, runs: 1) { |c| [c.(FAKE_MAKE: OK), commit("new.txt")] }
scenario("記録のあとに中身が変わっても、流し直せば記録する", recorded: true, runs: 2) do |c|
  [c.(FAKE_MAKE: OK), commit("new.txt"), c.(FAKE_MAKE: OK)]
end
scenario("古い記録を新しいコミットに写しても効かない", recorded: false, runs: 1) do |c|
  c.(FAKE_MAKE: OK)
  message = Open3.capture2("git", "log", "-1", "--format=%B").first
  commit("new.txt")
  sh("git", "commit", "-q", "--amend", "-m", message)
end
puts "local-ci-check: ok"
