# frozen_string_literal: true

# 外のリポジトリで使うときの bin/spinelean（init・add・gen・specs・verify。docs/decisions/2026-12-14-external-project.md）の確認。
# make check の project-check から呼ぶ。build/project-check/ の下に使い捨てのプロジェクトを作るだけで、リポジトリのファイルは書き換えない。
#
# 1. init --path でプロジェクトを作り（Lake の依存はこの作業コピーの lean/）、add で生成物と定理のひな形ができて Lean が通ること
# 2. verify --no-run が通ること（生成物の一致・Specs・lake build・公理の検査）
# 3. Ruby のファイルを書き換えると gen --check が落ち、gen で作り直すと通ること
# 4. Specs に sorry を入れると specs が落ちること

Encoding.default_external = Encoding::UTF_8
require "open3"
require "fileutils"

ROOT = File.expand_path("..", __dir__)
CRUBY = ENV.fetch("CRUBY")
SPINELEAN = File.join(ROOT, "bin", "spinelean")
DIR = File.join(ROOT, "build", "project-check")

def run(*args)
  Open3.capture2e(CRUBY, SPINELEAN, *args, chdir: DIR)
end

def check(cond, msg, detail = nil)
  return if cond

  warn "project_check: #{msg}"
  warn detail if detail
  exit 1
end

FileUtils.rm_rf(DIR)
FileUtils.mkdir_p(File.join(DIR, "lib"))
FileUtils.cp(File.join(ROOT, "tests", "spinelean_project", "clamp.rb"), File.join(DIR, "lib", "clamp.rb"))

out, st = run("init", "--path", File.join(ROOT, "lean"))
check(st.success? && File.file?(File.join(DIR, "spinelean.txt")), "init が通りません", out)
out, st = run("add", "lib/clamp.rb", "Clamp")
check(st.success?, "add が通りません", out)
check(File.file?(File.join(DIR, "Proofs", "Gen", "Clamp.lean")) && File.file?(File.join(DIR, "Proofs", "Specs", "Clamp.lean")),
      "生成物と定理のファイルができていません", out)

out, st = run("verify", "--no-run")
check(st.success?, "verify --no-run が通りません", out.lines.last(30).join)

File.write(File.join(DIR, "lib", "clamp.rb"), File.read(File.join(DIR, "lib", "clamp.rb")).sub("hi\n  else", "hi + 1\n  else"))
out, st = run("gen", "--check")
check(!st.success? && out.include?("STALE"), "Ruby を書き換えたのに gen --check が通ります", out)
out, st = run("gen")
check(st.success?, "gen が通りません", out)
out, st = run("gen", "--check")
check(st.success?, "gen のあとの gen --check が通りません", out)

spec = File.join(DIR, "Proofs", "Specs", "Clamp.lean")
File.write(spec, File.read(spec).sub(/^end SpinelSem\.Specs\.Clamp/, "theorem bogus : 1 = 2 := sorry\n\nend SpinelSem.Specs.Clamp"))
out, st = run("specs")
check(!st.success? && out.include?("sorry"), "sorry を入れたのに specs が通ります", out)

puts "project_check: ok"
