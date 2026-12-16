# frozen_string_literal: true

# spinelean の gem の確認（make check の gem-check。docs/decisions/2026-12-16-gem.md）。build/gem/ の下だけに書く。
#
# 1. 確認用の gem を作り（harness/gem_build.rb --dev）、build/gem/home に入れる
# 2. 入れた gem の spinelean で harness/project_check.rb を流す（init・add・verify・gen・specs。gem に足りないファイルがあればここで落ちる）
# 3. --version が gem の版と REVISION を出す
# 4. lake-manifest.json の rev が REVISION と違うと、プロジェクトのコマンドが止まる

Encoding.default_external = Encoding::UTF_8
require "open3"
require "fileutils"
require "json"
require_relative "../lib/spinelean/version"

ROOT = File.expand_path("..", __dir__)
CRUBY = ENV.fetch("CRUBY")
OUT = File.join(ROOT, "build", "gem")
HOME = File.join(OUT, "home")

def check(cond, msg, detail = nil)
  return if cond

  warn "gem_check: #{msg}"
  warn detail if detail
  exit 1
end

out, st = Open3.capture2e(CRUBY, File.join(ROOT, "harness", "gem_build.rb"), "--dev")
check(st.success?, "gem を作れません", out)
gem = out.lines.last.strip
rev, = Open3.capture2("git", "-C", ROOT, "rev-parse", "HEAD")
rev = rev.strip

FileUtils.rm_rf(HOME)
out, st = Open3.capture2e(CRUBY, "-S", "gem", "install", "--local", "--no-document", "--install-dir", HOME, gem)
check(st.success?, "gem を入れられません", out)
env = { "GEM_HOME" => HOME, "GEM_PATH" => HOME, "SPINELEAN_SEM" => nil, "SPINEL_CACHE_DIR" => nil }
bin = File.join(HOME, "bin", "spinelean")

out, st = Open3.capture2e(env, CRUBY, bin, "--version")
check(st.success? && out.strip == "spinelean #{Spinelean::VERSION} (#{rev[0, 12]})", "--version が gem の版とコミットを出しません", out)

out, st = Open3.capture2e(env.merge("SPINELEAN_BIN" => bin, "PROJECT_CHECK_DIR" => File.join(OUT, "project")),
                          CRUBY, File.join(ROOT, "harness", "project_check.rb"))
check(st.success?, "gem で入れた spinelean で project_check が通りません", out.lines.last(30).join)

# 4. Lake が別のコミットを固定していたら止まる（lake を流さずに済むよう、lake-manifest.json を手で書く）
dir = File.join(OUT, "mismatch")
FileUtils.rm_rf(dir)
FileUtils.mkdir_p(dir)
other = "0" * 40
out, st = Open3.capture2e(env, CRUBY, bin, "init", "--rev", other, chdir: dir)
check(st.success? && File.read(File.join(dir, "lakefile.toml")).include?(%(rev = "#{other}")), "init --rev が lakefile.toml に rev を書きません", out)
File.write(File.join(dir, "lake-manifest.json"), JSON.generate(
  "version" => "1.3.0", "packagesDir" => ".lake/packages", "name" => "mismatch", "lakeDir" => ".lake",
  "packages" => [{ "url" => "https://github.com/kokuyouwind/spinelean", "type" => "git", "subDir" => "lean", "rev" => other,
                   "name" => "spinelean", "inputRev" => other }]
))
out, st = Open3.capture2e(env, CRUBY, bin, "gen", "--check", chdir: dir)
check(!st.success? && out.include?("コミットが違います"), "lake-manifest.json の rev が違うのに止まりません", out)

puts "gem_check: ok（#{File.basename(gem)}）"
