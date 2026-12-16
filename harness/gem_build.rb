# frozen_string_literal: true

# spinelean の gem を作る（make gem。docs/decisions/2026-12-16-gem.md）。build/gem/ の下だけに書く。
#
#   harness/gem_build.rb          リリース用。作業コピーに変更がなく、HEAD にタグ v<VERSION> があるときだけ作る
#   harness/gem_build.rb --dev    確認用（make check の gem-check）。変更があっても HEAD のコミットで作る
#
# gem に入る REVISION は HEAD のコミット。使う側の lakefile.toml の rev（spinelean init が書く）がこれとそろっていないと、
# bin/spinelean は止まる。出力の最後の行が作った .gem のパス

Encoding.default_external = Encoding::UTF_8
require "open3"
require "fileutils"
require "rubygems"

ROOT = File.expand_path("..", __dir__)
OUT = File.join(ROOT, "build", "gem")
dev = ARGV.delete("--dev")
abort "usage: harness/gem_build.rb [--dev]" unless ARGV.empty?

def git(*args)
  out, st = Open3.capture2("git", "-C", ROOT, *args)
  abort "gem_build: git #{args.join(' ')} が通りません" unless st.success?
  out.strip
end

spec = Gem::Specification.load(File.join(ROOT, "spinelean.gemspec")) or abort "gem_build: spinelean.gemspec を読めません"
rev = git("rev-parse", "HEAD")
unless dev
  abort "gem_build: 作業コピーに変更があります（リリースの gem はコミットから作ります）" unless git("status", "--porcelain").empty?
  tags = git("tag", "--points-at", "HEAD").split
  abort "gem_build: HEAD にタグ v#{spec.version} がありません（版と同じ名前のタグを打ってから作ります）" unless tags.include?("v#{spec.version}")
end

stage = File.join(OUT, "stage")
FileUtils.rm_rf(stage)
(spec.files - ["REVISION"] + ["spinelean.gemspec"]).each do |f|
  FileUtils.mkdir_p(File.join(stage, File.dirname(f)))
  FileUtils.cp(File.join(ROOT, f), File.join(stage, f))
end
File.write(File.join(stage, "REVISION"), "#{rev}\n")

out, st = Open3.capture2e(RbConfig.ruby, "-S", "gem", "build", "spinelean.gemspec", chdir: stage)
abort "gem_build: gem build が通りません\n#{out}" unless st.success?
gem = File.join(OUT, spec.file_name)
FileUtils.mv(File.join(stage, spec.file_name), gem)
puts "gem_build: spinelean #{spec.version}（#{rev[0, 12]}#{dev ? '・確認用' : ''}）"
puts gem
