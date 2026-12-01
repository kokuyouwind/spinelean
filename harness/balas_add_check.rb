# frozen_string_literal: true

# bin/balas add の確認（段階26。docs/decisions/2026-12-01-balas-by-spec.md）。make check の balas-smoke から呼ぶ。
#
# 1. decide +kernel が重すぎるもの（tests/balas_add/heavy_fib.rb。fib(20)）を、上限を小さくして add すると、
#    exit 1 で --by-spec を案内し、書き換えたファイルがすべて元に戻ること
# 2. --by-spec で add すると、主張だけができて Lean が通り、targets.txt の3列目に output-by-spec が付き、
#    bin/balas specs が「手で書く定理がない」と知らせること（両モードで出力が違うプログラム。主張が2つ）
# 3. ふつうの add が全体の出力の定理を証明し、Checks.lean に #print axioms を足すこと
#
# add はリポジトリのファイルを書き換えるので、終わったら（失敗しても）元に戻す。

Encoding.default_external = Encoding::UTF_8
require "open3"
require "fileutils"

ROOT = File.expand_path("..", __dir__)
CRUBY = ENV.fetch("CRUBY")
BALAS = File.join(ROOT, "bin", "balas")
TARGETS = File.join(ROOT, "harness", "targets.txt")
CHECKS = File.join(ROOT, "lean", "Checks.lean")
MODS = %w[HeavyFib Overflow].freeze

def gen_files(mod) = [File.join(ROOT, "lean", "SpinelSem", "FromRuby", "#{mod}.lean"), File.join(ROOT, "lean", "SpinelSem", "Specs", "#{mod}.lean")]

def balas(*args, env: {})
  Open3.capture3(env, CRUBY, BALAS, *args, chdir: ROOT)
end

def check(cond, msg, detail = nil)
  return if cond

  warn "balas_add_check: #{msg}"
  warn detail if detail
  exit 1
end

saved = { TARGETS => File.read(TARGETS), CHECKS => File.read(CHECKS) }
MODS.each { |m| gen_files(m).each { check(!File.exist?(_1), "#{_1} がもうあります") } }
restore = lambda do
  saved.each { |f, t| File.write(f, t) }
  MODS.each { |m| gen_files(m).each { FileUtils.rm_f(_1) } }
end

begin
  # 1. 重すぎる証明（時間の上限を小さくして、すぐ止まるようにする）
  out, err, st = balas("add", "tests/balas_add/heavy_fib.rb", "HeavyFib", env: { "BALAS_LEAN_TIMEOUT" => "10" })
  check(st.exitstatus == 1, "重すぎる add が exit 1 になりません（exit=#{st.exitstatus}）", out + err)
  check(err.include?("bin/balas add tests/balas_add/heavy_fib.rb HeavyFib --by-spec"), "--by-spec を案内しません", err)
  check(saved.all? { |f, t| File.read(f) == t }, "重すぎる add のあと targets.txt か Checks.lean が元に戻っていません")
  check(gen_files("HeavyFib").none? { File.exist?(_1) }, "重すぎる add のあと生成したファイルが残っています")

  # 2. --by-spec（CRuby モードと Spinel モードで出力が違う。主張は ProgramOutputCruby と ProgramOutputSpinel）
  out, err, st = balas("add", "tests/balas_add/overflow.rb", "Overflow", "--by-spec")
  check(st.success?, "--by-spec の add が失敗しました", out + err)
  check(File.read(TARGETS).end_with?("tests/balas_add/overflow.rb Overflow output-by-spec\n"), "targets.txt に output-by-spec が付きません")
  spec = File.read(gen_files("Overflow").last)
  check(spec.include?("def ProgramOutputCruby : Prop") && spec.include?("def ProgramOutputSpinel : Prop"), "主張が2つできません", spec)
  check(!File.read(CHECKS).include?("#print axioms SpinelSem.Specs.Overflow."), "まだない定理の #print axioms を足しています")
  out, err, st = balas("specs")
  check(!st.success? && err.include?("theorem program_output_cruby : ProgramOutputCruby がありません") &&
        err.include?("theorem program_output_spinel : ProgramOutputSpinel がありません"),
        "bin/balas specs が手で書く定理がないことを知らせません", out + err)
  restore.()

  # 3. ふつうの add（decide +kernel で両モードの定理を証明する）
  out, err, st = balas("add", "tests/balas_add/overflow.rb", "Overflow")
  check(st.success?, "ふつうの add が失敗しました", out + err)
  checks = File.read(CHECKS)
  %w[program_output_cruby program_output_spinel].each do |n|
    check(checks.include?("#print axioms SpinelSem.Specs.Overflow.#{n}\n"), "Checks.lean に #{n} の #print axioms がありません")
  end
  out, err, st = balas("specs")
  check(st.success?, "ふつうの add のあと bin/balas specs が通りません", out + err)
ensure
  restore.()
end

puts "balas_add_check: ok"
