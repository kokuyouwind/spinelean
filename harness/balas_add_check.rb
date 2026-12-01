# frozen_string_literal: true

# bin/balas add の確認（段階26。docs/decisions/2026-12-01-balas-by-spec.md）。make check の balas-smoke から呼ぶ。
#
# 1. decide +kernel が重すぎるもの（tests/balas_add/heavy_fib.rb。fib(20)）を、上限を小さくして add すると、
#    exit 1 で --by-spec を案内し、書き換えたファイルがすべて元に戻ること
# 2. --by-spec で add すると、主張だけができて Lean が通り、targets.txt の3列目に output-by-spec が付き、
#    bin/balas specs が「手で書く定理がない」と知らせること（両モードで出力が違うプログラム。主張が2つ）
# 3. ふつうの add が全体の出力の定理を証明し、Checks.lean に #print axioms を足すこと
# 4. トップレベルが def と puts f(リテラル) だけのプログラム（tests/balas_add/calls.rb）を --by-spec で add すると、
#    呼び出しの仕様（CallSpecs）と、それから全体の出力を示す定理（自動で証明）と、sorry を含むひな形ができて Lean が通り、
#    bin/balas specs が sorry を知らせること。ひな形を埋めた例（tests/balas_add/BalasCalls.hand.lean）に置き換えると、
#    Lean が通り、bin/balas specs --update が #print axioms を足して bin/balas specs が通ること（段階27）
# 5. トップレベルに代入があるプログラム（tests/balas_add/steps.rb）を --by-spec で add すると、トップレベルの文ごとの仕様
#    （Step<i>・Call<i>）と、それから全体の出力を示す定理（自動で証明）と、sorry を含むひな形ができて Lean が通ること。
#    ひな形を埋めた例（tests/balas_add/BalasSteps.hand.lean）に置き換えると、Lean と bin/balas specs が通ること（段階28）
# 6. トップレベルに C.new・obj.f(...)・ブロックつきの呼び出しがあるプログラム（tests/balas_add/objects.rb）を --by-spec で add すると、
#    それらの文の仕様が呼び出しの仕様（Call<i>）から自動で出る形になり、ひな形を埋めた例（tests/balas_add/BalasObjects.hand.lean）に
#    置き換えると、Lean と bin/balas specs が通ること（段階30）
# 7. 呼び出しが式の中に入れ子になった文（tests/balas_add/nested.rb）を --by-spec で add すると、文の中の呼び出しごとの仕様
#    （Call<i>_<j>）から文の仕様が自動で出る形になり、ひな形を埋めた例（tests/balas_add/BalasNested.hand.lean）に置き換えると、
#    Lean と bin/balas specs が通ること（段階31）
# 8. 組み込みのメソッドへのブロックつきの呼び出しと、`&` で Proc を渡す呼び出し（tests/balas_add/blocks.rb）を --by-spec で add すると、
#    それらの文の仕様も呼び出しごとの仕様から自動で出る形になり、ブロックか Proc を渡してだけ呼ぶメソッドにはブロックなしの
#    ひな形を作らず、ひな形を埋めた例（tests/balas_add/BalasBlocks.hand.lean）に置き換えると、Lean と bin/balas specs が通ること（段階32）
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
MODS = %w[HeavyFib Overflow BalasCalls BalasSteps BalasObjects BalasNested BalasBlocks].freeze
MARK = "/-! ## メソッドの仕様（ここから下は手で書き足す） -/\n"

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
  restore.()

  # 4. --by-spec で呼び出しの仕様とひな形ができる
  out, err, st = balas("add", "tests/balas_add/calls.rb", "BalasCalls", "--by-spec")
  check(st.success?, "呼び出しの仕様を作る --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("BalasCalls").last
  spec = File.read(spec_file)
  ["def CallSpecs (m : IntMode) : Prop", "theorem program_output_of_calls (h : ∀ m, CallSpecs m) : ProgramOutput",
   "theorem «twice_call» (s : String)", "theorem «big_call» (n : Int)", "theorem call_specs (m : IntMode) : CallSpecs m",
   "theorem program_output : ProgramOutput := program_output_of_calls call_specs"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  out, err, st = balas("specs")
  check(!st.success? && err.include?("sorry が残っています"), "bin/balas specs が sorry を知らせません", out + err)
  hand = File.read(File.join(ROOT, "tests", "balas_add", "BalasCalls.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.BalasCalls\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/BalasCalls.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "ひな形を埋めた例が Lean で通りません", out)
  out, err, st = balas("specs", "--update")
  check(st.success? && File.read(CHECKS).include?("#print axioms SpinelSem.Specs.BalasCalls.program_output\n"),
        "ひな形を埋めたあと bin/balas specs --update が通らないか #print axioms を足しません", out + err)
  restore.()

  # 5. --by-spec でトップレベルの文ごとの仕様とひな形ができる
  out, err, st = balas("add", "tests/balas_add/steps.rb", "BalasSteps", "--by-spec")
  check(st.success?, "文ごとの仕様を作る --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("BalasSteps").last
  spec = File.read(spec_file)
  ["def Step1 (m : IntMode) : Prop", "def Call3 (m : IntMode) : Prop", "theorem step1 (m : IntMode) : Step1 m",
   "theorem step3_of_call (h : ∀ m, Call3 m)", "theorem program_output_of_steps (s3 : ∀ m, Step3 m) (s4 : ∀ m, Step4 m) (s5 : ∀ m, Step5 m)",
   "theorem «big_call» (n : Int)", "theorem call3 (m : IntMode) : Call3 m", "theorem call5_1 (m : IntMode) : Call5_1 m",
   "theorem step5_of_calls (h1 : ∀ m, Call5_1 m)", "program_output_of_steps (step3_of_call call3) (step4_of_call call4) (step5_of_calls call5_1)"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  hand = File.read(File.join(ROOT, "tests", "balas_add", "BalasSteps.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.BalasSteps\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/BalasSteps.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "文ごとの仕様のひな形を埋めた例が Lean で通りません", out)
  out, err, st = balas("specs", "--update")
  check(st.success? && File.read(CHECKS).include?("#print axioms SpinelSem.Specs.BalasSteps.program_output\n"),
        "文ごとの仕様のひな形を埋めたあと bin/balas specs --update が通らないか #print axioms を足しません", out + err)
  restore.()

  # 6. C.new・obj.f(...)・ブロックつきの呼び出しの文も、呼び出しの仕様から自動で出る
  out, err, st = balas("add", "tests/balas_add/objects.rb", "BalasObjects", "--by-spec")
  check(st.success?, "オブジェクトとブロックの呼び出しがある --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("BalasObjects").last
  spec = File.read(spec_file)
  ['TopCall m methods "Point#initialize" [(.obj "Point" []), (.int 1), (.int 2)]', 'TopCall m methods "Point#add"',
   'TopCallBlock m methods "apply&" [(.int 5)]', "topStep_assign (topStep_new (fun _ => rfl) (h _)) rfl",
   "topStep_puts (topStep_callBlock (fun _ => rfl) (h _) rfl) rfl", "theorem call5 (m : IntMode) : Call5 m",
   "program_output_of_steps (step1_of_call call1) (step2_of_call call2) (step3_of_call call3) (step4_of_call call4) (step5_of_call call5)"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  check(!spec.include?("«apply_call»"), "ブロックつきでだけ呼ぶメソッドに、ブロックなしの仕様のひな形を作っています", spec)
  hand = File.read(File.join(ROOT, "tests", "balas_add", "BalasObjects.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.BalasObjects\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/BalasObjects.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "オブジェクトとブロックの呼び出しのひな形を埋めた例が Lean で通りません", out)
  out, err, st = balas("specs", "--update")
  check(st.success? && File.read(CHECKS).include?("#print axioms SpinelSem.Specs.BalasObjects.program_output\n"),
        "オブジェクトとブロックの呼び出しのひな形を埋めたあと bin/balas specs --update が通らないか #print axioms を足しません", out + err)
  restore.()

  # 7. 呼び出しが式の中に入れ子になった文も、文の中の呼び出しごとの仕様（Call<i>_<j>）から自動で出る（段階31）
  out, err, st = balas("add", "tests/balas_add/nested.rb", "BalasNested", "--by-spec")
  check(st.success?, "入れ子の呼び出しがある --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("BalasNested").last
  spec = File.read(spec_file)
  ["def Call1_3 (m : IntMode) : Prop :=\n  TopCall m methods \"Point#add\"", "def Call3_2 (m : IntMode) : Prop :=\n  TopCall m methods \"sq\" [(.int 4)]",
   "theorem step1_of_calls (h1 : ∀ m, Call1_1 m) (h2 : ∀ m, Call1_2 m) (h3 : ∀ m, Call1_3 m) (h4 : ∀ m, Call1_4 m)",
   "topStep_of_interp", "theorem call1_4 (m : IntMode) : Call1_4 m", "theorem «sq_call» (x : Int)",
   "program_output_of_steps (step1_of_calls call1_1 call1_2 call1_3 call1_4) (step2_of_calls call2_1) " \
   "(step3_of_calls call3_1 call3_2) (step4_of_calls call4_1)"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  hand = File.read(File.join(ROOT, "tests", "balas_add", "BalasNested.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.BalasNested\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/BalasNested.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "入れ子の呼び出しのひな形を埋めた例が Lean で通りません", out)
  out, err, st = balas("specs", "--update")
  check(st.success? && File.read(CHECKS).include?("#print axioms SpinelSem.Specs.BalasNested.program_output\n"),
        "入れ子の呼び出しのひな形を埋めたあと bin/balas specs --update が通らないか #print axioms を足しません", out + err)
  restore.()

  # 8. 組み込みのメソッドへのブロックつきの呼び出しと、& で Proc を渡す呼び出しも、呼び出しごとの仕様から自動で出る（段階32）
  out, err, st = balas("add", "tests/balas_add/blocks.rb", "BalasBlocks", "--by-spec")
  check(st.success?, "ブロックと Proc を渡す呼び出しがある --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("BalasBlocks").last
  spec = File.read(spec_file)
  ["(topStep_of_blockSend (res := ", "def Call4_1 (m : IntMode) : Prop :=\n  TopCall m methods \"twice&proc\" [(.ref \"Proc\" 2), (.int 10)]",
   "def Call6_2 (m : IntMode) : Prop :=\n  TopCall m methods \"Box#apply&proc\"", "(topStep_of_callProc ", "(topStep_of_sendProc ",
   "theorem «pair_call» (x : Int)",
   "program_output_of_steps (step1_of_calls call1_1) (step4_of_calls call4_1) (step5_of_calls call5_1) (step6_of_calls call6_1 call6_2)"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  check(!spec.include?("«twice_call»"), "& で Proc を渡してだけ呼ぶメソッドに、ブロックなしの仕様のひな形を作っています", spec)
  hand = File.read(File.join(ROOT, "tests", "balas_add", "BalasBlocks.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.BalasBlocks\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/BalasBlocks.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "ブロックと Proc を渡す呼び出しのひな形を埋めた例が Lean で通りません", out)
  out, err, st = balas("specs", "--update")
  check(st.success? && File.read(CHECKS).include?("#print axioms SpinelSem.Specs.BalasBlocks.program_output\n"),
        "ブロックと Proc を渡す呼び出しのひな形を埋めたあと bin/balas specs --update が通らないか #print axioms を足しません", out + err)
ensure
  restore.()
end

puts "balas_add_check: ok"
