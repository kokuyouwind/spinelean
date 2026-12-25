# frozen_string_literal: true

# bin/spinelean add の確認（docs/decisions/2026-12-01-balas-by-spec.md）。make check の spinelean-smoke から呼ぶ。
#
# 1. decide +kernel が重すぎるもの（tests/spinelean_add/heavy_fib.rb。fib(20)）を、上限を小さくして add すると、
#    exit 1 で --by-spec を案内し、書き換えたファイルがすべて元に戻ること
# 2. --by-spec で add すると、主張だけができて Lean が通り、targets.txt の3列目に output-by-spec が付き、
#    bin/spinelean specs が「手で書く定理がない」と知らせること（両モードで出力が違うプログラム。主張が2つ）
# 3. ふつうの add が全体の出力の定理を証明すること
# 4. トップレベルが def と puts f(リテラル) だけのプログラム（tests/spinelean_add/calls.rb）を --by-spec で add すると、
#    呼び出しの仕様（CallSpecs）と、それから全体の出力を示す定理（自動で証明）と、sorry を含むひな形ができて Lean が通り、
#    bin/spinelean specs が sorry を知らせること。ひな形を埋めた例（tests/spinelean_add/SpineleanCalls.hand.lean）に置き換えると、
#    Lean が通り、bin/spinelean specs --update と bin/spinelean specs が通ること
# 5. トップレベルに代入があるプログラム（tests/spinelean_add/steps.rb）を --by-spec で add すると、トップレベルの文ごとの仕様
#    （Step<i>・Call<i>）と、それから全体の出力を示す定理（自動で証明）と、sorry を含むひな形ができて Lean が通ること。
#    ひな形を埋めた例（tests/spinelean_add/SpineleanSteps.hand.lean）に置き換えると、Lean と bin/spinelean specs が通ること
# 6. トップレベルに C.new・obj.f(...)・ブロックつきの呼び出しがあるプログラム（tests/spinelean_add/objects.rb）を --by-spec で add すると、
#    それらの文の仕様が呼び出しの仕様（Call<i>）から自動で出る形になり、ひな形を埋めた例（tests/spinelean_add/SpineleanObjects.hand.lean）に
#    置き換えると、Lean と bin/spinelean specs が通ること
# 7. 呼び出しが式の中に入れ子になった文（tests/spinelean_add/nested.rb）を --by-spec で add すると、文の中の呼び出しごとの仕様
#    （Call<i>_<j>）から文の仕様が自動で出る形になり、ひな形を埋めた例（tests/spinelean_add/SpineleanNested.hand.lean）に置き換えると、
#    Lean と bin/spinelean specs が通ること
# 8. 組み込みのメソッドへのブロックつきの呼び出しと、`&` で Proc を渡す呼び出し（tests/spinelean_add/blocks.rb）を --by-spec で add すると、
#    それらの文の仕様も呼び出しごとの仕様から自動で出る形になり、ブロックか Proc を渡してだけ呼ぶメソッドにはブロックなしの
#    ひな形を作らず、ひな形を埋めた例（tests/spinelean_add/SpineleanBlocks.hand.lean）に置き換えると、Lean と bin/spinelean specs が通ること
# 9. ARGV を使うプログラム（tests/spinelean_add/argv.rb）を --argv で add すると、任意の引数で起動したときの定理のひな形ができること。
#    ひな形を埋めた例（tests/spinelean_add/SpineleanArgv.hand.lean）に置き換えると、Lean と bin/spinelean specs が通り、
#    `# argv:` の行を増やすと specs が知らせること。ARGV を使わないプログラムの --argv は断ること
# 10. 標準入力か ENV を使うプログラム（tests/spinelean_add/input.rb）の --input も、9 と同じに確かめること
#
# add はリポジトリのファイルを書き換える。場面ごとに作業用のコピー（build/add-check/<場面>。lean/.lake の成果物も含む）で流すので、
# リポジトリ自体は書き換わらず、場面どうしも干渉せず、並列に流せる（既定は nproc 本、SPINELEAN_ADD_CHECK_JOBS で変える）。
# bin/spinelean specs は、場面が足した対象だけを見る（全対象の一致は make check の spinelean-specs が見る）。
# 場面 plain_add だけは全対象を見て、add がほかの対象をずらさないことも確かめる。
# 引数に場面の名前を渡すと、その場面だけを今のリポジトリで流す（コピーの中の子プロセスがこの形で呼ばれる）。

Encoding.default_external = Encoding::UTF_8
require "open3"
require "fileutils"
require "etc"
require "shellwords"

REPO = File.expand_path("..", __dir__)
ROOT = ENV.fetch("SPINELEAN_ADD_CHECK_ROOT", REPO)
CRUBY = ENV.fetch("CRUBY")
SPINELEAN = File.join(ROOT, "bin", "spinelean")
TARGETS = File.join(ROOT, "harness", "targets.txt")
MARK = "/-! ## メソッドの仕様（ここから下は手で書き足す） -/\n"

def gen_files(mod) = [File.join(ROOT, "lean", "SpinelSem", "FromRuby", "#{mod}.lean"), File.join(ROOT, "lean", "SpinelSem", "Specs", "#{mod}.lean")]

def spinelean(*args, env: {})
  Open3.capture3(env, CRUBY, SPINELEAN, *args, chdir: ROOT)
end

def check(cond, msg, detail = nil)
  return if cond

  warn "spinelean_add_check: #{msg}"
  warn detail if detail
  exit 1
end

saved = { TARGETS => File.read(TARGETS) }
SCENARIOS = {}

SCENARIOS["heavy"] = lambda do
  # 1. 重すぎる証明（時間の上限を小さくして、すぐ止まるようにする）
  out, err, st = spinelean("add", "tests/spinelean_add/heavy_fib.rb", "HeavyFib", env: { "SPINELEAN_LEAN_TIMEOUT" => "10" })
  check(st.exitstatus == 1, "重すぎる add が exit 1 になりません（exit=#{st.exitstatus}）", out + err)
  check(err.include?("bin/spinelean add tests/spinelean_add/heavy_fib.rb HeavyFib --by-spec"), "--by-spec を案内しません", err)
  check(saved.all? { |f, t| File.read(f) == t }, "重すぎる add のあと targets.txt が元に戻っていません")
  check(gen_files("HeavyFib").none? { File.exist?(_1) }, "重すぎる add のあと生成したファイルが残っています")
end

SCENARIOS["by_spec_flag"] = lambda do
  # 2. --by-spec（CRuby モードと Spinel モードで出力が違う。主張は ProgramOutputCruby と ProgramOutputSpinel）
  out, err, st = spinelean("add", "tests/spinelean_add/overflow.rb", "Overflow", "--by-spec")
  check(st.success?, "--by-spec の add が失敗しました", out + err)
  check(File.read(TARGETS).end_with?("tests/spinelean_add/overflow.rb Overflow output-by-spec\n"), "targets.txt に output-by-spec が付きません")
  spec = File.read(gen_files("Overflow").last)
  check(spec.include?("def ProgramOutputCruby : Prop") && spec.include?("def ProgramOutputSpinel : Prop"), "主張が2つできません", spec)
  out, err, st = spinelean("specs", "Overflow")
  check(!st.success? && err.include?("theorem program_output_cruby : ProgramOutputCruby がありません") &&
        err.include?("theorem program_output_spinel : ProgramOutputSpinel がありません"),
        "bin/spinelean specs が手で書く定理がないことを知らせません", out + err)
end

SCENARIOS["plain_add"] = lambda do
  # 3. ふつうの add（decide +kernel で両モードの定理を証明する）
  out, err, st = spinelean("add", "tests/spinelean_add/overflow.rb", "Overflow")
  check(st.success?, "ふつうの add が失敗しました", out + err)
  spec = File.read(gen_files("Overflow").last)
  %w[program_output_cruby program_output_spinel].each do |n|
    check(spec.include?("theorem #{n} "), "Specs/Overflow.lean に定理 #{n} がありません", spec)
  end
  out, err, st = spinelean("specs")
  check(st.success?, "ふつうの add のあと bin/spinelean specs が通りません", out + err)
end

SCENARIOS["calls"] = lambda do
  # 4. --by-spec で呼び出しの仕様とひな形ができる
  out, err, st = spinelean("add", "tests/spinelean_add/calls.rb", "SpineleanCalls", "--by-spec")
  check(st.success?, "呼び出しの仕様を作る --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("SpineleanCalls").last
  spec = File.read(spec_file)
  ["def CallSpecs (m : IntMode) : Prop", "theorem program_output_of_calls (h : ∀ m, CallSpecs m) : ProgramOutput",
   "theorem «twice_call» (s : String)", "theorem «big_call» (n : Int)", "theorem call_specs (m : IntMode) : CallSpecs m",
   "theorem program_output : ProgramOutput := program_output_of_calls call_specs"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  out, err, st = spinelean("specs", "SpineleanCalls")
  check(!st.success? && err.include?("sorry が残っています"), "bin/spinelean specs が sorry を知らせません", out + err)
  hand = File.read(File.join(ROOT, "tests", "spinelean_add", "SpineleanCalls.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.SpineleanCalls\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/SpineleanCalls.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "ひな形を埋めた例が Lean で通りません", out)
  out, err, st = spinelean("specs", "--update", "SpineleanCalls")
  check(st.success?, "ひな形を埋めたあと bin/spinelean specs --update が通りません", out + err)
end

# 任意の引数（mark = argv）か、任意の標準入力と環境変数（input）の定理のひな形。line は足す入力の行、other はもう一方の印
def check_any_input(mark:, mod:, theorem:, line:, other:, other_message:)
  rb_path = "tests/spinelean_add/#{mark}.rb"
  _, err, st = spinelean("add", "tests/spinelean_add/calls.rb", mod, "--#{mark}")
  check(!st.success? && err.include?("--#{mark} は要りません"), "外の入力を使わないプログラムの --#{mark} を断りません", err)
  _, err, st = spinelean("add", rb_path, mod, "--#{other}")
  check(!st.success? && err.include?(other_message), "#{rb_path} の --#{other} を断りません", err)
  out, err, st = spinelean("add", rb_path, mod, "--#{mark}")
  check(st.success?, "--#{mark} の add が失敗しました", out + err)
  check(File.read(TARGETS).include?("#{rb_path} #{mod} #{mark}\n"), "targets.txt に #{mark} が付きません")
  spec_file = gen_files(mod).last
  spec = File.read(spec_file)
  out, err, st = spinelean("specs", mod)
  check(!st.success? && err.include?("sorry が残っています"), "bin/spinelean specs が sorry を知らせません", out + err)
  hand = File.read(File.join(ROOT, "tests", "spinelean_add", "#{mod}.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.#{mod}\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/#{mod}.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "--#{mark} の定理のひな形を埋めた例が Lean で通りません", out)
  out, err, st = spinelean("specs", mod)
  check(st.success?, "--#{mark} の定理のひな形を埋めたあと bin/spinelean specs が通りません", out + err)
  rb = File.join(ROOT, rb_path)
  src = File.read(rb)
  begin
    File.write(rb, src.sub("puts", "#{line}\nputs"))
    _, err, st = spinelean("specs", mod)
    check(!st.success? && err.include?("theorem #{theorem}"), "`# #{mark}:` の行を増やしても specs が知らせません", err)
  ensure
    File.write(rb, src)
  end
end

SCENARIOS["argv"] = lambda do
  # 9. --argv で任意の引数の定理のひな形ができる
  check_any_input(mark: "argv", mod: "SpineleanArgv", theorem: "args_ok_examples", line: "# argv: z", other: "input", other_message: "--argv を使ってください")
end

SCENARIOS["input"] = lambda do
  # 10. --input で任意の標準入力と環境変数の定理のひな形ができる
  check_any_input(mark: "input", mod: "SpineleanInput", theorem: "input_ok_examples", line: '# input: {"stdin": "z"}', other: "argv", other_message: "--input を使ってください")
end

SCENARIOS["steps"] = lambda do
  # 5. --by-spec でトップレベルの文ごとの仕様とひな形ができる
  out, err, st = spinelean("add", "tests/spinelean_add/steps.rb", "SpineleanSteps", "--by-spec")
  check(st.success?, "文ごとの仕様を作る --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("SpineleanSteps").last
  spec = File.read(spec_file)
  ["def Step1 (m : IntMode) : Prop", "def Call3 (m : IntMode) : Prop", "theorem step1 (m : IntMode) : Step1 m",
   "theorem step3_of_call (h : ∀ m, Call3 m)", "theorem program_output_of_steps (s3 : ∀ m, Step3 m) (s4 : ∀ m, Step4 m) (s5 : ∀ m, Step5 m)",
   "theorem «big_call» (n : Int)", "theorem call3 (m : IntMode) : Call3 m", "theorem call5_1 (m : IntMode) : Call5_1 m",
   "theorem step5_of_calls (h1 : ∀ m, Call5_1 m)", "program_output_of_steps (step3_of_call call3) (step4_of_call call4) (step5_of_calls call5_1)"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  hand = File.read(File.join(ROOT, "tests", "spinelean_add", "SpineleanSteps.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.SpineleanSteps\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/SpineleanSteps.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "文ごとの仕様のひな形を埋めた例が Lean で通りません", out)
  out, err, st = spinelean("specs", "--update", "SpineleanSteps")
  check(st.success?, "文ごとの仕様のひな形を埋めたあと bin/spinelean specs --update が通りません", out + err)
end

SCENARIOS["objects"] = lambda do
  # 6. C.new・obj.f(...)・ブロックつきの呼び出しの文も、呼び出しの仕様から自動で出る
  out, err, st = spinelean("add", "tests/spinelean_add/objects.rb", "SpineleanObjects", "--by-spec")
  check(st.success?, "オブジェクトとブロックの呼び出しがある --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("SpineleanObjects").last
  spec = File.read(spec_file)
  ['TopCall m methods "Point#initialize" [(.obj "Point" []), (.int 1), (.int 2)]', 'TopCall m methods "Point#add"',
   'TopCallBlock m methods "apply&" [(.int 5)]', "topStep_assign (topStep_new (fun _ => rfl) (h _)) rfl",
   "topStep_puts (topStep_callBlock (fun _ => rfl) (h _) rfl) rfl", "theorem call5 (m : IntMode) : Call5 m",
   "program_output_of_steps (step1_of_call call1) (step2_of_call call2) (step3_of_call call3) (step4_of_call call4) (step5_of_call call5)"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  check(!spec.include?("«apply_call»"), "ブロックつきでだけ呼ぶメソッドに、ブロックなしの仕様のひな形を作っています", spec)
  hand = File.read(File.join(ROOT, "tests", "spinelean_add", "SpineleanObjects.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.SpineleanObjects\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/SpineleanObjects.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "オブジェクトとブロックの呼び出しのひな形を埋めた例が Lean で通りません", out)
  out, err, st = spinelean("specs", "--update", "SpineleanObjects")
  check(st.success?, "オブジェクトとブロックの呼び出しのひな形を埋めたあと bin/spinelean specs --update が通りません", out + err)
end

SCENARIOS["nested"] = lambda do
  # 7. 呼び出しが式の中に入れ子になった文も、文の中の呼び出しごとの仕様（Call<i>_<j>）から自動で出る
  out, err, st = spinelean("add", "tests/spinelean_add/nested.rb", "SpineleanNested", "--by-spec")
  check(st.success?, "入れ子の呼び出しがある --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("SpineleanNested").last
  spec = File.read(spec_file)
  ["def Call1_3 (m : IntMode) : Prop :=\n  TopCall m methods \"Point#add\"", "def Call3_2 (m : IntMode) : Prop :=\n  TopCall m methods \"sq\" [(.int 4)]",
   "theorem step1_of_calls (h1 : ∀ m, Call1_1 m) (h2 : ∀ m, Call1_2 m) (h3 : ∀ m, Call1_3 m) (h4 : ∀ m, Call1_4 m)",
   "topStep_of_interp", "theorem call1_4 (m : IntMode) : Call1_4 m", "theorem «sq_call» (x : Int)",
   "program_output_of_steps (step1_of_calls call1_1 call1_2 call1_3 call1_4) (step2_of_calls call2_1) " \
   "(step3_of_calls call3_1 call3_2) (step4_of_calls call4_1)"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  hand = File.read(File.join(ROOT, "tests", "spinelean_add", "SpineleanNested.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.SpineleanNested\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/SpineleanNested.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "入れ子の呼び出しのひな形を埋めた例が Lean で通りません", out)
  out, err, st = spinelean("specs", "--update", "SpineleanNested")
  check(st.success?, "入れ子の呼び出しのひな形を埋めたあと bin/spinelean specs --update が通りません", out + err)
end

SCENARIOS["blocks"] = lambda do
  # 8. 組み込みのメソッドへのブロックつきの呼び出しと、& で Proc を渡す呼び出しも、呼び出しごとの仕様から自動で出る
  out, err, st = spinelean("add", "tests/spinelean_add/blocks.rb", "SpineleanBlocks", "--by-spec")
  check(st.success?, "ブロックと Proc を渡す呼び出しがある --by-spec の add が失敗しました", out + err)
  spec_file = gen_files("SpineleanBlocks").last
  spec = File.read(spec_file)
  ["(topStep_of_blockSend (res := ", "def Call4_1 (m : IntMode) : Prop :=\n  TopCall m methods \"twice&proc\" [(.ref \"Proc\" 2), (.int 10)]",
   "def Call6_2 (m : IntMode) : Prop :=\n  TopCall m methods \"Box#apply&proc\"", "(topStep_of_callProc ", "(topStep_of_sendProc ",
   "theorem «pair_call» (x : Int)",
   "program_output_of_steps (step1_of_calls call1_1) (step4_of_calls call4_1) (step5_of_calls call5_1) (step6_of_calls call6_1 call6_2)"].each do |want|
    check(spec.include?(want), "生成した Specs に #{want} がありません", spec)
  end
  check(!spec.include?("«twice_call»"), "& で Proc を渡してだけ呼ぶメソッドに、ブロックなしの仕様のひな形を作っています", spec)
  hand = File.read(File.join(ROOT, "tests", "spinelean_add", "SpineleanBlocks.hand.lean")).lines.drop(3).join
  File.write(spec_file, spec[0...(spec.index(MARK) + MARK.size)] + "\n" + hand + "\nend SpinelSem.Specs.SpineleanBlocks\n")
  out, st = Open3.capture2e("lake", "env", "lean", "SpinelSem/Specs/SpineleanBlocks.lean", chdir: File.join(ROOT, "lean"))
  check(st.success? && !out.include?("sorry"), "ブロックと Proc を渡す呼び出しのひな形を埋めた例が Lean で通りません", out)
  out, err, st = spinelean("specs", "--update", "SpineleanBlocks")
  check(st.success?, "ブロックと Proc を渡す呼び出しのひな形を埋めたあと bin/spinelean specs --update が通りません", out + err)
end

def run_scenario(name)
  SCENARIOS.fetch(name).call
  puts "spinelean_add_check #{name}: ok"
end

# 作業用のコピー: 追跡されているファイルと、まだ追跡されていない手元のファイル（lean/.lake と build/ は除く）に、ビルド済みの lean/.lake を足す
# 成果物のほとんど（約2 GB）は .olean。Lean は .olean を別の名前で書いてから置き換えるので、元のファイルとハードリンクで共有できる。
# ほかのファイル（.trace など）は、その場で書き換えられるので写す
def copy_build(from, to)
  Dir.glob("**/*", File::FNM_DOTMATCH, base: from).each do |f|
    src = File.join(from, f)
    dst = File.join(to, f)
    if File.directory?(src) then FileUtils.mkdir_p(dst)
    elsif f.end_with?(".olean") then File.link(src, dst)
    else FileUtils.cp(src, dst, preserve: true)
    end
  end
end

def make_copy(dest)
  FileUtils.rm_rf(dest)
  FileUtils.mkdir_p(dest)
  files, = Open3.capture2("git", "ls-files", "-z", "-co", "--exclude-standard", chdir: REPO)
  list = files.split("\0").select { File.exist?(File.join(REPO, _1)) }
  listfile = File.join(dest, ".files")
  File.write(listfile, list.join("\0"))
  out, st = Open3.capture2e("tar -C #{REPO.shellescape} --null -T #{listfile.shellescape} -cf - | tar -C #{dest.shellescape} -xf -")
  abort "spinelean_add_check: コピーに失敗しました\n#{out}" unless st.success?
  FileUtils.rm_f(listfile)
  lake = File.join(REPO, "lean", ".lake")
  copy_build(lake, File.join(dest, "lean", ".lake")) if File.directory?(lake)
end

if ARGV[0]
  run_scenario(ARGV[0])
  exit 0
end

jobs = Integer(ENV.fetch("SPINELEAN_ADD_CHECK_JOBS", Etc.nprocessors.to_s))
work = File.join(REPO, "build", "add-check")
queue = Queue.new
SCENARIOS.each_key { queue << _1 }
results = {}
lock = Mutex.new
threads = Array.new([jobs, SCENARIOS.size].min) do
  Thread.new do
    until (name = (queue.pop(true) rescue nil)).nil?
      dest = File.join(work, name)
      make_copy(dest)
      out, st = Open3.capture2e({ "SPINELEAN_ADD_CHECK_ROOT" => dest }, CRUBY, File.join(dest, "harness", "spinelean_add_check.rb"), name, chdir: dest)
      lock.synchronize { results[name] = [st.success?, out] }
      FileUtils.rm_rf(dest) if st.success?
    end
  end
end
threads.each(&:join)
FileUtils.rmdir(work) if Dir.exist?(work) && Dir.empty?(work)

failed = results.reject { |_, (ok, _)| ok }
failed.each { |name, (_, out)| warn "--- #{name} ---", out }
warn "spinelean_add_check: 失敗した場面のコピーは #{work} に残してあります" unless failed.empty?
exit 1 unless failed.empty?
puts "spinelean_add_check: ok"
