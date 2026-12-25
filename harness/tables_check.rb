# frozen_string_literal: true

# 手で写している表が元と一致するかの検査（make check の tables-check。docs/decisions/2026-12-04-receiverless-calls.md）。
#
# 1. harness/core_methods.rb（CRuby の組み込みのクラスが持つメソッドの名前。harness/ast.rb がレシーバなしの呼び出しを
#    トップレベルのメソッドとして読んでよいかを決めるのに使う）が、固定した CRuby を何も読み込まずに起動して調べた結果と一致するか
# 2. harness/ast.rb が「意味論と同じ並び」として持つ表（EXC_CLASSES・IS_A_CLASSES・OPEN_CLASSES・GEN_NAMES）が、
#    意味論の定義（`spinel-sem tables` が出す）と一致し、TOP_RESERVED が意味論の reservedMethodNames を含むか。
#    TOP_RESERVED と CoreMethods::OBJECT を合わせたもの（トップレベルに定義させない名前）が意味論の topReservedNames と同じか
# 3. Ruby が組み込みの操作の中で値に暗黙に問い合わせる名前（`to_ary`・`each`・`size` など。harness/implicit_calls_probe.rb が
#    固定した CRuby で実測する）が、トップレベルに定義できない名前に入っているか
# 4. lean/SpinelSem/CoreMethodData.lean（意味論が NoMethodError と `respond_to?` に使う、組み込みのクラスのメソッドの名前）が、
#    固定した CRuby で調べた結果と一致するか（docs/decisions/2026-12-24-out-of-model.md）
# 5. 組み込みの操作が、定義し直したメソッドを中で呼ぶかの表（harness/implicit_callers.rb）のうち、代表の名前の行が、
#    固定した CRuby での実測と一致するか（全部の作り直しは 10 分かかるので、CRuby の版を変えたときに手で流す）
# 6. harness/respond_names.rb（組み込みのクラスの値とクラスそのものが `respond_to?` に何と答えるか。`respond_to?` の書き換えが使う）が、
#    固定した CRuby で調べた結果（harness/respond_probe.rb）と一致するか（docs/decisions/2026-12-24-respond-to.md）
#
#   ruby harness/tables_check.rb            # 検査
#   ruby harness/tables_check.rb --update   # harness/core_methods.rb・harness/respond_names.rb と CoreMethodData.lean を作り直す（CRuby の版を変えたとき）

require "json"
require "open3"

Encoding.default_external = Encoding::UTF_8

# harness/runners.rb は harness/ast.rb（harness/core_methods.rb を読み込む）を読み込むので、表を作り直す前には読み込まない
ROOT = File.expand_path("..", __dir__)
CRUBY = ENV.fetch("CRUBY") { abort "CRUBY が未設定" }
LEAN_SEM = File.join(ROOT, "lean", ".lake", "build", "bin", "spinel-sem")
abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)
CORE_METHODS_FILE = File.join(ROOT, "harness", "core_methods.rb")
RESPOND_NAMES_FILE = File.join(ROOT, "harness", "respond_names.rb")
CORE_DATA_FILE = File.join(ROOT, "lean", "SpinelSem", "CoreMethodData.lean")

# 何も読み込んでいない CRuby で調べる（この検査のプロセスは json などを読み込んでいて、Object にメソッドが足されている）。
# テストプログラムを動かすとき（harness/runners.rb の run_cruby）と同じく、オプションなしで起動する
PROBE = <<~'RUBY'
  name_ok = /\A[a-z_][A-Za-z0-9_]*[?!]?\z/
  all = ->(k) { (k.instance_methods + k.private_instance_methods).map(&:to_s).grep(name_ok).uniq.sort }
  main = singleton_class
  object = (all.(Object) + (main.instance_methods(false) + main.private_instance_methods(false)).map(&:to_s).grep(name_ok)).uniq.sort
  puts "RUBY #{RUBY_VERSION}"
  puts "Object #{object.join(' ')}"
  # クラス k が Object より手前で持つメソッド（Object・Kernel・BasicObject のメソッドを定義し直したものを含む）
  base = [Object, Kernel, BasicObject]
  own = ->(k) { all.(k).reject { |n| base.include?(k.instance_method(n).owner) } }
  [Integer, Float, String, Struct, Data, Module, Enumerable, Comparable].each { |k| puts "#{k} #{own.(k).join(' ')}" }
  # 値のクラス k が Object より手前で持つ public のメソッド
  open = ->(k) { k.instance_methods.map(&:to_s).grep(name_ok).reject { |n| base.include?(k.instance_method(n).owner) }.sort }
  [Integer, Float, Rational, Complex, String, Symbol, Array, Hash, Range, Proc, NilClass, TrueClass, FalseClass].each { |k| puts "value:#{k} #{open.(k).join(' ')}" }
  # 例外クラスの名前（`spinel-sem tables` に、意味論が例外クラスとして扱うかを尋ねる候補）
  excs = []
  ObjectSpace.each_object(Class) { |c| excs << c.name if c <= Exception && c.name && !c.name.include?("::") }
  puts "Exceptions #{excs.sort.join(' ')}"
  # トップレベルの定数のうちクラス・モジュールの名前（ast.rb が `C.new` を読まない組み込みのクラス）
  puts "Classes #{Object.constants.select { |n| Object.const_get(n).is_a?(Module) }.map(&:to_s).sort.join(' ')}"
  # トップレベルの定数の名前すべて（ast.rb がクラス名・定数名にさせない組み込みの名前）
  puts "Constants #{Object.constants.map(&:to_s).sort.join(' ')}"
RUBY

# 値のクラスが持つメソッドの名前（演算子を含む。`%` を含む名前は意味論の内部の名前と区別できないので除く）
VALUE_CLASSES = %w[NilClass TrueClass FalseClass Integer Float String Symbol Array Hash Range Rational Complex Set].freeze
DATA_PROBE = <<~RUBY.freeze
  name_ok = /\\A[^%\\s"\\\\]+\\z/
  names = ->(k, list) { k.send(list).map(&:to_s).grep(name_ok) }
  public_names = names.(Object, :instance_methods).uniq.sort
  main = (singleton_class.instance_methods(false) + singleton_class.private_instance_methods(false)).map(&:to_s)
  puts "public \#{public_names.join(' ')}"
  puts "private \#{((names.(Object, :private_instance_methods) + main).uniq - public_names).sort.join(' ')}"
  [#{VALUE_CLASSES.join(', ')}].each { |k| puts "\#{k} \#{(names.(k, :instance_methods) - public_names).uniq.sort.join(' ')}" }
RUBY

def probe_cruby(source = PROBE)
  out, err, st = Open3.capture3(CRUBY, "-e", source)
  abort "tables-check: cannot run #{CRUBY}: #{err}" unless st.success?
  out.lines(chomp: true).to_h { |l| k, *v = l.split(" "); [k, v] }
end

def wrap(names, indent)
  lines = [+""]
  names.each do |n|
    lines << +"" if lines.last.size + n.size + 1 > 110
    lines.last << (lines.last.empty? ? "" : " ") << n
  end
  lines.map { |l| "#{indent}#{l}" }.join("\n")
end

def core_methods_source(probe)
  classes = %w[Integer Float String Struct Data Module Enumerable Comparable]
  <<~RUBY
    # frozen_string_literal: true

    # CRuby の組み込みのクラスが持つメソッドの名前（spinelean の Ruby のメソッド名の形のものだけ）。
    # harness/tables_check.rb --update の生成物（固定した CRuby を何も読み込まずに起動して調べる）。手で編集しない。
    # make check の tables-check が、いまの CRuby と一致するかを確かめる。
    module CoreMethods
      # 調べた CRuby の版
      RUBY = #{probe.fetch('RUBY').first.inspect}
      # Object（Kernel を含む）と main が持つメソッド（public・private）
      OBJECT = %w[
    #{wrap(probe.fetch('Object'), '    ')}
      ].freeze
      # self になりうる組み込みのクラス・モジュールが、Object より手前で持つメソッド（public・private。Object より手前の祖先から
      # 継承したものと、Object・Kernel のメソッドを定義し直したものを含む）
      SELF_CLASSES = {
    #{classes.map { |k| "    #{k.inspect} => %w[\n#{wrap(probe.fetch(k), '      ')}\n    ].freeze" }.join(",\n")}
      }.freeze
      # 値のクラスが、Object より手前で持つ public のメソッド（Object・Kernel のメソッドを定義し直したものは含まない）
      VALUE_CLASSES = {
    #{probe.keys.grep(/\Avalue:/).map { |k| "    #{k.delete_prefix('value:').inspect} => %w[\n#{wrap(probe.fetch(k), '      ')}\n    ].freeze" }.join(",\n")}
      }.freeze
      # トップレベルの定数のうち、クラス・モジュールの名前（このファイルで定義していなければ `C.new` を読まない）
      CLASSES = %w[
    #{wrap(probe.fetch('Classes'), '    ')}
      ].freeze
      # トップレベルの定数の名前すべて（クラス名・定数名にさせない。ハーネスのプロセスが後から定義した定数は入らない）
      CONSTANTS = %w[
    #{wrap(probe.fetch('Constants'), '    ')}
      ].freeze
    end
  RUBY
end

def lean_strings(names, indent)
  lines = [+""]
  names.each do |n|
    lines << +"" if lines.last.size + n.size + 4 > 110
    lines.last << "#{n.inspect}, "
  end
  "[#{lines.map(&:rstrip).join("\n#{indent}").delete_suffix(',')}]"
end

def core_data_source(probe)
  <<~LEAN
    /-! # CRuby の組み込みのクラスが持つメソッドの名前

    `harness/tables_check.rb --update` の生成物（固定した CRuby を何も読み込まずに起動して調べる。`make check` の tables-check が照合する）。
    手で編集しない。意味論が、組み込みの値に「CRuby にもないメソッド」を呼んだときの NoMethodError と、`respond_to?` に使う
    （docs/decisions/2026-12-24-out-of-model.md）。`%` を含む名前（`Integer#%` など）は入れない（意味論の内部の名前と区別できない）。 -/

    namespace SpinelSem

    /-- Object（Kernel を含む）の public のメソッド。 -/
    def coreObjectPublic : List String :=
      #{lean_strings(probe.fetch('public'), '       ')}

    /-- Object（Kernel を含む）と main の private のメソッド。 -/
    def coreObjectPrivate : List String :=
      #{lean_strings(probe.fetch('private'), '       ')}

    /-- 値のクラスが Object より手前で持つ public のメソッド。表にないクラスは none。 -/
    def coreClassPublic : String → Option (List String)
    #{VALUE_CLASSES.map { |k| "  | #{k.inspect} => some\n    #{lean_strings(probe.fetch(k), '     ')}" }.join("\n")}
      | _ => none

    end SpinelSem
  LEAN
end

probe = probe_cruby
generated = core_methods_source(probe)
if ARGV.include?("--update")
  File.write(CORE_METHODS_FILE, generated)
  puts "tables-check: wrote #{CORE_METHODS_FILE.delete_prefix("#{ROOT}/")}"
end
respond, err, st = Open3.capture3({ "LC_ALL" => "C.UTF-8" }, CRUBY, File.join(ROOT, "harness", "respond_probe.rb"))
abort "tables-check: harness/respond_probe.rb が落ちました: #{err}" unless st.success?
if ARGV.include?("--update")
  File.write(RESPOND_NAMES_FILE, respond)
  puts "tables-check: wrote #{RESPOND_NAMES_FILE.delete_prefix("#{ROOT}/")}"
end
unless File.exist?(RESPOND_NAMES_FILE) && File.read(RESPOND_NAMES_FILE) == respond
  abort "tables-check: harness/respond_names.rb が CRuby #{probe.fetch('RUBY').first} と一致しません" \
        "（ruby harness/tables_check.rb --update で作り直す）"
end
data = core_data_source(probe_cruby(DATA_PROBE))
if ARGV.include?("--update")
  File.write(CORE_DATA_FILE, data)
  puts "tables-check: wrote #{CORE_DATA_FILE.delete_prefix("#{ROOT}/")}（cd lean && lake build で意味論を作り直してから検査する）"
end
unless File.exist?(CORE_DATA_FILE) && File.read(CORE_DATA_FILE) == data
  abort "tables-check: lean/SpinelSem/CoreMethodData.lean が CRuby #{probe.fetch('RUBY').first} と一致しません" \
        "（ruby harness/tables_check.rb --update で作り直す）"
end

unless File.exist?(CORE_METHODS_FILE) && File.read(CORE_METHODS_FILE) == generated
  abort "tables-check: harness/core_methods.rb が CRuby #{probe.fetch('RUBY').first} と一致しません" \
        "（ruby harness/tables_check.rb --update で作り直す）"
end

# harness/ast.rb は harness/core_methods.rb を読み込むので、上の検査のあとで読み込む
require_relative "ast"
problems = []

# 意味論の表。例外クラスは関数（excParent）で決まるので、CRuby の例外クラスの名前と ast.rb の表の名前を候補として尋ねる
candidates = (probe.fetch("Exceptions") + SpinelAst::EXC_CLASSES).uniq
out, err, st = Open3.capture3(LEAN_SEM, "tables", stdin_data: JSON.generate(candidates))
abort "tables-check: spinel-sem tables failed: #{err}" unless st.success?
lean = JSON.parse(out)

same = lambda do |what, ruby, sem|
  next if ruby.sort == sem.sort
  problems << "#{what}: harness/ast.rb にだけある #{(ruby - sem).inspect}、意味論にだけある #{(sem - ruby).inspect}"
end
same.call("EXC_CLASSES と excParent", SpinelAst::EXC_CLASSES, lean.fetch("excClasses"))
same.call("IS_A_CLASSES と builtinClassNames", SpinelAst::IS_A_CLASSES, lean.fetch("builtinClassNames"))
same.call("GEN_NAMES と structGenNames", SpinelAst::GEN_NAMES, lean.fetch("structGenNames"))
same.call("OPEN_CLASSES のクラスと openableClasses", SpinelAst::OPEN_CLASSES.keys, lean.fetch("openClasses").keys)
lean.fetch("openClasses").each do |c, names|
  # `%` を含む名前（意味論の内部のメソッド）は Ruby では定義できないので、ast.rb の表には入れていない
  same.call("OPEN_CLASSES[#{c}] と builtinMethodNames・tableOnlyNames", SpinelAst::OPEN_CLASSES.fetch(c, []), names.reject { _1.include?("%") })
end
missing = lean.fetch("reservedMethodNames") - SpinelAst::TOP_RESERVED
problems << "TOP_RESERVED に、意味論の reservedMethodNames の #{missing.inspect} がありません" unless missing.empty?
# トップレベルに定義させない名前は、意味論（topReservedNames。runTop が断る）と ast.rb（top_def_name）で同じ並び
same.call("TOP_RESERVED と CoreMethods::OBJECT を合わせたものと topReservedNames", SpinelAst::TOP_RESERVED | CoreMethods::OBJECT,
          lean.fetch("topReservedNames"))

# 3. Ruby が値に暗黙に問い合わせる名前（harness/implicit_calls_probe.rb が、意味論が組み込みの値に持つメソッドの操作を
#    総当たりして実測する）が、トップレベルに定義できない名前（TOP_RESERVED か、Object がすでに持つ名前）に入っているか
out, err, st = Open3.capture3(CRUBY, File.join(ROOT, "harness", "implicit_calls_probe.rb"), *SpinelAst::RECEIVER_SENDS)
abort "tables-check: implicit_calls_probe.rb failed: #{err}" unless st.success?
probed = out.lines(chomp: true).to_h { |l| l.split("\t", 2) }
abort "tables-check: implicit_calls_probe.rb が何も見つけていません（実測が動いていない）" unless probed.key?("to_ary") && probed.key?("to_str")
probed.each do |name, op|
  next if SpinelAst::TOP_RESERVED.include?(name) || CoreMethods::OBJECT.include?(name)
  problems << "Ruby が値に暗黙に問い合わせる名前 #{name}（#{op}）が TOP_RESERVED にありません"
end

# 5. 組み込みの操作が中で呼ぶメソッドの表（docs/decisions/2026-12-24-implicit-callers.md）
out, st = Open3.capture2e(CRUBY, File.join(ROOT, "harness", "implicit_callers_probe.rb"), "--check", "to_s", "to_proc", "each", "size", "<")
problems << "harness/implicit_callers.rb が実測と違います: #{out}" unless st.success?

if problems.empty?
  puts "tables-check: ok（CRuby #{probe.fetch('RUBY').first} のメソッド名の表、意味論と同じ並びの表 6 つ、" \
       "暗黙に問い合わせる名前 #{probed.size} 個）"
else
  problems.each { |m| warn "tables-check: #{m}" }
  exit 1
end
