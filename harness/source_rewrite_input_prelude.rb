# frozen_string_literal: true

# source_rewrite_check.rb が、書き換えた後の文面を CRuby で動かすときに読み込む。意味論では harness/ast.rb が定数に置く、
# 起動したときの標準入力の行と環境変数と環境の時差と時刻と乱数の列。対象外の印を通ったら、rescue されないように、そこで終える。
$__sr_recorded_clock = ENV.delete("SR_CLOCK")&.then { |path| File.readlines(path).map(&:to_i) }

# 本物の Time は、書き換えた ENV の TZ を見ない（意味論では、このとき時差による操作が対象外で止まる）
ZONE_ENV__sr = lambda do |env|
  env.define_singleton_method(:[]=) { |k, v| (ENV["TZ"] = v if k == "TZ"; super(k, v)) }
  env.define_singleton_method(:delete) { |k| (ENV.delete(k) if k == "TZ"; super(k)) }
  env
end

# 書き換えが足す、変数の順の控え（harness/source_rewrite_ivar_lists.rb）は、意味論と同じく表示に出さない
if File.file?($0) && File.binread($0).include?("@__sr_ivar_order")
  class Object; private def instance_variables_to_inspect = instance_variables - [:@__sr_ivar_order]; end
end

module Kernel
  private

  def __sr_stdin = ($__sr_stdin ||= STDIN.each_line.to_a)
  def __sr_env = ($__sr_env ||= ZONE_ENV__sr[ENV.to_h])
  def __sr_zone = ($__sr_zone ||= Time.at(0).utc_offset)
  # 時刻と乱数の列は、ProgramInput の CLOCK・DRAWS と同じ作り方（ここでほかのファイルを読み込むと、ancestors などが変わる）
  # source_rewrite_check.rb が、書き換える前のプログラムが読んだ時刻を渡したときは、それを使う
  def __sr_clock = ($__sr_clock ||= $__sr_recorded_clock || Array.new(500) { |i| 1_800_000_000_123_456_789 + i * 1_000_003 })
  def __sr_random = ($__sr_random ||= Random.new(1).then { |r| Array.new(2000) { r.rand(2**60) } })
  def __sr_ruby = [RUBY_ENGINE, RUBY_VERSION, RUBY_PLATFORM, RUBY_DESCRIPTION, RUBY_ENGINE_VERSION, RUBY_PATCHLEVEL.to_s, RUBY_RELEASE_DATE, RUBY_COPYRIGHT, RUBY_REVISION]

  # 起動したファイルの名前（harness/source_rewrite_methods.rb の Method#inspect など）
  def __sr_file = $0

  # 整数と Float だけの Marshal（harness/ast.rb が意味論の操作にする）
  def __sr_marshal_leaf(x) = Marshal.dump(x)
  def __sr_marshal_unleaf(s) = Marshal.load(s)

  def __sr_out_of_model(*)
    $stdout.flush unless $stdout.frozen?
    $stderr.puts "source-rewrite-check: out of model"
    exit!(3)
  end
end

# 値として書いた組み込みのモジュール（harness/source_rewrite_module_values.rb）
[Comparable, Enumerable, Kernel, Module, BasicObject].each { |m| Object.const_set("#{m}__sr_v", m) }

# Method の値の代わりに置くオブジェクト（harness/source_rewrite_methods.rb）の `==`・`hash` は、意味論では対象外で止まる
%w[Method__sr_object Unbound__sr_object].each do |name|
  c = Object.const_set(name, Class.new)
  %i[== eql? hash].each { |m| c.define_method(m) { |*| __sr_out_of_model("Method##{m}") } }
end

# 代わりの Fiber（harness/source_rewrite_fibers.rb）は、CRuby では本物を開き直したクラスになる。残っている本物のメソッドのうち、
# `raise` は中の `raise` がそれを呼ばないように消し、文字列にするものと `Fiber.yield` は、意味論と同じように対象外で止める
def Fiber.method_added(name)
  return unless name == :__sr_library

  remove_method(:raise)
  define_method(:to_s) { __sr_out_of_model("Fiber#to_s") }
  define_singleton_method(:yield) { |*| __sr_out_of_model("Fiber.yield") }
end

# 状態が 1 の終わり（harness/source_rewrite_exit.rb の `__sr_quit`）は、受け取られない SystemExit で終わる。意味論の終了の状態は 1 だが、
# CRuby の SystemExit はメッセージだけだと 0 になるので、1 を渡す
SystemExit.prepend(Module.new do
  def initialize(*args) = super(*(args.size == 1 && ("exit".eql?(args[0]) || :exit.equal?(args[0])) && caller_locations(1, 6).any? { _1.label.end_with?("__sr_quit") } ? [1, "exit"] : args))
end)

# 自作の `step` と名前が重なるときの印（harness/source_rewrite_builtin_keywords.rb）
class Numeric
  def __sr_kw_step(*kw, &b) = step(**kw.each_slice(2).to_h, &b)
end
