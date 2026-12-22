# Ruby が値に暗黙に問い合わせるメソッドの名前を、固定した CRuby で実測する（harness/tables_check.rb が何も読み込んでいない
# CRuby で起動する。docs/decisions/2026-12-04-receiverless-calls.md）。
#
# トップレベルの def は Object の private メソッドになる。CRuby の内部は、変換やフック（`to_ary`・`to_str`・`coerce`・`each`・
# `succ` など）を「その値が応答すれば呼ぶ」形で問い合わせ、private でも呼ぶので、同じ名前をトップレベルに定義すると、
# その名前を持たないクラスの値（Integer・nil・ユーザーのクラスのオブジェクトなど）の挙動が変わる。
#
# ここでは Object に `respond_to_missing?`（いつも false）と `method_missing`（記録して super）を置き、組み込みの操作を
# 値と引数の組み合わせで総当たりして、「持っていないのに問い合わせられた名前」を集める。この2つは既定と同じ結果を返すので、
# 操作の挙動は変えない。問い合わせに応答したときだけ先に進む問い合わせ（`begin` に応答したあとの `end` など）は見えないが、
# 手前の名前を定義できなければ届かない。メソッドの表を直接引く問い合わせ（`&obj` の `to_proc`）も見えない（TOP_RESERVED に手で入れてある）。
#
#   $CRUBY harness/implicit_calls_probe.rb [名前 ...]
#     引数の名前（harness/ast.rb がレシーバつきで読むメソッド）だけを呼ぶ。引数がなければ、値の public なメソッドを全部呼ぶ
#   出力: 1行に「名前<TAB>最初に問い合わせた操作」

# CRuby は正規化のライブラリを最初の `unicode_normalize` で読み込み、読み込みの仕組みが `load_iseq`・`translate` に応答するかを尋ねる。
# 値への問い合わせではなく、同じ名前をトップレベルに定義しても呼ばれない（tests/programs/unicode_normalize_loader_names.rb）ので、
# 記録を始める前に読み込んでおく
"\u00e9".unicode_normalize

$probed = {}
$op = nil

class Object
  private

  def respond_to_missing?(name, _priv)
    $probed[name] ||= $op if $op
    false
  end

  def method_missing(name, *args, &blk)
    $probed[name] ||= $op if $op
    super
  end
end

require "timeout"

class Stop < Exception; end

SK = Struct.new(:zz_a, :zz_b)
DK = Data.define(:zz_a, :zz_b)

class Plain
  def initialize
    @x = 1
  end
end

class Cmp
  include Comparable
  attr_reader :zz_n

  def initialize(n)
    @zz_n = n
  end

  def <=>(other)
    other.is_a?(Cmp) ? zz_n <=> other.zz_n : nil
  end
end

class Enu
  include Enumerable

  def initialize(xs)
    @xs = xs
  end

  def each
    @xs.each { |x| yield x }
    self
  end
end

# 値を作る手続きの並び（操作が値を書き換えるので、使うたびに作り直す）。自前の名前と文字列は `zz` で始め、
# 名前で呼ぶ操作（`inject(:zz_a)`・`public_send("zz")`）が記録した名前を結果から除けるようにする
MAKERS = [
  -> { 0 }, -> { 1 }, -> { -1 }, -> { 2 }, -> { 3 }, -> { 1.5 }, -> { 0.0 }, -> { -2.5 },
  -> { +"" }, -> { +"zz" }, -> { +"1" }, -> { +"1.5" }, -> { +"%d" }, -> { +"zz_s zz_t" },
  -> { :zz_a }, -> { :zz_b }, -> { nil }, -> { true }, -> { false },
  -> { [] }, -> { [1, 2] }, -> { [[1, 2], [3, 4]] }, -> { [+"zz", +"zy"] }, -> { [nil] }, -> { [1.5, :zz_a] },
  -> { {} }, -> { { 1 => 2 } }, -> { { +"zz" => 1 } }, -> { { zz_a: [1] } },
  -> { (1..3) }, -> { (1...3) }, -> { (1.0..2.0) }, -> { ("a".."c") }, -> { (0..0) },
  -> { proc { |x| x } }, -> { lambda { |x| x } }, -> { proc { |a, b| a } },
  -> { SK.new(1, 2) }, -> { DK.new(1, 2) }, -> { Plain.new }, -> { Cmp.new(1) },
  -> { Enu.new([1, 2]) }, -> { Enu.new([[1, 2], [3, 4]]) },
  -> { RuntimeError.new("zz") }, -> { StopIteration.new }, -> { [1, 2].each }, -> { (1..3).each_slice(2) }, -> { 3.times },
  -> { 10**20 }, -> { -(10**20) }, -> { Float::INFINITY }, -> { Float::NAN }
].freeze
N = MAKERS.size
# 引数を2つ・3つ並べるときに使う値（全部の組み合わせは多すぎる）
SUB2 = [1, 5, 9, 16, 20, 25, 29, 34, 39, 48].freeze # 1, 1.5, "zz", nil, [1, 2], {}, (1..3), proc, Plain, 10**20
SUB3 = [1, 9, 39].freeze # 1, "zz", Plain

# ブロック: 引数の受け方3通り（まとめて・2つに分けて・入れ子に分けて）と、返す値4通り。呼ばれすぎたら抜ける
def blocks
  rets = [-> { nil }, -> { 1 }, -> { [1, 2] }, -> { Plain.new }]
  rets.flat_map do |r|
    n = 0
    tick = -> { (n += 1) > 30 and raise Stop }
    [proc { |*a| tick.call; r.call }, proc { |a, b| tick.call; r.call }, proc { |(a, b), c| tick.call; r.call }]
  end
end

def try(op)
  $op = op
  yield
rescue SignalException
  raise
rescue Exception # rubocop:disable Lint/RescueException
  nil
ensure
  $op = nil
end

names_arg = ARGV.empty? ? nil : ARGV
out = $stdout
err = $stderr
$stdout = File.open(File::NULL, "w")
$stderr = File.open(File::NULL, "w")
$VERBOSE = nil
# 遅い組み合わせを知らせる（PROBE_SLOW=秒）。PROBE_TRACE=秒 なら、その間隔でいまの操作を知らせる
slow = ENV["PROBE_SLOW"]&.to_f
if ENV["PROBE_TRACE"]
  Thread.new do
    loop do
      sleep ENV["PROBE_TRACE"].to_f
      err.puts "now: #{$op}"
    end
  end
end

# 実験用: 総当たりの前に読み込むファイル（harness/implicit_calls_define.rb）
load ENV["PROBE_PRELUDE"] if ENV["PROBE_PRELUDE"]

OPERATORS = %w[+ - * / % ** == != < <= > >= <=> === =~ !~ [] []= << >> & | ^ ~ -@ +@ ! eql? equal? hash].freeze

N.times do |ri|
  recv0 = MAKERS[ri].call
  names = names_arg ? (names_arg + OPERATORS).uniq.select { |m| recv0.respond_to?(m) } : recv0.public_methods.map(&:to_s)
  names.each do |m|
    desc = "#{recv0.class}##{m}"
    t0 = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    call = lambda do |idxs, blk|
      args = idxs.map { |i| MAKERS[i].call }
      try("#{desc}(#{args.map { |a| a.class.to_s }.join(', ')})#{blk ? ' { }' : ''}") { MAKERS[ri].call.public_send(m, *args, &blk) }
    end
    call.call([], nil)
    N.times { |i| call.call([i], nil) }
    SUB2.each { |i| SUB2.each { |j| call.call([i, j], nil) } }
    SUB3.each { |i| SUB3.each { |j| SUB3.each { |k| call.call([i, j, k], nil) } } }
    blocks.each { |b| call.call([], b) }
    SUB2.each { |i| blocks.each { |b| call.call([i], b) } }
    dt = Process.clock_gettime(Process::CLOCK_MONOTONIC) - t0
    err.puts format("%.2fs %s (value %d)", dt, desc, ri) if slow && dt > slow
  end
end

# 構文の形（メソッドの名前を書かない操作）。v・w は値
def y1(v) = yield(v)
def y2(v, w) = yield(v, w)
def blk_arg(&b) = b
FORMATS = %w[%d %i %f %e %g %s %p %x %o %b %c %5.2f %-5s %05d %+d %a %u %X %E %G %B %%].freeze

N.times do |i|
  mk = MAKERS[i]
  cls = mk.call.class
  try("a, b = #{cls}") { a, b = mk.call; [a, b] }
  try("a, (b, c) = 1, #{cls}") { a, (b, c) = 1, mk.call; [a, b, c] }
  try("[*#{cls}]") { [*mk.call] }
  try("yield #{cls} to |a, b|") { y1(mk.call) { |a, b| [a, b] } }
  try("yield #{cls} to |(a, b), c|") { y1(mk.call) { |(a, b), c| [a, b, c] } }
  try("proc { |a, b| }.call(#{cls})") { proc { |a, b| [a, b] }.call(mk.call) }
  try("lambda { |(a, b)| }.call(#{cls})") { lambda { |(a, b)| [a, b] }.call(mk.call) }
  try("[#{cls}].each { |a, b| }") { [mk.call].each { |a, b| [a, b] } }
  try("{ #{cls} => 1 }.each { |(a, b), c| }") { { mk.call => 1 }.each { |(a, b), c| [a, b, c] } }
  try("\"\#{#{cls}}\"") { "a#{mk.call}b" }
  try(":\"\#{#{cls}}\"") { :"zz#{mk.call}" }
  try("puts #{cls}") { puts mk.call }
  try("puts [#{cls}]") { puts [mk.call, [mk.call]] }
  try("print #{cls}") { print mk.call }
  try("p #{cls}") { p mk.call }
  try("raise #{cls}") { raise mk.call }
  try("raise RuntimeError, #{cls}") { raise RuntimeError, mk.call }
  try("raise #{cls}, \"m\"") { raise mk.call, "zz" }
  try("RuntimeError.new(#{cls}).message") { RuntimeError.new(mk.call).message }
  try("rescue #{cls}") do
    begin
      raise "zz"
    rescue mk.call
      1
    end
  end
  try("&#{cls}") { [1, 2].each(&mk.call) }
  try("&#{cls} to a method") { blk_arg(&mk.call) }
  try("!#{cls}") { !mk.call }
  try("#{cls} ? :") { mk.call ? 1 : 2 }
  try("[#{cls}].sort etc.") { [mk.call, mk.call].sort }
  try("[#{cls}].min etc.") { [[mk.call, mk.call].min, [mk.call, mk.call].max, [mk.call, mk.call].uniq, [mk.call, mk.call].sum] }
  try("Hash.new(#{cls})") { Hash.new(mk.call)[1] }
  try("{ #{cls} => 1 }[#{cls}]") { { mk.call => 1 }[mk.call] }
  try("SK.new(#{cls})") { [SK.new(mk.call, 1).to_a, SK.new(mk.call).inspect, DK.new(mk.call, 1).to_h, DK.new(zz_a: mk.call, zz_b: 1).with(zz_a: mk.call)] }
  try("Plain.new(#{cls})") { Plain.new(mk.call) }
  try("Cmp.new(#{cls}) <=>") { [Cmp.new(mk.call) < Cmp.new(mk.call), Cmp.new(mk.call).clamp(Cmp.new(mk.call), Cmp.new(mk.call))] }
  try("Enu.new([#{cls}]) methods") do
    e = Enu.new([mk.call, mk.call])
    [e.to_a, e.sort, e.min, e.max, e.sum, e.uniq, e.tally, e.to_h, e.flat_map { |x| x }, e.zip(e), e.include?(mk.call), e.first, e.first(1),
     e.each_slice(1).to_a, e.each_cons(1).to_a, e.group_by { |x| x }, e.sort_by { |x| x }, e.min_by { |x| x }, e.inject { |a, b| a },
     e.each_with_index.to_a, e.each_with_object([]) { |x, acc| acc }, e.partition { |x| x }, e.minmax, e.reverse_each.to_a, e.count(mk.call)]
  end
  try("loop with #{cls}") { loop { raise StopIteration, mk.call } }
  FORMATS.each do |f|
    try("format(#{f.inspect}, #{cls})") { format(f, mk.call) }
    try("#{f.inspect} % #{cls}") { f % mk.call }
    try("printf(#{f.inspect}, #{cls})") { printf(f, mk.call) }
  end
  try("format(\"%*d\", #{cls}, 1)") { [format("%*d", mk.call, 1), format("%.*f", mk.call, 1.5), format("%<zz_a>d", mk.call), format("%{zz_a}", mk.call)] }
  N.times do |j|
    mw = MAKERS[j]
    cw = mw.call.class
    try("a, b = #{cls}, #{cw}") { a, b = mk.call, mw.call; [a, b] }
    try("yield #{cls}, #{cw} to |a|") { y2(mk.call, mw.call) { |a| a } }
    try("case #{cls} when #{cw}") { case mk.call when mw.call then 1 else 2 end }
    # 文字列の範囲の include?・max は、範囲を端から端までたどることがある（"1".."zz_s zz_t" は 10 億個）ので、時間で切る
    try("(#{cls}..#{cw})") do
      r = (mk.call..mw.call)
      n = 0
      Timeout.timeout(0.05) { [r.first, r.last, r.include?(mk.call), r === mw.call, r.cover?(mk.call), r.size, r.each { (n += 1) > 30 and raise Stop }] }
    end
    try("(#{cls}...#{cw}) methods") do
      r = (mk.call...mw.call)
      n = 0
      Timeout.timeout(0.05) { [r.min, r.max, r.first(2), r.step(1) { (n += 1) > 30 and raise Stop }] }
    end
    try("#{cls}[#{cw}]") { mk.call[mw.call] }
    try("#{cls}[#{cw}] = 1") { mk.call[mw.call] = 1 }
    try("#{cls} && #{cw}") { [mk.call && mw.call, mk.call || mw.call] }
    try("puts #{cls}, #{cw}") { puts mk.call, mw.call }
    try("format(\"%d %s\", #{cls}, #{cw})") { [format("%d %s", mk.call, mw.call), format("%s %f", mk.call, mw.call), format("%-*s|", mk.call, mw.call)] }
    try("#{cls}.is_a?(#{cw})") { mk.call.is_a?(mw.call) }
    try("[#{cls}, #{cw}] ops") { [[mk.call, mw.call].sort, [mk.call, mw.call].min, [mk.call, mw.call].max, [mk.call, mw.call].sum, [mk.call] == [mw.call], [mk.call].include?(mw.call), { mk.call => 1 } == { mw.call => 1 }] }
  end
end

$stdout = out
$probed.select { |k, _| k.to_s.match?(/\A[a-z_][A-Za-z0-9_]*[?!]?\z/) && !k.to_s.start_with?("zz") }
       .sort_by { |k, _| k.to_s }.each { |k, op| puts "#{k}\t#{op}" }
