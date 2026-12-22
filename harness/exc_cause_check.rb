# frozen_string_literal: true

# docs/decisions/2026-12-22-exception-cause.md: `$!`・引数のない `raise`・`cause` の読み替えのランダムな差分テスト。
#
# harness/ast.rb は、`$!` をグローバル変数に持って rescue・ensure・loop のところで書き戻す形に読む（信頼する基盤）。
# begin / rescue / else / ensure / retry・`x rescue y`・ブロック・メソッド・loop・catch・while と、break・next・return・throw・
# 例外での抜け方をランダムに入れ子にし、あちこちで `$!` と cause を出力するプログラムを作って比べる。
#   - CRuby と意味論（CRuby モード）
#   - Spinel のバグに当たる形を除いたプログラムを、CRuby・Spinel・意味論（Spinel モード）。除くのは次の形
#       - throw と `loop` の StopIteration で rescue の節を抜ける形、ensure の節を break・next・return で抜ける形
#         （Spinel は `$!` を戻さないことがある。reports/2026-12-22-errinfo-after-throw.md）
#       - loop の中の `raise ..., cause: nil`（Spinel は cause を入れることがある。reports/2026-12-22-loop-raise-cause-nil.md）
#       - 例外のクラスに当たらない rescue の節を通り抜ける形（Spinel は cause を落とす。reports/2026-12-22-unmatched-rescue-drops-cause.md）
# ensure のある begin が2重のところを break・next・return で抜ける形も除く（外側の ensure の節が例外を起こすと、CRuby 4.0.4 は ensure の節を
# もう一度実行する）。意味論の対象外になる形は作らないので、対象外も失敗にする。CRuby が自分のコンパイルの誤りで動かせないプログラム（使われない
# ensure の節の中の break など）は飛ばし、飛ばしすぎたら失敗にする。
#
#   harness/exc_cause_check.rb [件数] [種]

require "etc"
require_relative "runners"

COUNT = Integer(ARGV[0] || 60)
SEED = Integer(ARGV[1] || 20_261_222)
CASES = 6
HEAD = <<~RUBY
  class MyError < StandardError; end
  def show(t)
    puts "\#{t}: \#{$!.inspect}"
  end
  def again
    raise
  end
  def each_two
    yield 1
    yield 2
  end
  def chain(e)
    n = 0
    while e && n < 6
      puts "  \#{e.class} \#{e.message.inspect}"
      e = e.cause
      n += 1
    end
  end
RUBY

class Gen
  # spinel: Spinel でも動かすプログラムか（Spinel のバグに当たる形を作らない）
  def initialize(rng, spinel)
    @rng = rng
    @spinel = spinel
    @n = 0
  end

  def program = HEAD + (0...CASES).map { |i| kase(i) }.join

  def kase(i)
    <<~RUBY
      def case#{i}
        quit = proc { return 0 }
      #{block(3, { ret: true, jump: false, err: nil, same: nil, tag: false, quit: true })}
        :done
      end
      begin
        p case#{i}
      rescue Exception => top
        chain(top)
      end
      p $!
    RUBY
  end

  def id = @n += 1

  def pick(xs) = xs[@rng.rand(xs.size)]

  def block(depth, c) = Array.new(1 + @rng.rand(3)) { stmt(depth, c) }.join("\n").gsub(/^/, "  ")

  # c: ret（return を書けるか）・jump（break・next を書けるか）・err（いまの節の変数）・tag（catch の中か）
  #    same（`raise 変数` と書ける、いまの `$!` を受けた節の変数。違う例外を raise する形は、cause が nil なら意味論の対象外）
  #    ens（ensure のある begin の中か）・loop（loop の中か）
  #    quit（メソッドで作った proc の return で抜けられるか。rescue・ensure のある begin の本体と ensure の中からは意味論の対象外）
  def stmt(depth, c)
    kinds = %i[show show raise raise]
    kinds += %i[begin begin begin modifier while] if depth.positive?
    kinds += %i[each loop] if depth.positive?
    kinds << :catch if depth.positive? && !@spinel
    kinds << :quit if c[:quit]
    kinds << :jump if c[:jump] || c[:ret] || c[:tag]
    send(:"s_#{pick(kinds)}", depth, c)
  end

  def s_show(_depth, _c) = pick(["show(#{id})", "p $!", "p [#{id}, $! && $!.cause]"])

  # 半分の確率で例外を起こす文（いつも起こすと、あとの文が動かない）
  def s_raise(_depth, c)
    m = "\"m#{id}\""
    forms = ["raise #{m}", "raise MyError, #{m}", "raise MyError", "raise TypeError.new(#{m})", "1 / 0", "Integer(#{m})", "[].fetch(#{id})", "again", "raise",
             "raise #{m}, cause: KeyError.new(#{m})"]
    forms << "raise IOError, #{m}, cause: nil" unless @spinel && c[:loop]
    forms << "begin; raise #{m}, cause: KeyError.new(#{m}); rescue => s#{@n}; end; raise s#{@n}"
    forms << "raise #{c[:same]}" if c[:same]
    forms += ["raise IndexError, #{m}, cause: #{c[:err]}"] if c[:err]
    f = pick(forms)
    @rng.rand(3).zero? ? "#{f} if #{id} < 0" : f
  end

  def s_begin(depth, c)
    e = "e#{id}"
    t = "t#{id}"
    kind = @rng.rand(4)
    ens = kind.zero? || @rng.rand(3).zero?
    c = c.merge(c[:ens] ? { ret: false, jump: false } : { ens: true }) if ens
    s = +"#{t} = 0\nbegin\n#{block(depth - 1, c.merge(quit: false))}\n"
    unless kind.zero?
      ref = pick([" => #{e}", " => #{e}", ""])
      cls = pick(@spinel ? ["", " StandardError"] : ["", " MyError, ZeroDivisionError", " StandardError"])
      inner = c.merge(err: ref.empty? ? c[:err] : e, same: ref.empty? ? nil : e, quit: c[:quit] && !ens)
      retry_ = @rng.rand(5).zero? ? "  #{t} += 1\n  retry if #{t} < 2\n" : ""
      s << "rescue#{cls}#{ref}\n#{retry_}#{block(depth - 1, inner)}\n"
      s << "else\n#{block(depth - 1, c.merge(quit: false))}\n" if @rng.rand(4).zero?
    end
    inner = c.merge(same: nil, quit: false)
    s << "ensure\n#{block(depth - 1, @spinel ? inner.merge(ret: false, jump: false) : inner)}\n" if ens
    s << "end"
  end

  def s_modifier(_depth, _c)
    pick(["p((Integer(\"q#{id}\") rescue $!.message))", "p((again rescue [$!, $!.cause]))", "x = (1 / 0 rescue show(#{id}))"])
  end

  def s_while(depth, c)
    i = "i#{id}"
    "#{i} = 0\nwhile #{i} < 2\n  #{i} += 1\n#{block(depth - 1, c.merge(jump: !c[:ens]))}\nend"
  end

  def s_each(depth, c) = "#{pick(%w[each_two [1,2].each])} do |v#{id}|\n#{block(depth - 1, c.merge(jump: !c[:ens], same: nil))}\nend"

  def s_loop(depth, c)
    last = @spinel ? "break" : pick(["break", "raise StopIteration"])
    i = "i#{id}"
    "#{i} = 0\nloop do\n  #{i} += 1\n  break if #{i} > 2\n#{block(depth - 1, c.merge(jump: !c[:ens], same: nil, loop: true))}\n  #{last}\nend"
  end

  def s_catch(depth, c) = "catch(:t) do\n#{block(depth - 1, c.merge(jump: false, ret: false, tag: true, same: nil))}\nend"

  def s_quit(_depth, _c) = "quit.call if #{@rng.rand(2)} == 0"

  def s_jump(_depth, c)
    forms = []
    forms += %w[break next] if c[:jump]
    forms << "return #{id}" if c[:ret]
    forms << "throw :t" if c[:tag]
    "#{pick(forms)} if #{@rng.rand(2)} == 0"
  end
end

# CRuby 4.0.4 のコンパイラの誤り（`argument stack underflow`）で動かなかったか
def cruby_compile_bug?(r) = r.stdout.start_with?("-- raw disasm")

def compare(name, a, b)
  return true if a.stdout == b.stdout && a.status == b.status && a.exc == b.exc

  puts "FAIL #{name}\n  CRuby  #{a.show}\n  other  #{b.show}"
  false
end

dir = File.join(ROOT, "build", "exc-cause-check")
FileUtils.mkdir_p(dir)
queue = Queue.new
COUNT.times { |i| queue << i }
bad = Queue.new
skipped = Queue.new
ast_lock = Mutex.new # SpinelAst は読んでいる途中の状態をモジュールに持つ
Array.new([Etc.nprocessors, 4].min) do
  Thread.new do
    until queue.empty?
      i = queue.pop(true) rescue break
      spinel = i.odd?
      src = File.join(dir, "case#{i}.rb")
      File.write(src, Gen.new(Random.new(SEED + i), spinel).program)
      cruby = run_cruby(src, timeout: 20)
      if cruby_compile_bug?(cruby)
        skipped << i
        next
      end
      json = ast_lock.synchronize { JSON.generate(SpinelAst.program(File.read(src), src)) }
      ok = compare("#{src} 意味論（CRuby モード）", cruby, run_lean(json, "cruby", timeout: 20))
      if spinel
        ok &= compare("#{src} 意味論（Spinel モード）", cruby, run_lean(json, "spinel", timeout: 20))
        ok &= compare("#{src} Spinel", cruby, run_spinel(src, dir, timeout: 20))
      end
      bad << i unless ok
    end
  end
end.each(&:join)

abort "exc-cause-check: #{bad.size} / #{COUNT} 件が不一致（種 #{SEED}）" unless bad.empty?
abort "exc-cause-check: CRuby が動かせないプログラムが多すぎる（#{skipped.size} / #{COUNT} 件）" if skipped.size > COUNT / 5
puts "exc-cause-check: #{COUNT - skipped.size} 件（1件に #{CASES} 個のメソッド）で CRuby・Spinel・意味論が一致（種 #{SEED}）"
