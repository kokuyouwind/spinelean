# frozen_string_literal: true

# harness/locate.rb の自己検査（make check の spinelean-smoke）。
# tests/programs/*.rb を、印を入れたものと入れないもので意味論（両モード）で実行し、印を除いた stdout・終了ステータス・
# 例外のクラスが同じかを確かめる（印を入れても、止まる場所までの動きが変わらないこと）。
# 印の分だけ fuel を多く使うので、元が fuel 切れでなく印を入れたものだけ fuel 切れなら、比べずに数える
#
#   $CRUBY harness/locate_check.rb [FILE.rb ...]

require_relative "runners"
require_relative "locate"

files = ARGV.empty? ? Dir[File.join(ROOT, "tests/programs/*.rb")].sort : ARGV
ok = fuel = 0
bad = []
jobs = Queue.new
files.each { jobs << _1 }
jobs.close
lock = Mutex.new
workers = Array.new(4) do
  Thread.new do
    while (f = jobs.pop)
      rel = File.expand_path(f).delete_prefix("#{ROOT}/")
      src = File.read(f)
      prog, traced = lock.synchronize do
        [SpinelAst.program(src, rel), SpinelLocate.program(src, rel)]
      rescue SpinelAst::Unsupported
        nil
      end
      next unless prog

      %w[cruby spinel].each do |mode|
        a = run_lean(JSON.generate(prog, max_nesting: 0), mode, timeout: 60)
        b = run_lean(JSON.generate(traced, max_nesting: 0), mode, timeout: 60)
        clean, = SpinelLocate.frames(b.stdout)
        lock.synchronize do
          if b.exc == "LeanOutOfFuel" && a.exc != "LeanOutOfFuel"
            fuel += 1
          elsif [clean, b.status, b.exc] == [a.stdout.b, a.status, a.exc]
            ok += 1
          else
            bad << "#{rel} (#{mode}): #{a.show} / 印あり exit=#{b.status} exc=#{b.exc.inspect} stdout=#{clean.inspect}"
          end
        end
      end
    end
  end
end
workers.each(&:join)
bad.each { warn "locate-check: 違う: #{_1}" }
puts "locate-check: #{ok} same, #{fuel} out of fuel only with marks, #{bad.size} differ"
exit 1 unless bad.empty?
