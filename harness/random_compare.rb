# frozen_string_literal: true

require "etc"
require_relative "runners"
Encoding.default_external = Encoding::UTF_8

# ランダムに作ったプログラムを CRuby と意味論（CRuby モード）で動かし、最後まで動いたものは Spinel とも、出力を比べる
# （last_match_check.rb と stream_check.rb が使う）。プログラムに `# input:` の行があれば、その入力を渡す。環境変数 SHOW に other などを入れると、その分類のものの出力を見せる
module RandomCompare
  def self.compare(name, seed, sources)
    build = File.join(ROOT, "build", name.tr("-", "_"))
    FileUtils.mkdir_p(build)
    jobs = [Etc.nprocessors, 4].min
    pipes = Array.new(jobs) do |j|
      r, w = IO.pipe
      pid = fork do
        r.close
        out = sources.each_with_index.filter_map do |s, i|
          next unless i % jobs == j

          path = File.join(build, "#{seed}_#{i}.rb")
          File.write(path, s)
          begin
            input = ProgramInput.lines(path).first
            prog = SpinelAst.program(s, path)
          rescue SpinelAst::Unsupported => e
            next [i, :unread, e.message]
          end
          # 乱数を使うなら、CRuby が取り出した値を意味論に渡す
          drawn = SpinelAst.inputs_used(prog).include?("$%random")
          want, input = drawn ? run_cruby_recorded(path, input:, timeout: 30) : [run_cruby(path, input:, timeout: 30), input]
          got = run_lean_input(prog, input, "cruby", timeout: 60)
          cut = got.exc == "LeanOutOfModel"
          bad = cut ? !want.stdout.start_with?(got.stdout) : want.to_h != got.to_h
          next [i, :bad, "CRuby: #{want.show}\n意味論: #{got.show}"] if bad
          next [i, :cut, got.show] if cut

          native = run_spinel(path, build, input:)
          # Spinel が読めないもの・Spinel のバグは、CRuby との一致だけを見る
          [i, native.to_h == want.to_h ? :same : :other, "CRuby: #{want.show}\nSpinel: #{native.show}"]
        end
        w.write(Marshal.dump(out))
        w.close
        exit!(0)
      end
      w.close
      [pid, r]
    end
    results = pipes.flat_map { |pid, r| Marshal.load(r.read).tap { Process.wait(pid) } }.sort_by(&:first)
    if (i, _, why = results.find { _1[1] == :bad })
      puts sources[i], why
      abort "#{name}: #{i} 本目で違う出力になりました（--seed #{seed}）"
    end
    if ENV["SHOW"]
      results.each { |i, k, why| puts "#{i} #{k} #{why.to_s[0, 700]}" if k.to_s == ENV["SHOW"] }
    end
    n = results.map { _1[1] }.tally
    abort "#{name}: 最後まで比べられたものがありません" unless n[:same]
    puts "#{name}: ok（#{sources.size} 本のうち、3つとも一致 #{n[:same]} 本、CRuby と意味論だけ一致 #{n[:other] || 0} 本、途中で対象外 #{n[:cut] || 0} 本（そこまでは一致）、読めない #{n[:unread] || 0} 本）"
  end
end
