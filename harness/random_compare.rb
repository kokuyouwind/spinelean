# frozen_string_literal: true

require "etc"
require "tmpdir"
require_relative "runners"
Encoding.default_external = Encoding::UTF_8

# ランダムに作ったプログラムを CRuby と意味論（CRuby モード）で動かし、最後まで動いたものは Spinel とも、出力を比べる
# （last_match_check.rb・stream_check.rb・file_check.rb・directory_check.rb・io_buffer_check.rb が使う）。fresh: true なら、毎回、新しい空のディレクトリの中で動かす。read_all: true なら、どれも読めるはずのもので、20本に1本より多く読めなければ誤りにする。環境変数 SHOW に other などを入れると、その分類のものの出力を見せる
module RandomCompare
  def self.inside(fresh) = fresh ? Dir.mktmpdir { |d| Dir.chdir(d) { yield } } : yield

  def self.compare(name, seed, sources, fresh: false, limit: 30, read_all: false)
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
          # 乱数か時計を使うなら、CRuby が取り出した値を意味論に渡す
          drawn = SpinelAst.inputs_used(prog).intersect?(%w[$%random $%clock])
          want, input = drawn ? inside(fresh) { run_cruby_recorded(path, input:, timeout: limit) } : [inside(fresh) { run_cruby(path, input:, timeout: limit) }, input]
          # 終わらない再帰は、意味論では時間の上限まで動き続けるので比べない
          next [i, :cut, want.show] if want.exc == "SystemStackError"

          # ディレクトリの並ぶ順は記録できない。乱数を取り出していなければ、決まった2つの列で動かす
          input = input.with(random: nil) if drawn && input.random.empty?
          gots = run_lean_draws(prog, input, "cruby", timeout: 60)
          cuts, ends = gots.partition { _1.exc == "LeanOutOfModel" }
          bad = cuts.find { !want.stdout.start_with?(_1.stdout) } || ends.find { want.to_h != _1.to_h }
          next [i, :bad, "CRuby: #{want.show}\n意味論: #{bad.show}"] if bad
          next [i, :cut, cuts[0].show] if cuts.any?

          # Spinel の誤りで、届かないデータを待ち続けるプログラムがある（docs/decisions/2026-12-29-stdin-limit-env-replace.md）
          native = inside(fresh) { run_spinel(path, build, input:, timeout: 30) }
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
    abort "#{name}: 最後まで比べられたものがありません（#{n}）" unless n[:same]
    abort "#{name}: 読めないものが多すぎます（#{n}）: #{results.find { _1[1] == :unread }[2]}" if read_all && n[:unread].to_i * 20 > sources.size
    puts "#{name}: ok（#{sources.size} 本のうち、3つとも一致 #{n[:same]} 本、CRuby と意味論だけ一致 #{n[:other] || 0} 本、途中で対象外 #{n[:cut] || 0} 本（そこまでは一致）、読めない #{n[:unread] || 0} 本）"
  end

  # 乱数や時計の値をそのまま出力するプログラムを、値を記録しながら CRuby で動かし（harness/random_record.rb）、その値を渡した意味論
  # （CRuby モード）と比べる。渡した列は、ちょうど使い切らなければならない
  def self.recorded(name, seed, sources)
    build = File.join(ROOT, "build", name.tr("-", "_"))
    FileUtils.mkdir_p(build)
    results = Array.new(sources.size)
    queue = Queue.new
    sources.each_index { queue << _1 }
    Array.new([Integer(ENV.fetch("JOBS", Etc.nprocessors.to_s)), 1].max) do
      Thread.new do
        while (i = (queue.pop(true) rescue nil))
          path = File.join(build, "#{seed}_#{i}.rb")
          File.write(path, sources[i])
          results[i] = recorded_one(path, sources[i])
        end
      end
    end.each(&:join)

    results.each_with_index do |(kind, why), i|
      puts "#{kind} #{File.join(build, "#{seed}_#{i}.rb")}", why if %i[bad unread].include?(kind) || ENV["SHOW"] == kind.to_s
    end
    n = results.map(&:first).tally
    abort "#{name}: 違う出力か、読めないものがあります（--seed #{seed}）" if n[:bad] || n[:unread]
    abort "#{name}: 最後まで比べられたものが半分もありません" if n[:same].to_i * 2 < sources.size
    puts "#{name}: ok（#{sources.size} 本のうち、CRuby と意味論で一致 #{n[:same]} 本、途中で対象外 #{n[:cut].to_i} 本（そこまでは一致））"
  end

  def self.recorded_one(path, source)
    prog = SpinelAst.program(source, path)
    want, input = run_cruby_recorded(path, input: ProgramInput.lines(path).first, timeout: 30)
    got = run_lean_input(prog, input, "cruby", timeout: 60)
    return [want.stdout.start_with?(got.stdout) ? :cut : :bad, "CRuby: #{want.show}\n意味論: #{got.show}"] if got.exc == "LeanOutOfModel"
    return [:bad, "CRuby: #{want.show}\n意味論: #{got.show}"] if got.to_h != want.to_h

    %i[random clock].each do |k|
      list = input.public_send(k)
      return [:bad, "#{k} の列が余っています（#{list.size} 個）"] if list.any? && run_lean_input(prog, input.with(k => list[..-2]), "cruby", timeout: 60).exc != "LeanOutOfModel"
    end
    [:same, nil]
  rescue SpinelAst::Unsupported => e
    [:unread, e.message]
  end
end
