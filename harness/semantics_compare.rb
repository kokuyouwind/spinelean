# frozen_string_literal: true

require "etc"
require "json"
require "open3"
require "optparse"
require_relative "ast"
require_relative "program_input"
require_relative "rewrite_output"

# ランダムに作ったプログラムを CRuby と意味論で動かして、出力を比べる手続き（case_eq_check.rb・pack_check.rb・reflection_check.rb が使う）。
# 読むときに決まる誤りも見つけるため、書き換えの前後ではなく意味論と比べる。途中で対象外になったら、そこまでの出力を比べる。
# CRuby の inspect はロケールで変わり、意味論は UTF-8 のロケールを写すので、C.UTF-8 で動かす。
ENV["LC_ALL"] = "C.UTF-8"
Encoding.default_external = Encoding::UTF_8

module SemanticsCompare
  SEM = File.expand_path("../lean/.lake/build/bin/spinel-sem-run", __dir__)

  module_function

  # 引数 --seed・--count・--jobs を読む
  def options(argv, seed:, count:)
    opts = { seed:, count:, jobs: Etc.nprocessors }
    OptionParser.new do |o|
      opts.each_key { |k| o.on("--#{k} N", Integer) { opts[k] = _1 } }
    end.parse!(argv)
    abort "--count と --jobs は1以上にする" unless opts[:count].positive? && opts[:jobs].positive?
    opts
  end

  # 乱数を渡すとプログラムを返す block で count 本作って比べる。違えば止まる。最後まで比べられたものが least 本に1本より少なくても止まる
  # read は、プログラムの文面を意味論の AST にするもの（読めなければ SpinelAst::Unsupported を起こす）
  READ = ->(source) { SpinelAst.program(source, "semantics_compare") }

  def run(name, opts, least: 4, read: READ)
    abort "#{name}: #{SEM} がありません（make build）" unless File.executable?(SEM)
    rng = Random.new(opts[:seed])
    found = in_processes(Array.new(opts[:count]) { yield(rng) }, opts[:jobs]) { |source| compare(source, read) }
    if (i = found.index { |kind, _| kind == :different })
      puts found[i][1]
      abort "#{name}: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
    end
    counts = found.map(&:first).tally
    counts.default = 0
    abort "#{name}: 比べられたものが少なすぎます（#{counts}）" if counts[:same] * least < opts[:count]
    puts "#{name}: #{opts[:count]} 本を作り、CRuby と意味論で全部同じ #{counts[:same]} 本、途中で対象外 #{counts[:out]} 本（そこまでの出力は同じ）、読めない #{counts[:unread]} 本、CRuby が例外で終わって比べない #{counts[:stopped]} 本"
  end

  def compare(source, read = READ)
    before, status = output(source, source)
    return [:stopped, nil] unless status == 0

    json = ProgramInput.ruby_json(JSON.generate(read.call(source), max_nesting: false), "cruby")
    after, err, done = Open3.capture3("timeout", "-k", "1", "60", SEM, "cruby", stdin_data: json)
    # オブジェクトの番地は、意味論では決まらない（ゼロで写す）
    before, after = [before, after].map { _1.b.gsub(/0x\h{16}/n, "0x") }
    out = err.include?("LeanOutOfModel")
    return [out ? :out : :same, nil] if out ? before.b.start_with?(after.b) : done.success? && before.b == after.b

    [:different, [source, "--- 書き換えた後", SourceRewrite.apply(source), "--- CRuby", before, "--- 意味論（終了ステータス #{done.exitstatus}）", after, err]]
  rescue SpinelAst::Unsupported
    [:unread, nil]
  end
end
