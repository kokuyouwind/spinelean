# frozen_string_literal: true

require "etc"
require "json"
require "open3"
require "optparse"
require_relative "ast"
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

  # 乱数を渡すとプログラムを返す block で count 本作って比べる。違えば止まる
  def run(name, opts)
    abort "#{name}: #{SEM} がありません（make build）" unless File.executable?(SEM)
    rng = Random.new(opts[:seed])
    queue = Queue.new
    opts[:count].times { |i| queue << [i, yield(rng)] }
    queue.close
    counts = Hash.new(0)
    lock = Mutex.new
    Array.new(opts[:jobs]) {
      Thread.new do
        while (i, source = queue.pop)
          kind, report = compare(source)
          lock.synchronize do
            counts[kind] += 1
            next unless kind == :different

            puts report
            abort "#{name}: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
          end
        end
      end
    }.each(&:join)
    abort "#{name}: 比べられたものが少なすぎます（#{counts}）" if counts[:same] * 4 < opts[:count]
    puts "#{name}: #{opts[:count]} 本を作り、CRuby と意味論で全部同じ #{counts[:same]} 本、途中で対象外 #{counts[:out]} 本（そこまでの出力は同じ）、読めない #{counts[:unread]} 本、CRuby が例外で終わって比べない #{counts[:stopped]} 本"
  end

  def compare(source)
    before, status = output(source)
    return [:stopped, nil] unless status == 0

    json = JSON.generate(SpinelAst.program(source, "semantics_compare"), max_nesting: false)
    after, err, done = Open3.capture3("timeout", "-k", "1", "60", SEM, "cruby", stdin_data: json)
    out = err.include?("LeanOutOfModel")
    return [out ? :out : :same, nil] if out ? before.start_with?(after) : done.success? && before == after

    [:different, [source, "--- 書き換えた後", SourceRewrite.apply(source), "--- CRuby", before, "--- 意味論（終了ステータス #{done.exitstatus}）", after, err]]
  rescue SpinelAst::Unsupported
    [:unread, nil]
  end
end
