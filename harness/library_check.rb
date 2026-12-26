#!/usr/bin/env ruby
# frozen_string_literal: true

# `require` の値と、`require "date"` の Date のランダムな差分テスト（CRuby と意味論。docs/decisions/2026-12-25-require-date.md）。
# CRuby では本物の date を読み込む。`require` の値は起動してからの順で変わるので、CRuby は1本ごとに起動する。
#
#   $CRUBY harness/library_check.rb [--seed N] [--count N] [--kind date|require]

require "etc"
require "json"
require "optparse"
require "tmpdir"
require_relative "ast"
require_relative "runners"
require_relative "rewrite_output"

class LibraryProgram
  def initialize(rng, kind)
    @rng = rng
    @kind = kind
  end

  def source = [*send(@kind || pick(%i[date date require])), ""].join("\n")

  private

  def pick(list) = list[@rng.rand(list.size)]
  def flip(a, b = "") = @rng.rand(2).zero? ? a : b
  def guard(line) = "begin; #{line}; rescue StandardError, LoadError => e; puts e.class, e.message; end"

  # --- date ---

  # 暦の変わり目・年の終わり・うるう日・紀元前に寄せる
  def civil
    case @rng.rand(6)
    when 0 then [1582, 10, pick([4, 15, 10, 5, 14, -1])]
    when 1 then [pick([1900, 2000, 2024, 2023, 1500, 0, -1, -4]), 2, pick([28, 29, -1, 30])]
    when 2 then [@rng.rand(1990..2040), pick([1, 12, -1]), pick([1, 2, 3, 29, 30, 31, -1, -3])]
    when 3 then [@rng.rand(-5000..5000), @rng.rand(1..12), @rng.rand(1..31)]
    when 4 then [@rng.rand(1..99), @rng.rand(1..12), @rng.rand(1..28)]
    else [@rng.rand(1800..2200), @rng.rand(-13..13), @rng.rand(-32..32)]
    end
  end

  def made
    case @rng.rand(12)
    when 0..5 then "Date.#{flip("new", "civil")}(#{civil.join(", ")}#{pick(["", "", "", ", Date::GREGORIAN", ", Date::JULIAN", ", Date::ENGLAND", ", 2298874", ", 1"])})"
    when 6 then "Date.jd(#{pick([@rng.rand(-3000..3_000_000), 2_299_160, 2_299_161, 0])})"
    when 7 then "Date.ordinal(#{civil[0]}, #{pick([1, 60, 365, 366, -1, -366, 278, 0, @rng.rand(1..366)])})"
    when 8 then "Date.commercial(#{pick([civil[0], 2020, 2021, 2026])}, #{pick([1, 52, 53, -1, @rng.rand(-53..53)])}, #{pick([1, 7, -1, 0, @rng.rand(1..7)])})"
    when 9 then "Date.parse(#{format(pick(["%04d-%02d-%02d", "%04d/%02d/%02d", "%04d%02d%02d", "%04d-%d-%d"]), @rng.rand(1000..2999), @rng.rand(1..13), @rng.rand(1..31)).dump})"
    when 10 then "Date.iso8601(#{format("%04d-%02d-%02d", @rng.rand(1000..2999), @rng.rand(1..12), @rng.rand(1..31)).dump})"
    else "Date.strptime(#{format("%04d/%02d/%02d", @rng.rand(1000..2999), @rng.rand(1..12), @rng.rand(1..31)).dump}, \"%Y/%m/%d\")"
    end
  end

  FIELDS = %w[jd year month mon day mday wday yday cwday cweek cwyear mjd ld ajd amjd day_fraction start julian? gregorian? leap? to_s inspect iso8601 xmlschema asctime ctime httpdate
              rfc2822 rfc822 rfc3339 infinite? sunday? monday? saturday? succ next next_day prev_day next_month prev_month next_year prev_year italy england julian gregorian new_start to_date].freeze
  DIRECTIVES = %w[%Y %C %y %m %d %e %j %H %M %S %k %I %l %L %N %u %w %G %g %V %U %W %s %Q %B %b %h %A %a %p %P %z %Z %F %D %x %T %X %R %r %c %v %n %t %% %-d %-m %_m %^a %^B %0e %-j %_d %-y %-H].freeze

  def count = pick([0, 1, -1, 7, 30, -31, 365, 1000, -5000, @rng.rand(-800..800)])

  def date
    ds = %w[a b c]
    d = -> { pick(ds) }
    lines = Array.new(6) do
      case @rng.rand(12)
      when 0, 1 then "p #{Array.new(4) { "#{d.call}.#{pick(FIELDS)}" }.join(", ")}"
      when 2 then "puts #{d.call}.strftime(#{Array.new(5) { pick(DIRECTIVES) }.join(pick([" ", "|", "x"])).dump})"
      when 3 then "p #{d.call} + #{count}, #{d.call} - #{count}, #{d.call} - #{d.call}, (#{d.call} - #{d.call}).to_i"
      when 4 then "p #{d.call} #{flip(">>", "<<")} #{count}"
      when 5 then "p #{d.call}.#{pick(%w[next_day prev_day next_month prev_month next_year prev_year])}(#{count})"
      when 6 then "p #{d.call} <=> #{d.call}, #{d.call} == #{d.call}, #{d.call} < #{d.call}, #{d.call} === #{d.call}, #{d.call}.eql?(#{d.call}), #{d.call} == 1, #{d.call}.between?(#{d.call}, #{d.call})"
      when 7 then "x = #{d.call}; x.#{pick(["upto(x + #{@rng.rand(0..3)})", "downto(x - #{@rng.rand(0..3)})", "step(x + #{@rng.rand(0..20)}, #{pick([1, 3, 7])})", "step(x - 9, -4)"])} { |y| puts y }"
      when 8 then "p [#{d.call}, #{d.call}, #{d.call}].#{pick(%w[sort min max uniq.size sort.reverse minmax])}"
      when 9 then "case #{d.call}; in { year:, month: 1..6 => m } then p [year, m]; in { day: } then p day; end"
      when 10 then "x = #{d.call}; r = (x..x + #{@rng.rand(0..5)}); p r.to_a.size, r.include?(#{d.call}), r.cover?(x + 1), r.map(&:day)"
      else "p({ #{d.call} => 1, #{d.call} => 2 }.size, { #{d.call} => 3 }[#{d.call}])"
      end
    end
    asks = Array.new(2) { "p Date.#{pick(%w[valid_date? valid_civil?])}(#{civil.join(", ")}), Date.valid_ordinal?(#{civil[0]}, #{pick([366, 365, -366, 0])}), Date.valid_commercial?(#{civil[0]}, #{pick([53, -53, 1])}, #{@rng.rand(-8..8)}), Date.#{pick(%w[leap? gregorian_leap? julian_leap?])}(#{civil[0]})" }
    ["require \"date\"", *ds.map { |v| "#{v} = begin; #{made}; rescue Date::Error => e; puts e.message; Date.new(#{@rng.rand(1500..2100)}, #{@rng.rand(1..12)}, #{@rng.rand(1..28)}); end" }, "puts a, b, c", *lines.map { |l| guard(l) }, *asks]
  end

  # --- require ---

  LIBRARIES = %w[set monitor json stringio strscan ostruct date time timeout delegate forwardable tmpdir tempfile fileutils etc no/such no_such_library].freeze

  def require
    names = Array.new(3) { pick(LIBRARIES) }
    lines = Array.new(5) do
      n = pick(names)
      case @rng.rand(8)
      when 0, 1 then "p require(\"#{n}\")"
      when 2 then "x = require \"#{n}\"; p x"
      when 3 then "p((require \"#{n}\") ? 1 : 2)"
      when 4 then "def ask(n) = require(n); p ask(\"#{n}\"), ask(\"#{pick(names)}\")"
      when 5 then "#{names.uniq.inspect}.each { |n| begin; p [n, require(n)]; rescue LoadError => e; p e.message; end }"
      when 6 then "begin; require \"#{n}\"; puts :ok; rescue LoadError => e; p e.message, e.path; end"
      else "require \"#{n}\" if #{flip("true", "false")}"
      end
    end
    [flip("require \"#{pick(LIBRARIES.first(8))}\""), *lines.map { |l| l.start_with?("require", "def", "begin") ? l.sub(/\Arequire/, "require") : guard(l) }]
  end
end

def compare_library(source, dir)
  file = File.join(dir, "#{Process.pid}.rb")
  File.write(file, source)
  begin
    ast = SpinelAst.program(source, file)
  rescue SpinelAst::Unsupported
    return [:unread, nil]
  end
  want = run_process([CRUBY, file], env: { "LC_ALL" => "C.UTF-8" })
  got = run_lean(JSON.generate(ast, max_nesting: false), "cruby", timeout: 60)
  return [:stopped, nil] if got.exc == "LeanOutOfModel" && want.stdout.start_with?(got.stdout)

  same = got.stdout == want.stdout && (got.status == 0) == (want.status == 0) && got.exc == want.exc
  same ? [:same, nil] : [:different, "#{source}\nCRuby: #{want.stdout}#{want.exc}\n意味論: #{got.stdout}#{got.exc}"]
end

if $PROGRAM_NAME == __FILE__
  opts = { seed: 1, count: 200 }
  OptionParser.new do |o|
    o.on("--seed N", Integer) { opts[:seed] = _1 }
    o.on("--count N", Integer) { opts[:count] = _1 }
    o.on("--kind KIND", %w[date require]) { opts[:kind] = _1.to_sym }
  end.parse!
  rng = Random.new(opts[:seed])
  sources = Array.new(opts[:count]) { LibraryProgram.new(rng, opts[:kind]).source }
  bad = sources.find { !Prism.parse(_1).success? }
  abort "library-check: 作ったプログラムに文法の誤りがあります\n#{bad}" if bad
  found = Dir.mktmpdir { |dir| in_processes(sources) { |x| compare_library(x, dir) } }
  tally = found.map(&:first).tally
  tally.default = 0
  puts "library-check: #{sources.size} 本: 一致 #{tally[:same]}、意味論の対象外 #{tally[:stopped]}、読めない #{tally[:unread]}、違い #{tally[:different]}（seed #{opts[:seed]}）"
  failures = found.filter_map { _1[1] }
  puts failures.min_by(&:size) if failures.any?
  abort "library-check: 一致したものが少なすぎます" if tally[:same] < sources.size / 4
  exit 1 if failures.any?
end
