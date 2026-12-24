# frozen_string_literal: true

# 代わりのクラスで読む Time（strftime・時差・端数・文字列から作る Time など）のランダムな差分テスト
# （docs/decisions/2026-12-25-time-values.md）。
#
#   $CRUBY harness/time_value_check.rb [--seed N] [--count N]
#
# 年・月・日の端、うるう年、エポックの前、秒の端数、時差の端を選んで Time を作り、取り出し・計算・丸め・比較・表示をする。
# 範囲の外の値（13月・60分など）の例外も見る。1本おきに環境の時差を渡し、ローカル時間の Time も作る（docs/decisions/2026-12-25-time-zone-input.md）。

require_relative "random_compare"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/time_value_check.rb [--seed N] [--count N]"
  end
end

class TimeProgram
  SECONDS = [0, -1, 1, 86_399, 86_400, -86_400, 951_782_400, 951_868_799, 1_709_164_800, 1_735_603_200, -62_135_596_800, -62_167_219_201,
             253_402_300_799, 253_402_300_800, -2_208_988_801, 4_611_686_018].freeze
  YEARS = [2024, 2023, 2000, 1900, 1970, 1969, 0, -1, -400, 9999, 10_000, 300].freeze
  ZONES = ['"+09:00"', '"-03:30"', '"+0000"', '"UTC"', '"utc"', '"Z"', '"A"', '"-1159"', '"+23:59:59"', '"+9:00"', '"J"', '"+24:00"', "3600", "-86399", "86400"].freeze
  READS = %w[year month day hour min sec wday yday usec nsec to_i utc? utc_offset zone to_s inspect ctime to_a sunday? iso8601 xmlschema(3) hash.class].freeze
  LETTERS = "YCymBbhdejHkIlMSLNzZAauwGgVUWsnt%cDFvxXrRTpP+".chars.freeze

  LOCAL_ZONES = [0, 32_400, -12_600, 19_815, 50_400, 86_399, -86_399].freeze

  def initialize(rng, local: false)
    @rng = rng
    @local = local
  end

  def source
    (@local ? "# input: {\"zone\": #{pick(LOCAL_ZONES)}}\n" : "") + "def show\n  puts yield.inspect\nrescue ArgumentError, TypeError => e\n  puts e.class, e.message\nend\n" \
      "class Stamp\n  def initialize(t) = @t = t\n  def line(f) = @t.strftime(f)\n  def later(n) = Stamp.new(@t + n)\nend\n" +
      Array.new(12) { "show { #{statement} }\n" }.join
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def second
    case @rng.rand(6)
    when 0 then @rng.rand(-70_000_000_000..300_000_000_000)
    when 1 then pick(["1.5", "-0.25", "1234567.125", "0.1"])
    when 2 then pick(["Rational(7, 2)", "Rational(-1, 4)", "3r"])
    else pick(SECONDS)
    end
  end

  # 端の1つ外の値も、ときどき混ぜる
  def part(range, outside) = @rng.rand(15).zero? ? outside : pick([range.begin, range.end, @rng.rand(range), @rng.rand(range)])

  def civil
    xs = [pick(YEARS), part(1..12, pick([0, 13])), part(1..28, 0), part(0..23, 25), part(0..59, 60), part(0..59, 61)]
    xs[1] = "\"#{pick(%w[jan Feb DEC 08])}\"" if @rng.rand(8).zero?
    xs.first(1 + @rng.rand(6))
  end

  def full = civil.then { |c| c + [1, 1, 0, 0, 0].last(6 - c.size) }

  # 環境の時差の Time
  def local_time
    case @rng.rand(7)
    when 0 then "Time.at(#{second})"
    when 1 then "Time.new(#{civil.join(", ")})"
    when 2 then "Time.#{pick(%w[local mktime])}(#{civil.join(", ")})"
    when 3 then "Time.utc(#{civil.join(", ")}).#{pick(%w[getlocal localtime])}"
    when 4 then "Time.new(#{full.join(", ")}, #{pick(ZONES)}).#{pick(%w[getlocal localtime])}"
    when 5 then "Time.new(\"#{pick(%w[2024-02-29 1969-12-31 0000-01-01 2000-06-15])} #{pick(%w[00:00:00 23:59:59 12:30:45.5])}\")"
    else "Time.at(#{pick(SECONDS)}, #{pick([500, 250_000, 1.5])}, :#{pick(%w[millisecond usec nsec])})"
    end
  end

  def time
    return local_time if @local && @rng.rand(3) > 0

    case @rng.rand(7)
    when 0 then "Time.at(#{second}).utc"
    when 1 then "Time.at(#{second}, in: #{pick(ZONES)})"
    when 2 then "Time.at(#{pick(SECONDS)}, #{pick([500, 250_000, 1.5])}, :#{pick(%w[millisecond usec nsec])}).getlocal(#{pick(ZONES)})"
    when 3 then "Time.utc(#{civil.join(", ")})"
    when 4 then "Time.new(#{full.join(", ")}, #{pick(ZONES)})"
    when 5 then "Time.new(#{full.join(", ")}, in: #{pick(ZONES)})"
    else "Time.new(\"#{pick(%w[2024-02-29 1969-12-31 0000-01-01 2000-06-15])} #{pick(%w[00:00:00 23:59:59 12:30:45.5])}#{pick(["Z", "+09:00", " UTC", " -03:30"])}\")"
    end
  end

  def format
    Array.new(1 + @rng.rand(3)) do
      c = pick(LETTERS)
      width = pick(["", "", "", 4, 6, 12])
      "%#{pick(["", "", "", "-", "0", "^", "_", "#"])}#{width}#{pick(["", ":", "::"]) if c == "z" && width == ""}#{c}"
    end.join(pick(["|", " ", "/"]))
  end

  def statement
    case @rng.rand(9)
    when 0, 1 then "#{time}.strftime(\"#{format}\")"
    when 2 then "#{time}.#{pick(READS)}"
    when 3 then "(#{time} #{pick(%w[+ -])} #{pick([1, 86_400, 0.5, "Rational(1, 4)", -3600])}).inspect"
    when 4 then "#{time}.#{pick(%w[round floor ceil])}(#{@rng.rand(4)})"
    when 5 then "#{time} #{pick(%w[<=> - == <])} #{time}"
    when 6 then "Stamp.new(#{time}).later(#{pick([1, 3600, 86_399])}).line(\"#{format}\")"
    when 7 then "{ #{time} => 1 }.keys[0].#{pick(READS)}"
    else "[#{time}, #{time}].#{pick(["min", "max", "sort.map(&:to_i)", "map { |t| t.month }"])}"
    end
  end
end

RandomCompare.compare("time-value-check", seed, Array.new(count) { |i| TimeProgram.new(Random.new(seed * 100_000 + i), local: i.odd?).source })
