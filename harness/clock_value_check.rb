# frozen_string_literal: true

# 時計の値を外から渡す読み方（docs/decisions/2026-12-25-current-time-input.md）のランダムな差分テスト。
#
#   $CRUBY harness/clock_value_check.rb [--seed N] [--count N]
#
# `Time.now` と `Process.clock_gettime`、プロセス番号と `Process.times` の値をそのまま出力するプログラムを作り、CRuby が読んだ値を記録して意味論に渡す。

require_relative "random_compare"

seed = 1
count = 40
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/clock_value_check.rb [--seed N] [--count N]"
  end
end

class ClockProgram
  ZONES = [0, 32_400, -12_600, 50_400, 19_815].freeze
  OFFSETS = ['"+09:00"', '"-03:30"', '"UTC"', "3600"].freeze
  READS = %w[year month day hour min sec wday yday usec nsec to_i to_f utc? utc_offset inspect to_s].freeze
  UNITS = ["", ", :float_second", ", :float_millisecond", ", :float_microsecond", ", :second", ", :millisecond", ", :microsecond", ", :nanosecond"].freeze

  # 動かすときに決まる時計・単位・番号（library_sources/process.rb）
  IDS = %w[:CLOCK_MONOTONIC :CLOCK_REALTIME :CLOCK_PROCESS_CPUTIME_ID :CLOCK_THREAD_CPUTIME_ID :CLOCK_BOOTTIME :NOPE 0 1 2 1.9 7 10 12 nil true false "x" [1] {} 2**40 2**70
           Process::CLOCK_MONOTONIC Process::CLOCK_BOOTTIME Process::CLOCK_THREAD_CPUTIME_ID Process::CLOCK_MONOTONIC_RAW].freeze
  KINDS = [*UNITS, ", nil", ", :nope", ", 5", ", \"second\"", ", false", ", x: 1", ", [1, nil]", ", { a: 2 }"].freeze
  SIGNALS = %w[0 1 2 6 9 17 29 31 32 64 -1 2.9 nil true "INT" :INT [] 0.0/0 1.0/0 -1.0/0 2**31 2**70].freeze

  def initialize(rng) = @rng = rng

  def source
    return values if @rng.rand(3).zero?

    "# input: {\"zone\": #{pick(ZONES)}}\ndef show = puts(yield.inspect)\nclass Watch\n  def initialize = @t = Time.now\n  def lap = Time.now - @t\nend\n" \
      "t = #{now}\nw = Watch.new\nc = Process.clock_gettime(Process::CLOCK_MONOTONIC)\n" + Array.new(12) { "show { #{statement} }\n" }.join
  end

  # Process と Signal の値
  def values
    pid = pick([true, false])
    "def show\n  puts(yield.inspect)\nrescue SystemCallError, TypeError, ArgumentError, RangeError => e\n  puts e.class, e.message\nend\n" + Array.new(14) { "show { #{process(pid)} }\n" }.join
  end

  private

  def process(pid)
    case @rng.rand(pid ? 8 : 6)
    when 0 then "x = #{pick(IDS)}; Process.clock_gettime(x#{pick(KINDS)})"
    when 1 then "Process.clock_gettime(#{pick(IDS)}#{pick(KINDS)})"
    when 2 then "Process.clock_getres(#{pick(IDS)}#{pick(KINDS)})"
    when 3 then pick(["Process.times.utime", "Process.times.to_a", "(a = Process.times; b = Process.times; b.utime - a.utime)", "Process.times.class", "Process.times.cutime"])
    when 4 then "Signal.signame(#{pick(SIGNALS)})"
    when 5 then pick(["Signal.list", "Signal.list[\"INT\"]", "Signal.list.key(9)", "Signal.signame(9) << \"!\"", "Process::RLIMIT_NOFILE", "[Process::WNOHANG, Process::PRIO_USER]", "Process::RLIM_INFINITY"])
    when 6 then pick(["$$", "Process.pid", "$$ == Process.pid", '"p#{$$}"'])
    else pick(["Process.ppid", "Process.pid - Process.pid"])
    end
  end

  def pick(xs) = xs[@rng.rand(xs.size)]

  def now = pick(["Time.now", "Time.now", "Time.new", "Time.now(in: #{pick(OFFSETS)})", "Time.now.utc", "Time.now.getlocal(#{pick(OFFSETS)})"])

  def clock = "Process.clock_gettime(Process::CLOCK_#{pick(%w[MONOTONIC REALTIME PROCESS_CPUTIME_ID])}#{pick(UNITS)})"

  def statement
    case @rng.rand(9)
    when 0, 1 then "#{now}.#{pick(READS)}"
    when 2 then "#{now}.strftime(\"%F %T.%N %z\")"
    when 3 then "#{now} - t"
    when 4 then "(t + #{pick([1, 86_400, 0.5])} <=> #{now})"
    when 5 then "w.lap"
    when 6 then "Process.clock_gettime(Process::CLOCK_MONOTONIC) - c"
    when 7 then "[#{now}, #{now}].min.nsec"
    else clock
    end
  end
end

RandomCompare.recorded("clock-value-check", seed, Array.new(count) { |i| ClockProgram.new(Random.new(seed * 100_000 + i)).source })
