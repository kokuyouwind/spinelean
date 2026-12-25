# frozen_string_literal: true

# Time を継承したクラス・値として渡す Time・`class Time` の開き直しのランダムな差分テスト（docs/decisions/2026-12-25-time-classes.md）。
#
#   $CRUBY harness/time_class_check.rb [--seed N] [--count N]
#
# Time を継承したクラスを1〜3つ作り、Time のメソッドを super つき・なしで定義し直す。それぞれのクラスから、文面に名前のあるクラスと、
# 配列や引数から来たクラスの両方で Time を作り、クラス・インスタンス変数・表示・比べ方・写しを見る。手で書いた例（time_class_cases.rb）も比べる。

require_relative "random_compare"
require_relative "time_class_cases"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/time_class_check.rb [--seed N] [--count N]"
  end
end

class TimeClassProgram
  NAMES = %w[Stamp Event Tick].freeze
  ZONES = ['"+09:00"', '"-03:30"', '"UTC"', "3600"].freeze
  SECONDS = [0, 1, -1, 86_400, 951_782_400, 1_709_164_800, 1.5, -0.25].freeze
  LOCAL_ZONES = [0, 32_400, -12_600].freeze
  # 継承したクラスが定義し直すメソッド。変数の名前は、代わりのクラスの中の変数とぶつかりうるものも選ぶ
  OVERRIDES = [
    "def to_s = \"<\#{super}>\"", "def to_s = \"own \#{year}\"", "def inspect = \"#<own \#{super}>\"", "def inspect = \"#<\#{self.class} \#{to_i}>\"",
    "def hour = super + 100", "def month = 1", "def year = super - 1", "def zone = \"ZZ\"", "def zone = super || \"none\"", "def utc_offset = 60",
    "def <=>(other) = other.to_i <=> to_i", "def ==(other) = other.is_a?(Time) && to_i == other.to_i", "def +(x) = self.class.at(super)", "def -(x) = :minus",
    "def to_i = 5", "def strftime(f) = \"[\" + super + \"]\"", "def utc = :none", "def round(*a) = super.to_i",
    "def getlocal(*a)\n    r = super\n    r.n = 9\n    r\n  end",
    "def localtime(z = \"+01:00\")\n    super(z)\n    self\n  end", "def monday? = :monday", "def getutc = self.class.at(to_i + 1).utc"
  ].freeze
  OWN = [
    "def later(x) = self + x", "def next_day = self.class.at(to_i + 86_400)", "def stamp = strftime(\"%F %T\")", "def bump\n    @n = (@n || 0) + 1\n    self\n  end",
    "def earlier?(o) = self < o", "def copy = dup"
  ].freeze
  MAKERS = [
    "def self.build(*xs) = new(*xs)", "def self.epoch = at(0)", "def self.tagged(x, n)\n    t = at(x)\n    t.n = n\n    t\n  end", "def self.at(x) = super(x + 1)",
    "def self.utc(*xs)\n    t = super(*xs)\n    t.n = 1\n    t\n  end", "class << self\n    def first_day(y) = utc(y, 1, 1)\n    alias_method :from, :at\n  end"
  ].freeze
  INITS = [
    "def initialize(y, m = 1)\n    super(y, m, 1, 0, 0, 0, \"+00:00\")\n    @n = y\n  end", "def initialize(*xs)\n    super\n    @n = xs.size\n  end",
    "def initialize(x)\n    super(2000, x, 3)\n    @s = x\n  end"
  ].freeze
  REOPENS = [
    "def quarter = (month - 1) / 3 + 1", "def self.noon(y) = utc(y, 6, 15, 12)", "class << self\n    alias_method :old_at, :at\n    def day(n) = at(n * 86_400)\n  end",
    "def label(x = :time) = [x, self.class]"
  ].freeze
  READS = %w[to_i year month hour min zone utc_offset utc? to_s inspect class n monday? class.name frozen?].freeze

  # クラスの名前を、文面からわからない値から取り出す
  NAMED = [
    "KINDS[I].name.size", "KINDS.map(&:name)", "KINDS.map(&:to_s).join(\"/\")", "\"\#{KINDS[I]}\".downcase", "KINDS[I].to_s + \"!\"", "format(\"%s:%d\", KINDS[I], 3)",
    "KINDS[I].inspect.size", "make(KINDS[I], 1).class.name[0]", "KINDS[I].name == \"Time\"", "KINDS.to_h { |k| [k.name, k] }", "KINDS.index(Time)", "[KINDS[I]].to_h { |k| [k, 1] }"
  ].freeze

  def initialize(rng)
    @rng = rng
  end

  def source
    head = @rng.rand(2).zero? ? "" : "# input: {\"zone\": #{pick(LOCAL_ZONES)}}\n"
    @classes = NAMES.first(1 + @rng.rand(3))
    @ups = @classes.each_with_index.to_h { |c, i| [c, i.zero? || @rng.rand(2).zero? ? "Time" : @classes[@rng.rand(i)]] }
    @bodies = @classes.to_h { |c| [c, body] }
    @reopen = @rng.rand(3).zero? ? some(REOPENS, 2) : []
    head + (@reopen.empty? ? "" : "class Time\n  #{@reopen.join("\n  ")}\nend\n") + @classes.map { |c| klass(c) }.join +
      "def show\n  puts yield.inspect\nrescue ArgumentError, TypeError, NoMethodError => e\n  puts e.class, e.message\nend\n" \
      "KINDS = [Time, #{@classes.join(", ")}]\ndef make(k, *xs) = k.at(*xs)\n" + Array.new(10) { "show { #{statement} }\n" }.join
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def some(xs, most) = xs.shuffle(random: @rng).first(@rng.rand(most + 1)).uniq { |x| x[/\Adef \S+/] }

  # 自作の `==` があると、読めないファイルが多いので少なくする
  def body = some(@rng.rand(5).zero? ? OVERRIDES : OVERRIDES.reject { _1.start_with?("def ==") }, 3) + some(OWN, 3) + some(MAKERS, 2) + (@rng.rand(4).zero? ? [pick(INITS)] : [])

  def klass(c) = "class #{c} < #{@ups[c]}\n  attr_accessor :n\n  #{@bodies[c].join("\n  ")}\nend\n"

  def line(c) = c == "Time" ? [] : [c, *line(@ups[c])]

  def has?(c, word) = line(c).any? { |k| @bodies[k].any? { |d| d.include?(word) } }

  def time(c = nil)
    c ||= pick(["Time", *@classes, *@classes])
    r = case @rng.rand(8)
        when 0 then "#{c}.at(#{pick(SECONDS)}).utc"
        when 1 then "#{c}.utc(#{pick([2024, 1999])}, #{1 + @rng.rand(12)}, #{1 + @rng.rand(28)})"
        when 2 then "KINDS[#{1 + @rng.rand(@classes.size)}].at(#{pick(SECONDS)})"
        when 3 then "make(#{c}, #{pick(SECONDS)})"
        when 4 then "KINDS.map { |k| k.at(#{pick(SECONDS)}) }[#{@rng.rand(@classes.size + 1)}]"
        when 5 then has?(c, "def initialize") ? "#{c}.new(#{1 + @rng.rand(12)})" : "#{c}.new(#{pick([2024, 1970])}, #{1 + @rng.rand(12)}, 5, 6, 7, 8, #{pick(ZONES)})"
        when 6 then has?(c, "def self.at") ? "#{c}.at(3)" : "#{c}.at(#{pick(SECONDS)}, in: #{pick(ZONES)})"
        else "#{c}.at(#{time_plain})"
        end
    @rng.rand(6).zero? ? "#{r}.#{pick(%w[getutc getlocal dup clone round])}" : r
  end

  def time_plain = "#{pick(["Time", *@classes])}.at(#{pick(SECONDS)})"

  def made(c)
    own = line(c).flat_map { |k| @bodies[k] }
    ms = own.filter_map { |d| { "def self.build" => "epoch_or_build", "def self.epoch" => "epoch", "def self.tagged" => "tagged(60, :t)", "class << self" => "first_day(2001)" }.find { |k, _| d.start_with?(k) }&.last }
    m = pick(ms.empty? ? ["at(7)"] : ms)
    m == "epoch_or_build" ? (has?(c, "def initialize") ? "build(4)" : "build(2001, 2, 3)") : m
  end

  def statement
    case @rng.rand(13)
    when 12 then pick(NAMED).sub("[I]", "[#{@rng.rand(@classes.size + 1)}]")
    when 0, 1, 2 then "#{time}.#{pick(READS)}"
    when 3 then "#{time} #{pick(%w[== < <=> - > eql?])} #{time}".sub(/ eql\? (.*)/, ".eql?(\\1)")
    when 4 then "[#{time}, #{time}].#{pick(["max.to_i", "sort.map(&:class)", "map(&:class)", "itself", "min.inspect", "uniq.size"])}"
    when 5 then "(#{time} #{pick(%w[+ -])} #{pick([1, 0.5])}).#{pick(%w[class inspect to_i])}"
    when 6 then "case #{time} when #{@classes.last} then 1 when #{@classes.first} then 2 when Time then 3 end"
    when 7 then c = pick(@classes)
                "#{c}.#{made(c)}.#{pick(READS)}"
    when 8 then "[#{pick(@classes)}, KINDS[0], KINDS[1].name, #{pick(@classes)} < Time, #{time}.is_a?(#{pick(["Time", "Comparable", *@classes])})]"
    when 9 then own_call
    when 10 then "{ #{time} => 1 }.keys[0].#{pick(READS)}"
    else "\"\#{#{time}} \#{#{pick(@classes)}}\""
    end
  end

  def own_call
    c = pick(@classes)
    return "#{time}.#{pick(%w[quarter label])}" if @reopen.join.include?("quarter") && @reopen.join.include?("label")

    m = line(c).flat_map { |k| @bodies[k] }.filter_map { |d| { "def later" => "later(5)", "def next_day" => "next_day", "def stamp" => "stamp", "def bump" => "bump.bump.n", "def earlier?" => "earlier?(#{time})", "def copy" => "copy.n" }.find { |k, _| d.start_with?(k) }&.last }
    "#{time(c)}.#{pick(m.empty? ? ["strftime(\"%F %T %z\")"] : m)}"
  end
end

RandomCompare.compare("time-class-check", seed, TIME_CLASS_CASES + Array.new(count) { |i| TimeClassProgram.new(Random.new(seed * 100_000 + i)).source })
