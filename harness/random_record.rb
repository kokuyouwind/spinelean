# frozen_string_literal: true

# random_value_check.rb と clock_value_check.rb が、CRuby でプログラムを動かすときに `-r` で読み込む。本物の乱数と時計で動かしながら、取り出した値を、代わりの定義
# （harness/library_sources/random.rb）が受け取る 0 以上の整数の列に直し、終わりに環境変数 RANDOM_RECORD のファイルに書く。
# 取り出し方の名前と、同じ種から同じ順に取り出したときに列から取らないことは、代わりの定義と同じにする。
module RandomRecord
  WIDTH = 2**53
  DRAWS = []
  CLOCK = []
  SEEDS = {}
  STATES = {}.compare_by_identity
  class << self
    attr_accessor :main, :busy

    # 記録するときだけ、いちばん外側の呼び出しを見る（shuffle などの中の呼び出しは数えない）
    def outer
      return yield(false) if busy

      self.busy = true
      begin
        yield(true)
      ensure
        self.busy = false
      end
    end

    # 代わりの定義が読む random_number の引数か
    def plain?(xs) = xs.empty? || (xs[0].is_a?(Integer) && xs[0].positive?)

    def start(seed) = SEEDS[seed] ||= {}

    def take(gen, way, values)
      return if values.empty?

      at = gen == :main ? main : STATES[gen]
      unless at.key?(way)
        at[way] = {}
        DRAWS.concat(values)
      end
      gen == :main ? self.main = at[way] : STATES[gen] = at[way]
    end

    def number(gen, x, v, kernel)
      return if v.nil?
      return ranged(gen, x, v) if x.is_a?(Range)

      n = kernel ? x.to_i.abs : x
      return take(gen, "i#{n}", n == 1 ? [] : [v]) if n.is_a?(Integer) && n != 0

      take(gen, "f", [((n.zero? ? v : v / n) * WIDTH).round.then { |k| near(k) { |i| n.zero? ? i / WIDTH.to_f : i / WIDTH.to_f * n }.call(v) }])
    end

    def ranged(gen, r, v)
      lo, hi = r.begin, r.end
      return take(gen, "r#{lo},#{r.exclude_end? ? hi - 1 : hi}", hi - lo == (r.exclude_end? ? 1 : 0) ? [] : [v - lo]) if lo.is_a?(Integer) && hi.is_a?(Integer)

      lo = lo.to_f
      size = hi.to_f - lo
      k = size.zero? ? 0 : ((v - lo) / size * WIDTH).round
      take(gen, "d#{lo},#{hi},#{r.exclude_end?}", [near(k) { |i| i / WIDTH.to_f * size + lo }.call(v)])
    end

    # k の近くで、式の値が v になる整数。なければ、代わりの定義の式が違う
    def near(k, wide = 8, &f) = ->(v) { (k - wide..k + wide).find { |i| i >= 0 && f[i] == v } || abort("random_record: #{v} を作る整数がない") }

    # 並べ替えた添字から、代わりの定義の order に渡す整数
    def order(gen, way, n, picked)
      xs = (0...n).to_a
      ks = picked.each_with_index.map do |v, i|
        j = xs.index(v)
        xs[i], xs[j] = xs[j], xs[i]
        j - i
      end
      take(gen, way, ks.take([n - 1, 0].max))
    end
  end

  self.main = {}

  module Kern
    def rand(*xs) = RandomRecord.outer { |on| super.tap { |v| RandomRecord.number(:main, xs[0] || 0, v, true) if on } }

    def srand(*xs) = RandomRecord.outer { |on| super.tap { RandomRecord.main = xs.empty? ? {} : RandomRecord.start(xs[0].to_i) if on } }
  end

  module Own
    def initialize(*xs)
      super
      STATES[self] = xs.empty? ? {} : RandomRecord.start(xs[0].to_i)
    end

    def rand(*xs) = RandomRecord.outer { |on| super.tap { |v| RandomRecord.number(self, xs[0] || 0.0, v, false) if on } }

    def random_number(*xs) = RandomRecord.outer { |on| super.tap { |v| RandomRecord.number(self, xs[0] || 0.0, v, false) if on && RandomRecord.plain?(xs) } }

    def bytes(n) = RandomRecord.outer { |on| super.tap { |s| RandomRecord.take(self, "b#{n}", s.bytes) if on } }
  end

  module Main
    def random_number(*xs) = RandomRecord.outer { |on| super.tap { |v| RandomRecord.number(:main, xs[0] || 0.0, v, false) if on && RandomRecord.plain?(xs) } }

    def rand(*xs) = RandomRecord.outer { |on| super.tap { |v| RandomRecord.number(:main, xs[0] || 0.0, v, false) if on } }

    def srand(*xs) = RandomRecord.outer { |on| super.tap { RandomRecord.main = xs.empty? ? {} : RandomRecord.start(xs[0].to_i) if on } }
  end

  # 中身によらず、添字の配列を並べ替えたのと同じになる
  module Picks
    def shuffle(random: nil)
      RandomRecord.outer do |on|
        next super(**{ random: }.compact) unless on

        ixs = Array.new(size) { _1 }.shuffle(**{ random: }.compact)
        RandomRecord.order(random || :main, "s#{size}", size, ixs)
        values_at(*ixs)
      end
    end

    def shuffle!(random: nil) = frozen? ? super(**{ random: }.compact) : replace(shuffle(random:))

    def sample(*n, random: nil)
      RandomRecord.outer do |on|
        next super(*n, **{ random: }.compact) if !on || (n.empty? && empty?)

        ixs = Array.new(size) { _1 }.sample(*n, **{ random: }.compact)
        RandomRecord.order(random || :main, n.empty? ? "p#{size}" : "n#{random ? "g" : "m"}#{size},#{n[0]}", size, Array(ixs))
        n.empty? ? self[ixs] : values_at(*ixs)
      end
    end
  end

  # 時計の読み取り。値を、1970年からのナノ秒に直す。socket や timeout の中の読み取りは、意味論では起きないので記録しない
  # （C で書かれたものは、呼び出したプログラムの行に見えるので、その行に名前 word があるかで見分ける）
  PROGRAM = $PROGRAM_NAME.dup.freeze
  LINES = File.readlines(PROGRAM, encoding: "BINARY").freeze

  def self.program?(places, word) = places[0].path == PROGRAM && LINES[places[0].lineno - 1].include?(word)

  module Clock
    def now(**)
      ours = RandomRecord.program?(caller_locations(1, 1), "now")
      super.tap { |t| CLOCK << t.to_i * 1_000_000_000 + t.nsec if ours }
    end

    def new(*xs, **)
      ours = xs.empty? && RandomRecord.program?(caller_locations(1, 1), "new")
      super.tap { |t| CLOCK << t.to_i * 1_000_000_000 + t.nsec if ours }
    end
  end

  module Counter
    PER = { float_second: 1e9, float_millisecond: 1e6, float_microsecond: 1e3, second: 1_000_000_000, millisecond: 1_000_000, microsecond: 1000, nanosecond: 1 }.freeze

    %i[clock_gettime clock_getres].each do |m|
      define_method(m) do |id, unit = nil|
        ours = RandomRecord.program?(caller_locations(1, 1), m.name)
        super(id, unit).tap do |v|
          per = PER[unit || :float_second]
          next unless ours && per

          CLOCK << (v.is_a?(Integer) ? v * per : RandomRecord.near((v * per).round, 300) { |i| i / per }.call(v))
        end
      end
    end

    def times
      ours = RandomRecord.program?(caller_locations(1, 1), "times")
      super.tap { |t| CLOCK.concat(t.to_a.map { |v| RandomRecord.near((v * 1e6).round, 300) { |i| i.div(1_000_000) + i.modulo(1_000_000) / 1e6 }.call(v) }) if ours }
    end

    def ppid
      ours = RandomRecord.program?(caller_locations(1, 1), "ppid")
      super.tap { |n| CLOCK << n if ours && DRAWN.include?("ppid") }
    end
  end

  # プロセス番号は、代わりの定義がはじめに1度だけ取り出す。取り出すプログラムかは、書き換えた文面から呼び出し側が決めて渡す
  # （harness/source_rewrite_process.rb の ProcessPass.drawn）
  DRAWN = ENV.delete("RANDOM_RECORD_PROCESS").to_s.split.freeze
  CLOCK << Process.pid if DRAWN.include?("pid")

  # ファイルの時刻・番号・持ち主と、起動したときの umask。代わりの定義（harness/library_sources/files.rb）は、もう知っている値を聞かれても
  # 列を1つ進めるので、ここでも聞かれるたびに書く。`File.world_readable?` は、何もなければ何も聞かない
  UMASK = File.umask
  NUMBERS = %i[ino dev uid gid blksize blocks nlink].freeze
  TIMES = %i[mtime atime ctime birthtime].freeze
  BITS = %i[mode world_readable? world_writable? umask].freeze

  # 開いたファイルの番号。標準入出力の 0〜2 は決まっているので、列から取らない
  HANDLES = %i[fileno to_i].freeze

  def self.note(name, v)
    CLOCK << (TIMES.include?(name) ? [v.to_i * 1_000_000_000 + v.nsec, 0].max : NUMBERS.include?(name) ? v : UMASK)
  end

  noting = lambda do |names|
    Module.new do
      names.each do |m|
        define_method(m) do |*xs|
          ours = RandomRecord.program?(caller_locations(1, 1), m.name)
          super(*xs).tap { |v| RandomRecord.note(m, v) if ours && !(v.nil? && xs[0].is_a?(String) && !File.exist?(xs[0])) }
        end
      end
    end
  end
  File::Stat.prepend(noting[NUMBERS + TIMES + BITS - [:umask]])
  File::Stat.prepend(Module.new do
    def <=>(other)
      ours = other.is_a?(File::Stat) && RandomRecord.program?(caller_locations(1, 1), "")
      super.tap { [self, other].each { |s| RandomRecord.note(:mtime, File::Stat.instance_method(:mtime).super_method.bind_call(s)) } if ours }
    end
  end)
  File.prepend(noting[TIMES])
  handles = Module.new do
    HANDLES.each do |m|
      define_method(m) do
        ours = RandomRecord.program?(caller_locations(1, 1), m.name)
        super().tap { |v| CLOCK << v if ours && v > 2 }
      end
    end
  end
  # 代わりの IO を置かないプログラムは、番号を列から取らない（harness/source_rewrite_check.rb が渡す）
  IO.prepend(handles) unless DRAWN.include?("nohandles")
  Dir.prepend(Module.new { define_method(:fileno) { ours = RandomRecord.program?(caller_locations(1, 1), "fileno"); super().tap { |v| CLOCK << v if ours } } })
  File.singleton_class.prepend(noting[TIMES + BITS - [:mode]])
  FileTest.singleton_class.prepend(noting[%i[world_readable? world_writable?]])
  Time.singleton_class.prepend(Clock)
  Process.singleton_class.prepend(Counter)
  Object.prepend(Kern)
  Kernel.singleton_class.prepend(Kern) # `Kernel.rand`
  Random.prepend(Own)
  Random.singleton_class.prepend(Main)
  Array.prepend(Picks)
  at_exit { File.write(ENV.fetch("RANDOM_RECORD"), "{\"random\": #{DRAWS}, \"clock\": #{CLOCK}}") }
end
