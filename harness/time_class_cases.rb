# frozen_string_literal: true

# time_class_check.rb がいつも比べる、手で書いたプログラム。作っている途中とレビューで見つかった形を足していく
TIME_CLASS_CASES = [
  <<~'RUBY',
    class Stamp < Time
      attr_accessor :n, :s
      def initialize(*a); super; @n = 5; @z = 3; end
      def bump; @n += 1; self; end
      def to_s = "stamp #{super}"
      def zone = "ZZ"
      def hour = 99
      def z = @z
    end
    a = Stamp.new(2000, 1, 2, 3, 4, 5, "+00:00")
    p a, a.n, a.z, a.bump.n, a.hour, a.min
    puts a, "#{a}"
    b = Stamp.at(100)
    p b.n, b.z, b.to_i, b.utc.strftime("%H %Z %M"), b.inspect
    p (a + 1).class, (a - 1), (a - b), a.round.class, a.getutc.class, a.getutc.n, a.dup.n, a.dup.class
    p a == Time.new(2000, 1, 2, 3, 4, 5, "+00:00"), a.eql?(a.dup), a > b, [a, b].min.equal?(b)
    p Stamp, [Stamp, Time], Stamp.name, Time.name, Time.to_s, Stamp < Time, Time <= Time
    begin; Stamp.foo; rescue => e; puts e.message; end
    begin; a.foo; rescue => e; puts e.message; end
    begin; Stamp.at("x"); rescue => e; puts e.class, e.message; end
    begin; Stamp.at; rescue ArgumentError => e; puts e.message; end
    case a when Stamp then p 1 else p 2 end
    case a when Time then p 1 else p 2 end
    p a.is_a?(Comparable), Time === a, a.class == Stamp, a.instance_of?(Time)
    h = { a => 1 }
    p h[Time.new(2000, 1, 2, 3, 4, 5, "+00:00")], h[a.dup]
  RUBY
  <<~'RUBY',
    class Stamp < Time
      attr_accessor :n
    end
    b = Stamp.at(100); b.n = 3
    c = b.dup
    c.n = 4
    p b.n, c.n, c.class, c.to_i
  RUBY
  <<~'RUBY',
    class Time
      def quarter = (month - 1) / 3 + 1
      def self.epoch = at(0)
      class << self
        alias_method :old_at, :at
        def noon(y) = utc(y, 6, 15, 12)
      end
    end
    class Stamp < Time
      attr_accessor :tag
      def self.build(x, *r) = at(x, *r)
      def self.today = utc(2024, 2, 29)
      def self.mk(tag, *xs)
        t = new(*xs)
        t.tag = tag
        t
      end
      def <=>(o) = o.to_i <=> to_i
      def next_day = self.class.at(to_i + 86400)
      def +(x) = self.class.at(super)
      def tomorrow = self + 86400
      def getlocal(*a)
        r = super
        r.tag = :moved
        r
      end
      def strftime(f) = "<" + super + ">"
      def month = super * 100
    end
    class Deep < Stamp
      def initialize(y, m = 1) = super(y, m, 1, 0, 0, 0, "+09:00")
      def inspect = "#<Deep #{super}>"
    end
    a = Stamp.today; b = Stamp.build(0).utc; d = Deep.new(2001, 3)
    p a < b, a == b, [a, b].max.to_i, [a, b, d].sort.map(&:to_i), a.between?(b, b)
    p a.next_day.class, a.tomorrow.class, (d + 1).class, d, d.month, d.strftime("%Y-%m-%d %z"), a.strftime("%B %e")
    p a.getlocal("+01:00").tag, a.tag, a.getlocal("+01:00").hour
    p Stamp.mk(:x, 2000, 1, 1, 0, 0, 0, "Z").tag
    p Deep.at(5).to_i, Deep.utc(2000).utc.year
    puts d, a.to_s, "#{d}", [d, a].inspect
    begin; Deep.new; rescue ArgumentError => e; puts e.message; end
    k = [Time, Stamp, Deep]
    p k, k.map { |c| c.at(1).class }, k.map(&:name)
    k.each { |c| case c.at(3) when Deep then puts "deep" when Stamp then puts "stamp" when Time then puts "time" end }
    f = ->(c, *r) { c.at(*r).to_i }
    p f.(Time, 7), f.(Stamp, 8), f.(Deep, 9.5)
    p Time.at(a).class, Stamp.at(d).class, Stamp.at(d).to_i, Stamp.at(d).utc_offset
    p a.eql?(Stamp.today), a.hash == Stamp.today.hash, a.equal?(a), a.utc?, a.utc.equal?(a)
    p a - b, (a - 1).class, a.round.class, a.localtime("+02:00").class, a
    def id(x) = x
    p id(Stamp).at(0, in: "+01:00").hour, Stamp.at(0, in: "UTC").utc?, id(Time).new(2000, in: "+01:00").utc_offset
    p Time.noon(2020).quarter, Time.epoch.to_i, Time.old_at(5).to_i, Stamp.noon(1999).class, Stamp.epoch.class, Stamp.old_at(4).class
  RUBY
  <<~'RUBY',
    class S < Time; end
    t = S.at(0)
    items = [t, Time.at(0).utc, "x"]
    p items.map(&:class)
  RUBY
  <<~'RUBY',
    class S < Time
     def inspect = "#<S #{year}>"
    end
    class T < Time; end
    p [S.at(0), "x"], {a: S.at(0), "b c": 1, 3 => [T.at(5)], nil => {}}, [], [[]]
    p [1, nil, :a, "q", 1.5, 1..2]
    puts [T.at(0)].inspect
  RUBY
  <<~'RUBY',
    class S < Time; end
    def z; puts "z"; "+01:00"; end
    def s; puts "s"; 5; end
    def k; puts "k"; S; end
    p k.at(s, in: z).to_i
    p k.new(2000, s, in: z).month
    p S.at(s, in: z).class
  RUBY
  <<~'RUBY',
    class S < Time
      LIMIT = 5
      @count = 0
      @@all = []
      class << self
        attr_accessor :count
        def at(*) = (self.count += 1; super)
      end
      def limit = LIMIT
      def add = (@@all << self; @@all.size)
    end
    S.at(3); S.at(4)
    p S.count, S.at(1).limit, S.at(1).add, S::LIMIT
    P = Struct.new(:t, :k)
    x = P.new(S.at(0), S)
    p x.t.to_i, x.k, x.k == S
    h = Hash.new { |hh, kk| hh[kk] = kk.at(7).to_i }
    p h[S], h[Time], h
  RUBY
  <<~'RUBY',
    class S < Time
      def initialize(name, *rest)
        @name = name
        super(*rest)
      end
      attr_reader :name
      def inspect = "#{name}:#{super}"
    end
    a = S.new("a", 2000, 1, 2, 3, 4, 5, "+00:00")
    p a, a.name, a + 1, S.at(0).name, a.round, a.getutc.name, S.utc(2001)
    begin; S.new; rescue ArgumentError => e; puts e.message; end
    class R < S; def initialize = super("r", 1999, 1, 1, 0, 0, 0, "Z"); end
    p R.new, R.new.year, R.at(3).class, R.instance_of?(Class)
    p a <=> R.new, a > 5 rescue puts "#{$!.class}: #{$!.message}"
  RUBY
  <<~'RUBY',
    class S < Time
      def self.now = at(100)
      def self.parse(s) = at(s.to_i)
      def year; super + 1; end
      private def secret = 3
      def tell = secret
      alias_method :hh, :hour
    end
    p S.now.to_i, S.parse("55").to_i, S.at(0).utc.year, S.at(0).utc.hh, S.now.tell
    begin; S.now.secret; rescue NoMethodError => e; puts e.message; end
    p S.at(0).utc.strftime("%Y"), S.at(0).utc.to_a.size, S.at(0).utc
    def f(k = Time) = k.at(0)
    p f.class, f(S).class
    x = Time
    p x.at(3).to_i, x.utc(2000).year, (x == Time), x.name.downcase
  RUBY
  <<~'RUBY',
    class S < Time; end
    case S.at(0)
    in S => t then p t.to_i
    end
    case {a: Time.at(9)}
    in {a: S} then p 1
    in {a: Time => t} then p t.to_i
    end
  RUBY
  <<~'RUBY',
    class Time
      def at(x) = [x, year]
      def self.zero = at(0).utc
      def ago(n) = self - n
      def <=>(o) = 0
    end
    p Time.zero.at(3), Time.zero.ago(1), Time.at(0) == Time.at(1), Time.at(3) > Time.at(1)
    ks = [Time]
    p ks[0].zero.year
  RUBY
  <<~'RUBY',
    x = Time
    p x.name.downcase
    y = [Time].map(&:name)
    p y, y[0].size
    z = x.at(0).class
    p z.name.size, z.to_s + "a"
    def nm(k) = k.name
    class S < Time; end
    p nm(Time) == "Time", nm(S), x.to_s.size, "a" + x.name
    n = x.name; p n[0], n == "Time", :"#{x}"
    w = "#{x}"; p w.size, x.inspect.size, $stdout.puts(x)
  RUBY
  <<~'RUBY',
    class S < Time; end
    p Rational(S.at(3)), S.at(1.5).to_r
  RUBY
  <<~'RUBY',
    class Integer
      alias_method :plus, :+
      def +(o) = plus(o * 10)
    end
    class S < Time; end
    p 1 + 2, S.at(86_399).utc.yday, S.at(5).utc.hour
  RUBY
  <<~'RUBY',
    class Time; def +(n) = super(n * 2); end
    begin
      Time.at(0) + 5
    rescue NoMethodError => e
      puts e.message
    end
  RUBY
  <<~'RUBY',
    class S < Time; end
    h = { 1 => 10, 2 => 20, 3 => 30 }
    p h.sum { |k, v| h.delete(3); v }, S.at(0).to_i, (S.at(0) + 1).to_i, :p
    a = [1]
    a << a
    p S.at(1).to_i, S
    p a
  RUBY
].freeze
