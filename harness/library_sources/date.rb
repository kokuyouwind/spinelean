# `require "date"` の Date を、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-require-date.md）。
# 日の単位の Date だけ。時刻のある値（DateTime、`d + 0.5`）、今日の日付、時差は意味論の対象外にする。1行に1つの文だけを書く。
# @jd はユリウス通日、@sg はグレゴリオ暦が始まる通日。
class Date
  def initialize(y = -4712, m = 1, d = 1, sg = 2299161)
    y = Date.__sr_number(y, "year")
    m = Date.__sr_number(m, "month")
    d = Date.__sr_number(d, "day")
    @sg = Date.__sr_start(sg)
    @jd = Date.__sr_civil(y, m, d, @sg)
    raise(Error, "invalid date") if @jd.nil?
  end
  def self.__sr_number(x, name)
    return x if x.is_a?(Integer)
    raise(TypeError, "invalid #{name} (not numeric)") unless x.is_a?(Numeric)
    __sr_out_of_model("a Date made from a number that is not an Integer")
  end
  def self.__sr_start(sg)
    __sr_out_of_model("the calendar start of a Date that is neither an Integer nor infinite") unless sg.is_a?(Integer) || (sg.is_a?(Float) && sg.infinite?)
    return 2299161 if sg.is_a?(Integer) && (sg < 2298874 || sg > 2426355)
    sg
  end
  def self.__sr_days(y, m, d, sg)
    a = (14 - m) / 12
    b = y + 4800 - a
    n = d + (153 * (m + 12 * a - 3) + 2) / 5 + 365 * b + b / 4
    g = n - b / 100 + b / 400 - 32045
    g < sg ? n - 32083 : g
  end
  def self.__sr_fields(jd, sg)
    if jd < sg
      b = 0
      c = jd + 32082
    else
      a = jd + 32044
      b = (4 * a + 3) / 146097
      c = a - 146097 * b / 4
    end
    d = (4 * c + 3) / 1461
    e = c - 1461 * d / 4
    m = (5 * e + 2) / 153
    [100 * b + d - 4800 + m / 10, m + 3 - 12 * (m / 10), e - (153 * m + 2) / 5 + 1]
  end
  def self.__sr_civil(y, m, d, sg)
    m += 13 if m < 0
    return nil if m < 1 || m > 12
    if d < 0
      last = 31
      last -= 1 until __sr_fields(__sr_days(y, m, last, sg), sg) == [y, m, last]
      jd = __sr_days(y, m, last, sg) + d + 1
      f = __sr_fields(jd, sg)
      return f[0] == y && f[1] == m ? jd : nil
    end
    return nil if d < 1 || d > 31
    jd = __sr_days(y, m, d, sg)
    __sr_fields(jd, sg) == [y, m, d] ? jd : nil
  end
  def self.__sr_first(y, sg)
    d = 1
    d += 1 until __sr_civil(y, 1, d, sg)
    __sr_civil(y, 1, d, sg)
  end
  def self.__sr_last(y, sg)
    d = 31
    d -= 1 until __sr_civil(y, 12, d, sg)
    __sr_civil(y, 12, d, sg)
  end
  def self.__sr_monday(y, sg)
    j = __sr_first(y, sg) + 3
    j - j.modulo(7)
  end
  def self.__sr_make(jd, sg) = new.__sr_set(jd, sg)
  def __sr_set(jd, sg)
    @jd = jd
    @sg = sg
    self
  end
  def self.civil(y = -4712, m = 1, d = 1, sg = 2299161) = new(y, m, d, sg)
  def self.jd(jd = 0, sg = 2299161) = __sr_make(__sr_number(jd, "jd"), __sr_start(sg))
  def self.ordinal(y = -4712, d = 1, sg = 2299161)
    y = __sr_number(y, "year")
    d = __sr_number(d, "yday")
    s = __sr_start(sg)
    jd = __sr_ordinal(y, d, s)
    raise(Error, "invalid date") if jd.nil?
    __sr_make(jd, s)
  end
  def self.__sr_ordinal(y, d, sg)
    return nil if d == 0
    jd = d < 0 ? __sr_last(y, sg) + d + 1 : __sr_first(y, sg) + d - 1
    __sr_fields(jd, sg)[0] == y ? jd : nil
  end
  def self.commercial(y = -4712, w = 1, d = 1, sg = 2299161)
    y = __sr_number(y, "year")
    w = __sr_number(w, "cweek")
    d = __sr_number(d, "cwday")
    s = __sr_start(sg)
    jd = __sr_commercial(y, w, d, s)
    raise(Error, "invalid date") if jd.nil?
    __sr_make(jd, s)
  end
  def self.__sr_commercial(y, w, d, sg)
    d += 8 if d < 0
    weeks = (__sr_monday(y + 1, sg) - __sr_monday(y, sg)) / 7
    w += weeks + 1 if w < 0
    return nil if d < 1 || d > 7 || w < 1 || w > weeks
    __sr_monday(y, sg) + 7 * (w - 1) + d - 1
  end
  def self.valid_civil?(y, m, d, sg = 2299161)
    return false unless y.is_a?(Numeric) && m.is_a?(Numeric) && d.is_a?(Numeric)
    !__sr_civil(__sr_number(y, ""), __sr_number(m, ""), __sr_number(d, ""), __sr_start(sg)).nil?
  end
  def self.valid_date?(y, m, d, sg = 2299161) = valid_civil?(y, m, d, sg)
  def self.valid_ordinal?(y, d, sg = 2299161)
    return false unless y.is_a?(Numeric) && d.is_a?(Numeric)
    !__sr_ordinal(__sr_number(y, ""), __sr_number(d, ""), __sr_start(sg)).nil?
  end
  def self.valid_commercial?(y, w, d, sg = 2299161)
    return false unless y.is_a?(Numeric) && w.is_a?(Numeric) && d.is_a?(Numeric)
    !__sr_commercial(__sr_number(y, ""), __sr_number(w, ""), __sr_number(d, ""), __sr_start(sg)).nil?
  end
  def self.leap?(y)
    y = __sr_number(y, "year")
    y.modulo(4) == 0 && (y.modulo(100) != 0 || y.modulo(400) == 0)
  end
  def self.gregorian_leap?(y) = leap?(y)
  def self.julian_leap?(y) = __sr_number(y, "year").modulo(4) == 0
  def self.__sr_text(s)
    raise(TypeError, "no implicit conversion of nil into String") if s.nil?
    __sr_out_of_model("Date made from a value other than a String") unless s.is_a?(String)
  end
  def self.parse(s = "-4712-01-01")
    __sr_text(s)
    m = s.match(/\A(\d\d\d\d)-(\d\d?)-(\d\d?)\z/) || s.match(/\A(\d\d\d\d)\/(\d\d?)\/(\d\d?)\z/) || s.match(/\A(\d\d\d\d)(\d\d)(\d\d)\z/)
    return new(m[1].to_i, m[2].to_i, m[3].to_i) if m
    raise(Error, "invalid date") if s.ascii_only? && s.size <= 128 && !s.match?(/\d|sun|mon|tue|wed|thu|fri|sat|jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec/i)
    __sr_out_of_model("Date.parse of this format")
  end
  def self.iso8601(s = "-4712-01-01")
    __sr_text(s)
    m = s.match(/\A(\d\d\d\d)-(\d\d)-(\d\d)\z/)
    return new(m[1].to_i, m[2].to_i, m[3].to_i) if m
    raise(Error, "invalid date") unless s.match?(/\d/)
    __sr_out_of_model("Date.iso8601 of this format")
  end
  def self.strptime(s = "-4712-01-01", format = "%F")
    __sr_text(s)
    __sr_text(format)
    __sr_out_of_model("Date.strptime with this format") unless ["%F", "%Y-%m-%d", "%Y/%m/%d", "%Y%m%d", "%m/%d/%Y", "%d/%m/%Y", "%d.%m.%Y"].include?(format)
    format = "%Y-%m-%d" if format == "%F"
    r = /\A(\d\d\d\d)(\d\d)(\d\d)\z/
    r = /\A(\d\d\d\d)-(\d\d?)-(\d\d?)\z/ if format == "%Y-%m-%d"
    r = /\A(\d\d\d\d)\/(\d\d?)\/(\d\d?)\z/ if format == "%Y/%m/%d"
    r = /\A(\d\d?)\/(\d\d?)\/(\d\d\d\d)\z/ if format.end_with?("/%Y")
    r = /\A(\d\d?)\.(\d\d?)\.(\d\d\d\d)\z/ if format == "%d.%m.%Y"
    m = s.match(r)
    if m
      a = m[1].to_i
      b = m[2].to_i
      c = m[3].to_i
      return new(a, b, c) if format.start_with?("%Y")
      return format.start_with?("%m") ? new(c, a, b) : new(c, b, a)
    end
    raise(Error, "invalid date") unless s.match?(/\d/)
    __sr_out_of_model("Date.strptime of this text")
  end
  def self.today = __sr_out_of_model("Date.today")
  def __sr_jd = @jd
  def __sr_sg = @sg
  def __sr_ymd = Date.__sr_fields(@jd, @sg)
  def jd = @jd
  def year = __sr_ymd[0]
  def month = __sr_ymd[1]
  def mon = __sr_ymd[1]
  def day = __sr_ymd[2]
  def mday = __sr_ymd[2]
  def wday = (@jd + 1).modulo(7)
  def yday = @jd - Date.__sr_first(year, @sg) + 1
  def cwday = @jd.modulo(7) + 1
  def cwyear
    a = Date.__sr_fields(@jd - 3, @sg)[0]
    @jd >= Date.__sr_monday(a + 1, @sg) ? a + 1 : a
  end
  def cweek = (@jd - Date.__sr_monday(cwyear, @sg)) / 7 + 1
  def mjd = @jd - 2400001
  def ld = @jd - 2299160
  def ajd = Rational(@jd * 2 - 1, 2)
  def amjd = Rational(@jd - 2400001, 1)
  def day_fraction = 0
  def infinite? = false
  def start = @sg.to_f
  def julian? = @jd < @sg
  def gregorian? = !julian?
  def leap? = Date.__sr_fields(Date.__sr_days(year, 3, 1, julian? ? Float::INFINITY : -Float::INFINITY) - 1, julian? ? Float::INFINITY : -Float::INFINITY)[2] == 29
  def new_start(sg = 2299161) = Date.__sr_make(@jd, Date.__sr_start(sg))
  def italy = new_start(2299161)
  def england = new_start(2361222)
  def julian = new_start(Float::INFINITY)
  def gregorian = new_start(-Float::INFINITY)
  def sunday? = wday == 0
  def monday? = wday == 1
  def tuesday? = wday == 2
  def wednesday? = wday == 3
  def thursday? = wday == 4
  def friday? = wday == 5
  def saturday? = wday == 6
  def __sr_count(n)
    return n if n.is_a?(Integer)
    raise(TypeError, "expected numeric") unless n.is_a?(Numeric)
    __sr_out_of_model("a Date moved by a number that is not an Integer")
  end
  def +(n) = Date.__sr_make(@jd + __sr_count(n), @sg)
  def -(x)
    return Rational(@jd - x.__sr_jd, 1) if x.is_a?(Date)
    Date.__sr_make(@jd - __sr_count(x), @sg)
  end
  def >>(n)
    raise(TypeError, "nil can't be coerced into Integer") if n.nil?
    raise(TypeError, "String can't be coerced into Integer") if n.is_a?(String)
    n = __sr_count(n)
    f = __sr_ymd
    t = f[0] * 12 + f[1] - 1 + n
    d = f[2]
    d -= 1 while d > 0 && Date.__sr_civil(t / 12, t.modulo(12) + 1, d, @sg).nil?
    __sr_out_of_model("a month with no day before this one") if d == 0
    Date.__sr_make(Date.__sr_civil(t / 12, t.modulo(12) + 1, d, @sg), @sg)
  end
  def __sr_back(n)
    raise(TypeError, "expected numeric") unless n.is_a?(Numeric)
    self >> -__sr_count(n)
  end
  def <<(n) = __sr_back(n)
  def next_day(n = 1) = self + n
  def prev_day(n = 1) = self - __sr_count(n)
  def next_month(n = 1) = self >> n
  def prev_month(n = 1) = __sr_back(n)
  def __sr_years(n)
    __sr_out_of_model("a Date moved by a number of years that is not an Integer") unless n.is_a?(Integer)
    n * 12
  end
  def next_year(n = 1) = self >> __sr_years(n)
  def prev_year(n = 1) = __sr_back(__sr_years(n))
  def succ = Date.__sr_make(@jd + 1, @sg)
  def next = succ
  def <=>(x)
    return @jd <=> x.__sr_jd if x.is_a?(Date)
    return @jd * 2 - 1 <=> x * 2 if x.is_a?(Integer)
    __sr_out_of_model("a Date compared with a number that is not an Integer") if x.is_a?(Numeric)
    nil
  end
  def ===(x)
    return @jd == x.__sr_jd if x.is_a?(Date)
    return @jd == x if x.is_a?(Integer)
    __sr_out_of_model("Date#=== with a value other than an Integer and a Date")
  end
  def eql?(x) = x.is_a?(Date) && @jd == x.__sr_jd
  def hash = @jd.hash
  def step(limit, by = 1)
    __sr_out_of_model("Date#step without a block") unless block_given?
    __sr_walk(limit, by) { |d| yield d }
  end
  def __sr_walk(limit, by)
    __sr_out_of_model("Date#step with this step") unless by.is_a?(Integer) && by != 0 && limit.is_a?(Date)
    d = self
    while by > 0 ? (d <=> limit) <= 0 : (d <=> limit) >= 0
      yield d
      d += by
    end
    self
  end
  def upto(max)
    __sr_out_of_model("Date#upto without a block") unless block_given?
    __sr_walk(max, 1) { |d| yield d }
  end
  def downto(min)
    __sr_out_of_model("Date#downto without a block") unless block_given?
    __sr_walk(min, -1) { |d| yield d }
  end
  def to_date = self
  def deconstruct_keys(keys)
    raise(TypeError, "wrong argument type #{keys.class} (expected Array or nil)") unless keys.nil? || keys.is_a?(Array)
    h = { year: year, month: month, day: day, yday: yday, wday: wday }
    keys.nil? ? h : h.select { |k, v| keys.include?(k) }
  end
  def __sr_pad(n, width) = n < 0 ? "-" + (-n).to_s.rjust(width, "0") : n.to_s.rjust(width, "0")
  def to_s = __sr_pad(year, 4) + "-" + __sr_pad(month, 2) + "-" + __sr_pad(day, 2)
  def iso8601 = to_s
  def xmlschema = to_s
  def inspect
    s = @sg.is_a?(Integer) ? @sg.to_s : (@sg > 0 ? "Inf" : "-Inf")
    "#<Date: #{to_s} ((#{@jd}j,0s,0n),+0s,#{s}j)>"
  end
  def asctime = strftime("%c")
  def ctime = strftime("%c")
  def httpdate = strftime("%a, %d %b %Y 00:00:00 GMT")
  def rfc2822 = strftime("%a, %-d %b %Y 00:00:00 +0000")
  def rfc822 = rfc2822
  def rfc3339 = strftime("%Y-%m-%dT00:00:00+00:00")
  def __sr_month_name = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"][month - 1]
  def __sr_day_name = ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"][wday]
  def __sr_directive(c)
    case c.to_sym
    when :Y then [year, year < 0 ? 5 : 4, "0"]
    when :C then [year / 100, 2, "0"]
    when :y then [year.modulo(100), 2, "0"]
    when :m then [month, 2, "0"]
    when :d then [day, 2, "0"]
    when :e then [day, 2, " "]
    when :j then [yday, 3, "0"]
    when :H, :M, :S then [0, 2, "0"]
    when :k then [0, 2, " "]
    when :I then [12, 2, "0"]
    when :l then [12, 2, " "]
    when :L then ["000", 0, "0"]
    when :N then ["000000000", 0, "0"]
    when :u then [cwday, 1, "0"]
    when :w then [wday, 1, "0"]
    when :G then [cwyear, cwyear < 0 ? 5 : 4, "0"]
    when :g then [cwyear.modulo(100), 2, "0"]
    when :V then [cweek, 2, "0"]
    when :U then [(yday + 6 - wday) / 7, 2, "0"]
    when :W then [(yday + 6 - (wday + 6).modulo(7)) / 7, 2, "0"]
    when :s then [(@jd - 2440588) * 86400, 1, "0"]
    when :Q then [(@jd - 2440588) * 86400000, 1, "0"]
    when :B then [__sr_month_name, 0, " "]
    when :b, :h then [__sr_month_name[0, 3], 0, " "]
    when :A then [__sr_day_name, 0, " "]
    when :a then [__sr_day_name[0, 3], 0, " "]
    when :p then ["AM", 0, " "]
    when :P then ["am", 0, " "]
    when :z then ["+0000", 0, " "]
    when :Z then ["+00:00", 0, " "]
    when :F then [to_s, 0, " "]
    when :D, :x then [strftime("%m/%d/%y"), 0, " "]
    when :T, :X then ["00:00:00", 0, " "]
    when :R then ["00:00", 0, " "]
    when :r then ["12:00:00 AM", 0, " "]
    when :c then [strftime("%a %b %e 00:00:00 %Y"), 0, " "]
    when :v then [strftime("%e-%^b-%Y"), 0, " "]
    when :n then ["\n", 0, " "]
    when :t then ["\t", 0, " "]
    when :% then ["%", 0, " "]
    else __sr_out_of_model("Date#strftime with this directive")
    end
  end
  def strftime(format = "%F")
    __sr_out_of_model("Date#strftime with a format that is not an ASCII String") unless format.is_a?(String) && format.ascii_only?
    out = ""
    cs = (format + "").chars
    i = 0
    while i < cs.size
      if cs[i] == "%"
        i += 1
        # 印の番号: なし 0、`-` 1、`0` 2、`^` 3、`_` 4、2つ以上 5
        flag = 0
        while (k = "-0^_".index(cs[i].to_s + "")) && i < cs.size
          flag = flag == 0 ? k + 1 : 5
          i += 1
        end
        __sr_out_of_model("Date#strftime with a width or an unfinished directive") if i >= cs.size || cs[i].match?(/[0-9:#EO+]/)
        v = __sr_directive(cs[i])
        __sr_out_of_model("Date#strftime with these flags") if flag == 5 || (flag != 0 && flag != 3 && (!v[0].is_a?(Integer) || v[0] < 0)) || (flag == 3 && v[0].is_a?(Integer))
        text = v[0]
        if text.is_a?(Integer)
          pad = flag == 2 ? "0" : (flag == 4 ? " " : v[2])
          text = flag == 1 ? text.to_s : (text < 0 ? "-" + (-text).to_s.rjust(v[1] - 1, "0") : text.to_s.rjust(v[1], pad))
        elsif flag == 3
          text = text.upcase
        end
        out += text
      else
        out += cs[i]
      end
      i += 1
    end
    out
  end
end
