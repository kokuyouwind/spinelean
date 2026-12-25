# 組み込みの Time では読めない使い方（strftime・時差のある Time・`Time.new(…, "+09:00")` など）をするファイルに入れる代わりのクラスを、
# spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-time-values.md）。1行に1つの文だけを書く。
# 意味論では組み込みのクラスと同じ名前のクラスを定義できないので、クラスは Time__sr_v と名づけ、見せる名前は source_rewrite_time.rb が直す。
#
# @s はエポックからの秒（切り捨て）、@n はナノ秒（0 から 999999999）、@r はナノ秒より細かい端数があるか。
# @z は :utc か、UTC からの秒の差か、nil（環境の時差のローカル時間。時差は Time__sr.here が答え、時差の名前を読むと対象外で止める）。
# @f は、Float から作ったときのもとの Float（to_f が同じ値を返す）。
class Time__sr_v
  include Comparable
  def initialize(s, n, r, z, f)
    @s = s
    @n = n
    @r = r
    @z = z
    @f = f
  end
  def __sr_time_new
    @w = true
    self
  end
  def __sr_time_s = @s
  def __sr_time_n = @n
  def __sr_time_r = @r
  def __sr_time_z = @z
  def __sr_time_f = @f
  def __sr_time_off
    return Time__sr.here if @z.nil?
    @z == :utc ? 0 : @z
  end
  def __sr_time_day = (__sr_time_s + __sr_time_off).div(86400)
  def __sr_time_clock = (__sr_time_s + __sr_time_off) % 86400
  def __sr_time_civil = Time__sr.civil(__sr_time_day)
  def __sr_time_exact
    __sr_out_of_model("a Time with a fraction below the nanosecond") if @r
    @n
  end
  def year = __sr_time_civil[0]
  def month = __sr_time_civil[1]
  def mon = __sr_time_civil[1]
  def day = __sr_time_civil[2]
  def mday = __sr_time_civil[2]
  def hour = __sr_time_clock.div(3600)
  def min = __sr_time_clock.div(60) % 60
  def sec = __sr_time_clock % 60
  def wday = (__sr_time_day + 4) % 7
  def yday = __sr_time_day - Time__sr.days(__sr_time_civil[0], 1, 1) + 1
  def sunday? = wday == 0
  def monday? = wday == 1
  def tuesday? = wday == 2
  def wednesday? = wday == 3
  def thursday? = wday == 4
  def friday? = wday == 5
  def saturday? = wday == 6
  def usec = @n.div(1000)
  def tv_usec = @n.div(1000)
  def nsec = @n
  def tv_nsec = @n
  def to_i = __sr_time_s
  def tv_sec = __sr_time_s
  def subsec = __sr_time_exact == 0 ? 0 : Rational(@n, 1000000000)
  def to_r
    __sr_out_of_model("the Rational of a Time this far from 1970") unless __sr_time_s.abs < 9000000000
    Rational(__sr_time_s * 1000000000 + __sr_time_exact, 1000000000)
  end
  def to_f = @f.nil? ? Time__sr.float(__sr_time_s, __sr_time_exact) : @f
  def utc? = @z == :utc
  def gmt? = @z == :utc
  def utc_offset = __sr_time_off
  def gmt_offset = __sr_time_off
  def gmtoff = __sr_time_off
  def zone
    __sr_out_of_model("the name of the local time zone") if @z.nil?
    @z == :utc ? +"UTC" : nil
  end
  def dst? = false
  def isdst = dst?
  def __sr_time_move(z)
    __sr_out_of_model("changing the time zone of a frozen Time") if frozen?
    @z = z
    self
  end
  def utc = @z == :utc ? self : __sr_time_move(:utc)
  def gmtime = utc
  def localtime(z = nil) = __sr_time_move(z.nil? ? nil : Time__sr.offset(z))
  def __sr_time_with(z) = Time__sr_v.new(@s, @n, @r, z, @f)
  def getutc = __sr_time_with(:utc)
  def getgm = __sr_time_with(:utc)
  def getlocal(z = nil) = __sr_time_with(z.nil? ? nil : Time__sr.offset(z))
  def __sr_time_shift(x, sign)
    raise(TypeError, "can't convert #{x.class} into an exact number") if x.nil? || x.is_a?(String)
    __sr_out_of_model("adding this value to a Time") unless x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational)
    a = Time__sr.split(x)
    __sr_out_of_model("adding two fractions below the nanosecond") if @r && a[2]
    return Time__sr.at_parts(__sr_time_s + a[0], @n + a[1], @r || a[2], @z) if sign > 0
    b = a[2] || @r ? 1 : 0
    return Time__sr.at_parts(__sr_time_s - a[0], @n - a[1], @r, @z) unless a[2]
    Time__sr.at_parts(__sr_time_s - a[0], @n - a[1] - b, true, @z)
  end
  def +(x)
    __sr_out_of_model("Time + Time") if x.is_a?(Time__sr_v)
    __sr_time_shift(x, 1)
  end
  def -(x)
    return Time__sr.gap(__sr_time_s - x.__sr_time_s, __sr_time_exact - x.__sr_time_exact) if x.is_a?(Time__sr_v)
    __sr_time_shift(x, -1)
  end
  def __sr_time_compare(x)
    return __sr_time_s <=> x.__sr_time_s unless __sr_time_s == x.__sr_time_s
    return @n <=> x.__sr_time_n unless @n == x.__sr_time_n
    return 0 if !@r && !x.__sr_time_r
    return 1 unless x.__sr_time_r
    return -1 unless @r
    return 0 if self.equal?(x) || (!@f.nil? && @f == x.__sr_time_f)
    __sr_out_of_model("comparing two fractions below the nanosecond")
  end
  def <=>(x) = x.is_a?(Time__sr_v) ? __sr_time_compare(x) : nil
  def eql?(x) = x.is_a?(Time__sr_v) && __sr_time_compare(x) == 0
  def hash = [__sr_time_s, __sr_time_exact].hash
  def __sr_time_step(digits)
    __sr_out_of_model("rounding a Time to a value other than an Integer") unless digits.is_a?(Integer)
    raise(ArgumentError, "negative ndigits given") if digits < 0
    return 1 if digits > 9
    10**(9 - digits)
  end
  def __sr_time_round(digits, up)
    u = __sr_time_step(digits)
    __sr_time_exact if u == 1
    Time__sr.at_parts(__sr_time_s, @n - @n % u + (up ? u : 0), false, @z)
  end
  def floor(digits = 0) = __sr_time_round(digits, false)
  def ceil(digits = 0) = __sr_time_round(digits, @n % __sr_time_step(digits) > 0 || @r)
  def round(digits = 0) = __sr_time_round(digits, __sr_time_step(digits) > 1 && @n % __sr_time_step(digits) * 2 >= __sr_time_step(digits))
  def __sr_time_date = "#{Time__sr.year4(year)}-#{Time__sr.pad(month)}-#{Time__sr.pad(day)}"
  def __sr_time_time = "#{Time__sr.pad(hour)}:#{Time__sr.pad(min)}:#{Time__sr.pad(sec)}"
  def to_s = "#{__sr_time_date} #{__sr_time_time} #{@z == :utc ? "UTC" : Time__sr.zone(__sr_time_off, 0)}"
  def __sr_time_fraction
    return "" if __sr_time_exact == 0
    s = @n.to_s.rjust(9, "0")
    s = s[0, s.size - 1] while s.end_with?("0")
    ".#{s}"
  end
  def inspect
    o = __sr_time_off
    z = @z == :utc ? "UTC" : "#{Time__sr.zone(o, 0)}#{o % 60 == 0 ? "" : Time__sr.pad(o.abs % 60)}"
    "#{__sr_time_date} #{__sr_time_time}#{__sr_time_fraction} #{z}"
  end
  def __sr_time_ctime = "#{Time__sr.days_of_week[wday][0, 3]} #{Time__sr.months[month - 1][0, 3]} #{day.to_s.rjust(2)} #{__sr_time_time} #{Time__sr.year4(year)}"
  def ctime
    __sr_out_of_model("Time#ctime of Time.new in UTC") if @w
    __sr_time_ctime
  end
  def asctime = ctime
  def xmlschema(digits = 0)
    __sr_out_of_model("Time#xmlschema with these digits") unless digits.is_a?(Integer) && digits >= 0 && (digits <= 9 || !@r)
    f = digits == 0 ? "" : ".#{@n.to_s.rjust(9, "0").ljust(digits, "0")[0, digits]}"
    "#{__sr_time_date}T#{__sr_time_time}#{f}#{@z == :utc ? "Z" : Time__sr.zone(__sr_time_off, 1)}"
  end
  def iso8601(digits = 0) = xmlschema(digits)
  def __sr_time_mail = "#{Time__sr.days_of_week[wday][0, 3]}, #{Time__sr.pad(day)} #{Time__sr.months[month - 1][0, 3]} #{Time__sr.year4(year)} #{__sr_time_time}"
  def rfc2822 = "#{__sr_time_mail} #{@z == :utc ? "-0000" : Time__sr.zone(__sr_time_off, 0)}"
  def rfc822 = rfc2822
  def httpdate = "#{__sr_time_with(:utc).__sr_time_mail} GMT"
  def to_a = [sec, min, hour, day, month, year, wday, yday, false, zone]
  def __sr_time_key(k)
    return year if k == :year
    return month if k == :month
    return day if k == :day
    return yday if k == :yday
    return wday if k == :wday
    return hour if k == :hour
    return min if k == :min
    return sec if k == :sec
    return subsec if k == :subsec
    return dst? if k == :dst
    zone
  end
  def deconstruct_keys(keys)
    all = %i[year month day yday wday hour min sec subsec dst zone]
    raise(TypeError, "wrong argument type #{keys.class} (expected Array or nil)") unless keys.nil? || keys.is_a?(Array)
    h = {}
    (keys.nil? ? all : keys).each { |k| h[k] = __sr_time_key(k) if all.include?(k) }
    h
  end
  def strftime(format)
    raise(TypeError, "no implicit conversion of #{format.nil? ? "nil" : format.class} into String") if format.nil? || format.is_a?(Numeric) || format.is_a?(Symbol) || format.is_a?(Array) || format.is_a?(Hash)
    __sr_out_of_model("Time#strftime with a format that is not a String in UTF-8") unless format.is_a?(String) && (format.ascii_only? || (format.encoding == Encoding::UTF_8 && format.valid_encoding?))
    out = +""
    cs = format.chars
    i = 0
    while i < cs.size
      if cs[i] == "%"
        i = __sr_time_directive(cs, i + 1, out)
      else
        out << cs[i]
        i += 1
      end
    end
    out
  end
  def __sr_time_directive(cs, from, out)
    i = from
    pad = nil
    left = false
    mixed = false
    up = false
    swap = false
    while i < cs.size && "-0^#_".include?("#{cs[i]}")
      up = true if cs[i] == "^"
      swap = true if cs[i] == "#"
      left = true if cs[i] == "-"
      mixed = true if !pad.nil? && pad != cs[i] && "-0_".include?("#{cs[i]}")
      pad = cs[i] if "-0_".include?("#{cs[i]}")
      i += 1
    end
    width = 0
    while i < cs.size && "0123456789".include?("#{cs[i]}")
      width = width * 10 + cs[i].to_i
      __sr_out_of_model("Time#strftime with a very large width") if width > 1000
      i += 1
    end
    colons = 0
    while cs[i] == ":"
      colons += 1
      i += 1
    end
    if cs[i] == "E" || cs[i] == "O"
      i += 1
      __sr_out_of_model("Time#strftime with this E or O") unless i < cs.size && (cs[i - 1] == "E" ? "cCxXyY" : "deHkIlmMSuUVwWy").include?("#{cs[i]}")
    end
    __sr_out_of_model("Time#strftime with a format that ends in the middle of a directive") if i >= cs.size && (colons == 0 || colons > 3)
    return __sr_time_verbatim(cs, from - 1, i, out) if i >= cs.size || (colons > 0 && (cs[i] != "z" || colons > 3))
    return __sr_time_verbatim(cs, from - 1, i, out) unless "YmdHMSekIljyCuwUWVGgsLNzZAaBbhpP%ntFTXRrDxcv".include?("#{cs[i]}")
    __sr_out_of_model("Time#strftime with these flags") if (width > 0 && colons > 0) || (mixed && cs[i] != "z")
    out << __sr_time_field(cs[i], left ? "-" : pad, pad, width, up, swap, colons)
    i + 1
  end
  def __sr_time_verbatim(cs, first, last, out)
    i = first
    while i <= last && i < cs.size
      out << cs[i]
      i += 1
    end
    last + 1
  end
  def __sr_time_number(x, size, fill, pad, width)
    __sr_out_of_model("Time#strftime with a width smaller than the directive") if width > 0 && width < size && size < 4 && x.to_s.size < size
    return x.to_s if pad == "-"
    w = width > 0 ? width : size
    return x.to_s.rjust(w) if pad == "_" || (pad.nil? && fill == " ")
    x < 0 ? "-#{(-x).to_s.rjust(w - 1, "0")}" : x.to_s.rjust(w, "0")
  end
  def __sr_time_text(s, pad, width, up)
    t = up ? s.upcase : s
    pad == "-" ? t : t.rjust(width, pad == "0" ? "0" : " ")
  end
  def __sr_time_hour12 = (hour + 11) % 12 + 1
  def __sr_time_half = hour < 12 ? "AM" : "PM"
  def __sr_time_day_month = "#{Time__sr.pad(month)}/#{Time__sr.pad(day)}/#{Time__sr.pad(year % 100)}"
  def __sr_time_iso
    d = __sr_time_day - (wday + 6) % 7 + 3
    y = Time__sr.civil(d)[0]
    [y, (d - Time__sr.days(y, 1, 1)).div(7) + 1]
  end
  def __sr_time_field(c, pad, last, width, up, swap, colons)
    return __sr_time_number(year, year < 0 ? 5 : 4, "0", pad, width) if c == "Y"
    return __sr_time_number(month, 2, "0", pad, width) if c == "m"
    return __sr_time_number(day, 2, "0", pad, width) if c == "d"
    return __sr_time_number(hour, 2, "0", pad, width) if c == "H"
    return __sr_time_number(min, 2, "0", pad, width) if c == "M"
    return __sr_time_number(sec, 2, "0", pad, width) if c == "S"
    return __sr_time_number(day, 2, " ", pad, width) if c == "e"
    return __sr_time_number(hour, 2, " ", pad, width) if c == "k"
    return __sr_time_number(__sr_time_hour12, 2, "0", pad, width) if c == "I"
    return __sr_time_number(__sr_time_hour12, 2, " ", pad, width) if c == "l"
    return __sr_time_number(yday, 3, "0", pad, width) if c == "j"
    return __sr_time_number(year % 100, 2, "0", pad, width) if c == "y"
    return __sr_time_number(year.div(100), 2, "0", pad, width) if c == "C"
    return __sr_time_number(wday == 0 ? 7 : wday, 1, "0", pad, width) if c == "u"
    return __sr_time_number(wday, 1, "0", pad, width) if c == "w"
    return __sr_time_number((yday + 6 - wday).div(7), 2, "0", pad, width) if c == "U"
    return __sr_time_number((yday + 6 - (wday + 6) % 7).div(7), 2, "0", pad, width) if c == "W"
    return __sr_time_number(__sr_time_iso[1], 2, "0", pad, width) if c == "V"
    return __sr_time_number(__sr_time_iso[0], __sr_time_iso[0] < 0 ? 5 : 4, "0", pad, width) if c == "G"
    return __sr_time_number(__sr_time_iso[0] % 100, 2, "0", pad, width) if c == "g"
    return __sr_time_number(__sr_time_s, 1, "0", pad, width) if c == "s"
    return __sr_time_digits(width > 0 ? width : 3) if c == "L"
    return __sr_time_digits(width > 0 ? width : 9) if c == "N"
    return Time__sr.zone_field(__sr_time_off, pad == "-" && @z == :utc, colons, last, width) if c == "z"
    return __sr_time_text(swap ? "utc" : "UTC", pad, width, up && !swap) if c == "Z" && @z == :utc
    __sr_out_of_model("the name of the local time zone") if c == "Z" && @z.nil?
    __sr_out_of_model("Time#strftime with a width for the name of no time zone") if c == "Z" && width > 0
    return "" if c == "Z"
    return __sr_time_text(Time__sr.days_of_week[wday], pad, width, up || swap) if c == "A"
    return __sr_time_text(Time__sr.days_of_week[wday][0, 3], pad, width, up || swap) if c == "a"
    return __sr_time_text(Time__sr.months[month - 1], pad, width, up || swap) if c == "B"
    return __sr_time_text(Time__sr.months[month - 1][0, 3], pad, width, up || swap) if c == "b" || c == "h"
    return __sr_time_text(swap ? __sr_time_half.downcase : __sr_time_half, pad, width, up && !swap) if c == "p"
    return __sr_time_text(__sr_time_half.downcase, pad, width, up || swap) if c == "P"
    return __sr_time_text("%", pad, width, false) if c == "%"
    return __sr_time_text("\n", pad, width, false) if c == "n"
    return __sr_time_text("\t", pad, width, false) if c == "t"
    __sr_time_whole(__sr_time_joined(c), last, width, up)
  end
  def __sr_time_whole(s, pad, width, up) = (up ? s.upcase : s).rjust(width, pad == "0" ? "0" : " ")
  def __sr_time_joined(c)
    return __sr_time_date if c == "F"
    return __sr_time_time if c == "T" || c == "X"
    return "#{Time__sr.pad(hour)}:#{Time__sr.pad(min)}" if c == "R"
    return "#{Time__sr.pad(__sr_time_hour12)}:#{Time__sr.pad(min)}:#{Time__sr.pad(sec)} #{__sr_time_half}" if c == "r"
    return __sr_time_day_month if c == "D" || c == "x"
    return __sr_time_ctime if c == "c"
    "#{day.to_s.rjust(2)}-#{Time__sr.months[month - 1][0, 3].upcase}-#{__sr_time_number(year, 4, "0", nil, 0)}"
  end
  def __sr_time_digits(width)
    __sr_time_exact if width > 9
    @n.to_s.rjust(9, "0").ljust(width, "0")[0, width]
  end
end

module Time__sr
  def self.months = %w[January February March April May June July August September October November December]
  def self.days_of_week = %w[Sunday Monday Tuesday Wednesday Thursday Friday Saturday]
  def self.here = __sr_out_of_model("a Time in the local time zone")
  # いまの時刻。外から渡すナノ秒の列（`__sr_clock`。docs/decisions/2026-12-25-current-time-input.md）の先頭を取り出す
  def self.now(z)
    x = __sr_clock.shift
    __sr_out_of_model("more readings of the clock than the input has") if x.nil?
    Time__sr_v.new(x.div(1000000000), x % 1000000000, false, z, nil)
  end
  def self.pad(x) = x.to_s.rjust(2, "0")
  def self.year4(y) = y < 0 ? "-#{(-y).to_s.rjust(4, "0")}" : y.to_s.rjust(4, "0")
  def self.civil(day)
    z = day + 719468
    era = z.div(146097)
    d = z % 146097
    y = (d - d.div(1460) + d.div(36524) - d.div(146096)).div(365)
    n = d - (365 * y + y.div(4) - y.div(100))
    m = (5 * n + 2).div(153)
    mon = m < 10 ? m + 3 : m - 9
    [y + era * 400 + (mon <= 2 ? 1 : 0), mon, n - (153 * m + 2).div(5) + 1]
  end
  def self.days(year, mon, day)
    y = mon <= 2 ? year - 1 : year
    e = y % 400
    n = (153 * (mon > 2 ? mon - 3 : mon + 9) + 2).div(5) + day - 1
    y.div(400) * 146097 + e * 365 + e.div(4) - e.div(100) + n - 719468
  end
  def self.zone(off, colons)
    a = off.abs
    "#{off < 0 ? "-" : "+"}#{pad(a.div(3600))}#{colons == 0 ? "" : ":"}#{pad(a.div(60) % 60)}"
  end
  def self.zone_field(off, minus, colons, pad, width)
    a = off.abs
    sign = off < 0 || minus ? "-" : "+"
    m = pad(a.div(60) % 60)
    s = pad(a % 60)
    rest = m if colons == 0
    rest = ":#{m}" if colons == 1
    rest = ":#{m}:#{s}" if colons == 2
    rest = a % 60 > 0 ? ":#{m}:#{s}" : a % 3600 > 0 ? ":#{m}" : "" if colons == 3
    w = width - rest.size - 1
    h = a.div(3600).to_s
    return "#{sign}#{h.rjust(w > 2 ? w : 2, "0")}#{rest}" unless pad == "_"
    "#{sign}#{h}".rjust(w > 2 ? w + 1 : 3) + rest
  end
  def self.float(s, n)
    __sr_out_of_model("the Float of a Time this far from 1970") unless s.abs < 4611686018
    (s * 1000000000 + n) / 1000000000.0
  end
  def self.gap(s, n) = float(s, n)
  def self.at_parts(s, n, r, z)
    __sr_out_of_model("a Time this far from 1970") unless s.abs <= 4611686018427387904
    Time__sr_v.new(s + n.div(1000000000), n % 1000000000, r, z, nil)
  end
  def self.split(x)
    __sr_out_of_model("a Time this far from 1970") unless x.is_a?(Float) ? !(x.abs >= 1.0e+15) : x.is_a?(Rational) ? x.numerator.div(x.denominator).abs < 1000000000000000 : x.abs <= 4611686018427387904
    return [x, 0, false] if x.is_a?(Integer)
    return split_float(x) if x.is_a?(Float)
    n = x.numerator % x.denominator
    __sr_out_of_model("a Rational with a large denominator as a Time") if x.denominator > 1000000000
    [x.numerator.div(x.denominator), (n * 1000000000).div(x.denominator), n * 1000000000 % x.denominator > 0]
  end
  def self.split_float(x)
    raise(FloatDomainError, "NaN") if x.nan?
    a = x.abs
    s = a.floor
    m = (a - s) * 9007199254740992.0
    k = m.floor
    h = k.div(134217728) * 1000000000
    low = (h % 67108864) * 134217728 + k % 134217728 * 1000000000 + ((m - k) * 1000000000).floor
    n = h.div(67108864) + low.div(9007199254740992)
    r = low % 9007199254740992 > 0 || m > k
    return [s, n, r] if x >= 0
    n += 1 if r
    n == 0 ? [-s, 0, r] : [-s - 1, 1000000000 - n, r]
  end
  def self.at(x, z)
    return x.__sr_time_with(z == :keep ? x.__sr_time_z : z) if x.is_a?(Time__sr_v)
    raise(TypeError, "can't convert #{x.class} into an exact number") if x.nil? || x.is_a?(String) || x.is_a?(Symbol)
    __sr_out_of_model("Time.at with this value") unless x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational)
    a = split(x)
    Time__sr_v.new(a[0], a[1], a[2], z == :keep ? nil : z, x.is_a?(Float) && a[2] ? x : nil)
  end
  def self.at_sub(x, sub, unit, z)
    __sr_out_of_model("Time.at with this value and a fraction") unless x.is_a?(Integer)
    k = 1000 if unit == :microsecond || unit == :usec
    k = 1000000 if unit == :millisecond
    k = 1 if unit == :nsec || unit == :nanosecond
    raise(ArgumentError, "unexpected unit: #{unit}") if k.nil?
    __sr_out_of_model("Time.at with this fraction") unless sub.is_a?(Integer) || sub.is_a?(Float) || sub.is_a?(Rational)
    a = split(sub)
    b = split(x)
    n = nanos(a, k)
    Time__sr_v.new(b[0] + n[0] + n[1].div(1000000000), n[1] % 1000000000, n[2], z == :keep ? nil : z, nil)
  end
  def self.nanos(a, k)
    per = 1000000000.div(k)
    t = a[1] * k
    [a[0].div(per), a[0] % per * k + t.div(1000000000), a[2] || t % 1000000000 > 0]
  end
  def self.at_list(xs, z)
    raise(ArgumentError, "wrong number of arguments (given #{xs.size}, expected 1..3)") if xs.empty? || xs.size > 3
    xs.size == 1 ? at(xs[0], z) : at_sub(xs[0], xs[1], xs.size == 3 ? xs[2] : :microsecond, z)
  end
  def self.offset(z) = range(shift(z))
  def self.shift(z)
    return z if z == :utc || z.is_a?(Integer)
    __sr_out_of_model("this value as an offset from UTC") unless z.is_a?(String)
    return :utc if z.upcase == "UTC" || z == "Z" || z == "-00:00"
    return (z.ord < 74 ? z.ord - 64 : z.ord < 78 ? z.ord - 65 : 77 - z.ord) * 3600 if z.match?(/\A[A-IK-Y]\z/)
    __sr_out_of_model("this String as an offset from UTC") if z.end_with?("\n")
    ok = z.match?(/\A[-+]\d\d\z/) || z.match?(/\A[-+]\d\d[0-5]\d\z/) || z.match?(/\A[-+]\d\d[0-5]\d[0-5]\d\z/) || z.match?(/\A[-+]\d\d:[0-5]\d\z/) || z.match?(/\A[-+]\d\d:[0-5]\d:[0-5]\d\z/)
    raise(ArgumentError, "\"+HH:MM\", \"-HH:MM\", \"UTC\" or \"A\"..\"I\",\"K\"..\"Z\" expected for utc_offset: #{z}") unless ok
    d = z.delete(":").ljust(7, "0")
    s = d[1, 2].to_i * 3600 + d[3, 2].to_i * 60 + d[5, 2].to_i
    __sr_out_of_model("an offset of -00") if s == 0 && z.start_with?("-")
    z.start_with?("-") ? -s : s
  end
  def self.range(s)
    raise(ArgumentError, "utc_offset out of range") unless s == :utc || s.abs < 86400
    s
  end
  def self.whole(x)
    __sr_out_of_model("nil as a part of a Time") if x.nil?
    return x if x.is_a?(Integer)
    __sr_out_of_model("a negative fraction as a part of a Time") if x.is_a?(Rational) && x < 0
    return x.to_i if (x.is_a?(Float) && x.finite?) || x.is_a?(Rational)
    __sr_out_of_model("this value as a part of a Time") unless x.is_a?(String)
    __sr_out_of_model("this String as a part of a Time") unless x.match?(/\A[ -~]*\z/)
    raise(ArgumentError, "invalid value for Integer(): #{x.inspect}") unless x.match?(/\A *[-+]?[0-9]+(_[0-9]+)* *\z/)
    x.delete("_ ").to_i
  end
  def self.month(x)
    return 1 if x.nil?
    i = x.is_a?(String) && x.size == 3 ? months.index { |m| m[0, 3].downcase == x.downcase } : nil
    i.nil? ? whole(x) : i + 1
  end
  def self.part(xs, i, default) = xs[i].nil? ? default : whole(xs[i])
  def self.seconds(x)
    return [0, 0, false] if x.nil?
    x.is_a?(Float) || x.is_a?(Rational) ? split(x) : [whole(x), 0, false]
  end
  def self.fit(x, max)
    __sr_out_of_model("a part of a Time far out of range") if x < 0 || x > max
    x
  end
  def self.fields(xs)
    y = whole(xs[0])
    __sr_out_of_model("a Time this far from 1970") if y.abs > 100000000000
    m = fit(month(xs[1]), 15)
    d = fit(part(xs, 2, 1), 31)
    h = fit(part(xs, 3, 0), 31)
    mi = fit(part(xs, 4, 0), 63)
    s = seconds(xs[5])
    fit(s[0], 63)
    [y, m, d, h, mi, s[0], s[1], s[2]]
  end
  def self.outside?(a) = a[1] < 1 || a[1] > 12 || a[2] < 1 || a[3] > 24 || a[4] > 59 || a[5] > 60
  def self.build(a)
    raise(ArgumentError, "mon out of range") if a[1] < 1 || a[1] > 12
    raise(ArgumentError, "mday out of range") if a[2] < 1
    raise(ArgumentError, "hour out of range") if a[3] > 24
    __sr_out_of_model("a time after 24:00") if a[3] == 24 && (a[4] > 0 || a[5] > 0)
    raise(ArgumentError, "min out of range") if a[4] > 59
    raise(ArgumentError, "sec out of range") if a[5] > 60
    [days(a[0], a[1], a[2]) * 86400 + a[3] * 3600 + a[4] * 60 + a[5], a[6], a[7]]
  end
  def self.spills?(a) = civil(days(a[0], a[1], a[2]))[2] != a[2]
  def self.zoned(a, o)
    __sr_out_of_model("Time.new with a part and an offset out of range") if !o.nil? && o != :utc && o.abs >= 86400 && outside?(a)
    s = build(a)
    range(o) unless o.nil?
    __sr_out_of_model("Time.new in UTC with an hour or a second past its end") if o == :utc && (a[3] == 24 || a[5] == 60)
    __sr_out_of_model("Time.new with a day past the end of its month") if !o.nil? && (o == :utc || o < 0) && spills?(a)
    t = Time__sr_v.new(s[0] - (o.nil? ? here : o == :utc ? 0 : o), s[1], s[2], o, nil)
    o == :utc ? t.__sr_time_new : t
  end
  def self.ordered(xs)
    return xs unless xs.size == 10
    [xs[5], xs[4], xs[3], xs[2], xs[1], xs[0]]
  end
  def self.utc(xs)
    __sr_out_of_model("Time.utc with this number of arguments") if xs.empty? || xs.size == 8 || xs.size == 9 || xs.size > 10
    fraction(build(fields(ordered(xs))), xs.size == 7 ? xs[6] : nil, :utc)
  end
  def self.fraction(a, usec, z)
    return Time__sr_v.new(a[0], a[1], a[2], z, nil) if usec.nil?
    u = usec.is_a?(String) ? whole(usec) : usec
    __sr_out_of_model("this value as microseconds") unless u.is_a?(Integer) || u.is_a?(Float) || u.is_a?(Rational)
    raise(ArgumentError, "subsecx out of range") if u < 0 || u >= 1000000
    n = nanos(split(u), 1000)
    Time__sr_v.new(a[0], n[1], n[2], z, nil)
  end
  def self.local(xs)
    __sr_out_of_model("Time.local with this number of arguments") if xs.empty? || xs.size == 8 || xs.size == 9 || xs.size > 10
    a = build(fields(ordered(xs)))
    fraction([a[0] - here, a[1], a[2]], xs.size == 7 ? xs[6] : nil, nil)
  end
  def self.make(xs, z)
    return parse(xs[0], z) if xs.size == 1 && xs[0].is_a?(String)
    __sr_out_of_model("Time.new with this number of arguments") if xs.empty? || (xs.size > 7 && !z.nil?)
    raise(ArgumentError, "wrong number of arguments (given #{xs.size}, expected 0..7)") if xs.size > 7
    __sr_out_of_model("Time.new with two offsets") if xs.size == 7 && !z.nil?
    __sr_out_of_model("Time.new with the name of a month and in:") if !z.nil? && xs[1].is_a?(String) && !xs[1].match?(/[0-9]/)
    o = xs.size == 7 ? xs[6] : z
    a = fields(xs)
    zoned(a, o.nil? ? nil : shift(o))
  end
  def self.parse(s, z)
    m = s.match(/\A(\d\d\d\d)-(\d\d)-(\d\d)[ T](\d\d):(\d\d):(\d\d)(\.(\d+))?( ?(UTC|Z|[-+]([01]\d|2[0-3]):[0-5]\d))?\z/)
    __sr_out_of_model("Time.new with this String") if m.nil? || (!m[8].nil? && m[8].size > 9) || m[10] == "-00:00"
    __sr_out_of_model("Time.new with two offsets") if !m[10].nil? && !z.nil?
    a = fields([m[1], m[2], m[3], m[4], m[5], m[6]])
    a[6] = m[8].ljust(9, "0").to_i unless m[8].nil?
    o = m[10].nil? ? z : m[10]
    zoned(a, o.nil? ? nil : shift(o))
  end
  def self.read(s, m)
    __sr_out_of_model("a Time in this String") if m.nil? || (!m[8].nil? && m[8].size > 9)
    a = fields([m[1], m[2], m[3], m[4], m[5], m[6]])
    a[6] = m[8].ljust(9, "0").to_i unless m[8].nil?
    __sr_out_of_model("a part out of range in a String of a Time") if outside?(a)
    o = shift(m[9])
    __sr_out_of_model("a day past the end of its month in a String of a Time") if spills?(a)
    b = build(a)
    Time__sr_v.new(b[0] - (o == :utc ? 0 : o), b[1], b[2], o, nil)
  end
  def self.to_float(x) = x.is_a?(Time__sr_v) ? x.to_f : Float(x)
  def self.number(x)
    __sr_out_of_model("a Time where a number is expected") if x.is_a?(Time__sr_v) || (x.is_a?(Array) && x.any? { |y| y.is_a?(Time__sr_v) })
    x
  end
  def self.schema(s) = read(s, s.match(/\A(\d\d\d\d)-(\d\d)-(\d\d)T(\d\d):(\d\d):(\d\d)(\.(\d+))?(Z|[-+]([01]\d|2[0-3]):?[0-5]\d)\z/))
  def self.find(s) = read(s, s.match(/\A(\d\d\d\d)-(\d\d)-(\d\d)[ T](\d\d):(\d\d):(\d\d)(\.(\d+))? ?(Z|UTC|[-+]([01]\d|2[0-3]):?[0-5]\d)\z/))
end
