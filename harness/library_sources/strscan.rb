# `require "strscan"` の StringScanner を、spinelean の Ruby で書いたもの（docs/decisions/2026-12-23-library-rewrite.md）。
# 1行に1つの文だけを書く（読むプログラムの `require` の行に、`;` でつないで入れるため）。
class StringScanner
  def initialize(string)
    @string = string
    @pos = 0
    @prev = 0
    @from = 0
    @groups = nil
  end
  def __sr_match(pattern, anchored)
    @groups = nil
    rest = @string.byteslice(@pos, @string.bytesize)
    if pattern.is_a?(String)
      if anchored
        return nil unless rest.start_with?(pattern)
        skipped = 0
      else
        at = rest.index(pattern)
        return nil if at.nil?
        skipped = rest[0, at].bytesize
      end
      @groups = [pattern]
    else
      __sr_out_of_model("StringScanner with a pattern other than Regexp and String") if pattern.nil? || pattern.is_a?(Numeric) || pattern.is_a?(Symbol)
      m = rest.match(pattern)
      return nil if m.nil?
      skipped = m.pre_match.bytesize
      return nil if anchored && skipped > 0
      @groups = m.to_a
    end
    @prev = @pos
    @from = @pos + skipped
    @from + @groups[0].bytesize
  end
  def __sr_step(pattern, anchored, advance, text)
    to = __sr_match(pattern, anchored)
    return nil if to.nil?
    from = @pos
    @pos = to if advance
    text ? @string.byteslice(from, to - from) : to - from
  end
  def scan(pattern) = __sr_step(pattern, true, true, true)
  def scan_until(pattern) = __sr_step(pattern, false, true, true)
  def check(pattern) = __sr_step(pattern, true, false, true)
  def check_until(pattern) = __sr_step(pattern, false, false, true)
  def skip(pattern) = __sr_step(pattern, true, true, false)
  def skip_until(pattern) = __sr_step(pattern, false, true, false)
  def match?(pattern) = __sr_step(pattern, true, false, false)
  def exist?(pattern) = __sr_step(pattern, false, false, false)
  def scan_full(pattern, advance, text) = __sr_step(pattern, true, advance, text)
  def search_full(pattern, advance, text) = __sr_step(pattern, false, advance, text)
  def getch
    @groups = nil
    return nil if @pos >= @string.bytesize
    c = @string.byteslice(@pos, @string.bytesize)[0]
    @groups = [c]
    @prev = @pos
    @from = @pos
    @pos += c.bytesize
    c
  end
  def matched = @groups.nil? ? nil : @groups[0]
  def matched? = !@groups.nil?
  def matched_size = @groups.nil? ? nil : @groups[0].bytesize
  def pre_match = @groups.nil? ? nil : @string.byteslice(0, @from)
  def post_match = @groups.nil? ? nil : @string.byteslice(@from + @groups[0].bytesize, @string.bytesize)
  def [](i)
    return nil if @groups.nil?
    __sr_out_of_model("StringScanner#[] with an argument other than Integer") unless i.is_a?(Integer)
    @groups[i]
  end
  def captures = @groups.nil? ? nil : @groups.drop(1)
  def size = @groups.nil? ? nil : @groups.size
  def peek(n) = @string.byteslice(@pos, n)
  def peek_byte = @string.getbyte(@pos)
  def eos? = @pos >= @string.bytesize
  def rest = @string.byteslice(@pos, @string.bytesize)
  def rest? = @pos < @string.bytesize
  def rest_size = @string.bytesize - @pos
  def pos = @pos
  def pos=(n)
    to = n < 0 ? n + @string.bytesize : n
    raise(RangeError, "index out of range") if to < 0 || to > @string.bytesize
    @pos = to
  end
  def pointer = @pos
  def pointer=(n)
    self.pos = n
  end
  def charpos = @string.byteslice(0, @pos).size
  def string = @string
  def string=(s)
    @string = s
    @pos = 0
    @groups = nil
  end
  def reset
    @pos = 0
    @groups = nil
    self
  end
  def terminate
    @pos = @string.bytesize
    @groups = nil
    self
  end
  def unscan
    __sr_out_of_model("StringScanner#unscan without a match") if @groups.nil?
    @pos = @prev
    @groups = nil
    self
  end
  def bol? = @pos == 0 || @string.getbyte(@pos - 1) == 10
  def beginning_of_line? = bol?
  def inspect
    return "#<StringScanner fin>" if @pos >= @string.bytesize
    __sr_out_of_model("StringScanner#inspect of a String with non-ASCII characters") unless @string.ascii_only?
    after = @string.bytesize - @pos > 5 ? @string.byteslice(@pos, 5) + "..." : rest
    return "#<StringScanner 0/#{@string.bytesize} @ #{after.inspect}>" if @pos == 0
    before = @pos > 5 ? "..." + @string.byteslice(@pos - 5, 5) : @string.byteslice(0, @pos)
    "#<StringScanner #{@pos}/#{@string.bytesize} #{before.inspect} @ #{after.inspect}>"
  end
end
