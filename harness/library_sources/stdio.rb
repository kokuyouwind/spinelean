# 標準出力・標準エラー出力を値として使うときの代わりのクラスを、spinelean の Ruby で書いたもの（docs/decisions/2026-12-24-standard-streams.md）。
# 意味論の結果は標準出力だけなので、標準エラー出力に書くものは、文字列にするだけで捨てる。
# クラスに `puts` などを定義できないので、`x.puts` は `Port__sr.puts_on(x, …)` が呼び分ける。1行に1つの文だけを書く。
class IO
  def __sr_library = nil
  def initialize(out)
    @out = out
    @sync = !out
  end
  def write(*xs)
    ss = xs.map { |x| "#{x}" }
    ss.each { |s| print(s) } if @out
    ss.sum { |s| s.bytesize }
  end
  def <<(x)
    write(x)
    self
  end
  def putc(x)
    write(Port__sr.char(x))
    x
  end
  def ==(other) = other.is_a?(IO) && (other.fileno - fileno).zero?
  def flush = self
  def sync = @sync
  def sync=(x)
    @sync = x ? true : false
    x
  end
  def fileno = @out ? 1 : 2
  def to_i = fileno
  def inspect = @out ? "#<IO:<STDOUT>>" : "#<IO:<STDERR>>"
end

module Port__sr
  def self.two(o, s, t)
    __SR_ONE__
    o.write(s, t)
  end
  def self.line(o, s) = s.empty? ? o.write("\n") : s.end_with?("\n") ? o.write(s) : two(o, s, "\n")
  def self.lines(o, xs)
    o.write("\n") if xs.empty?
    xs.each { |x| item(o, x, []) }
  end
  # outer は、いま要素を出している途中の配列。その中にまた出てきたら [...]
  def self.item(o, x, outer)
    __sr_out_of_model("puts of a deeply nested Array") if outer.size > 100
    if x.is_a?(Array)
      return line(o, "[...]") if outer.any? { |y| y.equal?(x) }
      x.each { |y| item(o, y, outer + [x]) }
    else
      line(o, "#{x}")
    end
  end
  def self.char(x)
    return x[0] || "" if x.is_a?(String)
    raise(TypeError, "no implicit conversion from nil to integer") if x.nil?
    raise(TypeError, "no implicit conversion of #{x} into Integer") if x.is_a?(TrueClass) || x.is_a?(FalseClass)
    __sr_out_of_model("putc of this value") unless x.is_a?(Integer) || x.is_a?(Float)
    (x.to_i & 255).chr
  end
  def self.give(o, x) = o.write(__SR_GIVEN__)
  def self.check(o, name)
    return o if __SR_WRITER__
    raise(TypeError, "#{name} must have write method, #{o.class} given")
  end
  def self.puts_on(o, xs)
    if __SR_STREAM__
      lines(o, xs)
      return nil
    end
    return o.__sr_puts(*xs) if __SR_PUTS__
    return o.puts if xs.empty?
    xs.each { |x| o.puts(x) }
    nil
  end
  def self.print_on(o, xs)
    return print_to(o, xs) if __SR_STREAM__
    return o.__sr_print(*xs) if __SR_PRINT__
    return o.print if xs.empty?
    xs.each { |x| o.print(x) }
    nil
  end
  # xs は、書式に当てはめた1つの文字列。printf を持つのは IO と StringIO だけで、ほかは private な Kernel#printf の NoMethodError
  def self.printf_on(o, xs)
    return print_to(o, xs) if __SR_STREAM__
    o.printf("%s", xs[0])
  end
  def self.puts_to(o, xs)
    return o.__sr_puts(*xs) if __SR_PUTS__
    lines(o, xs)
    nil
  end
  def self.print_to(o, xs)
    __SR_LAST_LINE__ if xs.empty?
    xs.each { |x| give(o, x) }
    nil
  end
  def self.putc_to(o, x)
    return o.putc(x) if __SR_PUTC__
    o.write(char(x))
    x
  end
  def self.p_to(o, xs)
    xs.each { |x| two(o, x.inspect, "\n") }
    xs.size > 1 ? xs : xs[0]
  end
  def self.show(x, o)
    give(o, x)
    nil
  end
  def self.caution(o, xs)
    return nil if xs.empty?
    b = Port__sr_text.new
    lines(b, xs)
    o.write(b.text)
    nil
  end
end

class Port__sr_text
  def initialize
    @text = +""
  end
  def write(*xs)
    xs.each { |x| @text << x }
    0
  end
  def text = @text
end
