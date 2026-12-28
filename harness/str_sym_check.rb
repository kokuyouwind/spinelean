# frozen_string_literal: true

# String と Symbol のメソッドのランダムな差分テスト（docs/decisions/2026-12-28-string-symbol-rest.md）。
#
# UTF-8・ASCII-8BIT・壊れた UTF-8 の String（書き換えできるもの、凍結したもの、書き換えないもの）と Symbol に、エンコーディングの変換、
# 位置の指定つきの書き換え、`split`・`index`・`match`・`clamp`・`between?` などを、正しい型とそうでない型の引数で呼ぶ。値・クラス・
# エンコーディング、呼んだ後の受け手、例外のクラスと文を CRuby・意味論・Spinel で比べる。
#
#   harness/str_sym_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/str_sym_check.rb [--seed N] [--count N]"
  end
end

class StringSymbolProgram
  TEXTS = ['""', '"abc"', '"a b  c "', '"héé"', '"日本"', '"a\\0b"', '"Az9"', '"a.b*"', '"0d12"', '"1_2e3"', '"-7x"', '"a\\nb\\n"'].freeze
  BYTES = ['"abc".b', '"\\xFFa\\xFE".b', '"é".b', '"zZ9".b', '"".b', '"\\xFFab"', '"a\\xC3"', '"\\x80"'].freeze
  SYMBOLS = %w[:abc :b :"a\ b" :"é" :Az].freeze
  ENCODINGS = ['"UTF-8"', '"BINARY"', '"ASCII-8BIT"', '"utf-8"', '"nope"', '"US-ASCII"', '""', "Encoding::UTF_8", "Encoding::BINARY", "nil", "3"].freeze
  INTEGERS = %w[0 1 2 -1 -2 5 -9 2**40 -2**70].freeze
  ODD = ["nil", "1", "1.7", "-0.5", ":a", "true", "1..2", "[1]", "/b/", '"b"', '"é"', '"\\xFF".b', '"b".b'].freeze
  PATTERNS = ['"b"', '"."', '" "', '""', '"a*"', '"é"', "/b/", "/(b)?c/", "/./", "/[[:alpha:]]/"].freeze
  FORMS = [
    ->(g) { "encode(#{g.pick(ENCODINGS)})" }, ->(g) { "force_encoding(#{g.pick(ENCODINGS)})" }, ->(g) { "encode!(#{g.pick(ENCODINGS)})" },
    ->(g) { "scrub#{g.pick(["", "!"])}#{g.pick(["", "(#{g.text})", "(#{g.pick(ODD)})"])}" },
    ->(g) { "#{g.pick(%w[ljust rjust center])}(#{g.pick(%w[0 1 4 7 nil 2.6 -3])}#{g.pick(["", ", #{g.text}", ", #{g.pick(ODD)}"])})" },
    ->(g) { "#{g.pick(%w[upcase downcase capitalize swapcase])}#{g.pick(["", "!"])}#{g.pick(["", "(:ascii)", "(:nope)", "(#{g.pick(ODD)})"])}" },
    ->(g) { "#{g.pick(%w[succ next succ! chop chop! strip strip! reverse reverse! sum hex oct to_i to_c to_f ord chr dump])}" },
    ->(g) { "to_i(#{g.pick(%w[2 10 16 36 1 0])})" },
    ->(g) { "#{g.pick(%w[index rindex byteindex byterindex])}(#{g.pick(PATTERNS)}#{g.pick(["", ", #{g.pick(INTEGERS)}", ", #{g.pick(ODD)}"])})" },
    ->(g) { "#{g.pick(%w[match? start_with? end_with? include?])}(#{g.pick(PATTERNS)}#{", #{g.pick(INTEGERS)}" if g.one_in(4)})" },
    ->(g) { "match(#{g.pick(PATTERNS)}#{", #{g.pick(INTEGERS)}" if g.one_in(3)})&.to_a" },
    ->(g) { "split(#{g.pick(PATTERNS + %w[nil 1 :a 2.5])}#{", #{g.pick(%w[0 1 2 -1 5])}" if g.one_in(2)})" },
    ->(g) { "insert(#{g.pick(INTEGERS)}, #{g.any})" },
    ->(g) { "slice!(#{g.spot})" }, ->(g) { "slice(#{g.spot})" },
    ->(g) { "send(:[]=, #{g.spot}, #{g.any})" },
    ->(g) { "#{g.pick(%w[prepend concat])}(#{g.any}#{", #{g.any}" if g.one_in(3)})" }, ->(g) { "replace(#{g.any})" },
    ->(g) { "append_as_bytes(#{g.any})" }, ->(g) { "setbyte(#{g.pick(INTEGERS)}, #{g.pick(%w[65 97 48 200 300 nil])})" },
    ->(g) { "between?(#{g.any}, #{g.any})" }, ->(g) { "clamp(#{g.any}, #{g.any})" }, ->(g) { "#{g.pick(%w[<=> casecmp casecmp?])}(#{g.any})" },
    ->(g) { "lines(#{g.any})" }, ->(g) { "each_line(#{g.any}).to_a" }, ->(g) { "upto(#{g.pick(['"abf"', '"zz"', "3", "nil", ":a"])}).first(3)" },
    ->(g) { "delete_#{g.pick(%w[prefix suffix])}#{g.pick(["", "!"])}(#{g.any})" }, ->(g) { "to_sym" }, ->(g) { "* #{g.pick(%w[0 3 -1 1.9 nil 2**70])}" }
  ].freeze
  SYMBOL_FORMS = [
    ->(g) { "between?(#{g.either}, #{g.either})" }, ->(g) { "clamp(#{g.either}, #{g.either})" }, ->(g) { "#{g.pick(%w[<=> casecmp casecmp?])}(#{g.either})" },
    ->(g) { "match?(#{g.pick(PATTERNS)}#{", #{g.pick(INTEGERS)}" if g.one_in(3)})" }, ->(g) { "match(#{g.pick(PATTERNS)})&.to_a" },
    ->(g) { "#{g.pick(%w[start_with? end_with?])}(#{g.pick(PATTERNS)})" }, ->(g) { "[](#{g.spot})" },
    ->(g) { "#{g.pick(%w[succ upcase downcase capitalize swapcase length to_proc.call("x") inspect encoding])}" }
  ].freeze

  def initialize(rng) = @rng = rng
  def pick(xs) = xs.sample(random: @rng)
  def one_in(n) = @rng.rand(n).zero?
  def text = pick(one_in(3) ? BYTES : TEXTS)
  def any = one_in(3) ? pick(ODD) : text
  def either = one_in(3) ? pick(ODD) : pick(SYMBOLS)

  def spot
    case @rng.rand(7)
    when 0, 1 then pick(INTEGERS)
    when 2 then "#{pick(INTEGERS)}, #{pick(%w[0 1 2 9 -1 nil 1.5])}"
    when 3 then "#{@rng.rand(-3..4)}#{pick(%w[.. ...])}#{pick(["", "2", "-1", "9"])}"
    when 4 then pick(PATTERNS)
    when 5 then "/(b)(c)?/, #{pick(%w[0 1 2 3 -1])}"
    else pick(ODD)
    end
  end

  def receiver
    s = text
    pick(["#{s}.dup", "#{s}.dup", "+#{s}", "#{s}.freeze", s, "[#{s}, 1][0]"])
  end

  def source
    [<<~RUBY, *Array.new(4) { line }].join
      def show(v)
        case v
        when String then puts "\#{v.inspect} \#{v.encoding unless v.ascii_only?} \#{v.valid_encoding?}"
        when Array then p v.size
          v.each { |x| show(x) }
        else p v
        end
      end

      def tried(s)
        show(yield)
        show(s)
      rescue StandardError, NoMemoryError => e
        puts e.class, e.message
        show(s)
      end

    RUBY
  end

  def line
    return "s = #{pick(SYMBOLS)}\ntried(s) { s.#{pick(SYMBOL_FORMS).call(self)} }\n" if one_in(5)

    "s = #{receiver}\ntried(s) { s.#{pick(FORMS).call(self)} }\n"
  end
end

rng = Random.new(seed)
RandomCompare.compare("str-sym-check", seed, Array.new(count) { StringSymbolProgram.new(rng).source })
