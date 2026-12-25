# frozen_string_literal: true

# IO::Buffer の読み方のランダムな差分テスト（docs/decisions/2026-12-25-io-buffer.md）。
#
#   $CRUBY harness/io_buffer_check.rb [--seed N] [--count N]
#
# いくつかのバッファ（作ったもの・String のもの・切り出したもの・写し）に、値の読み書き・写し・ビットの演算・大きさの変更を続けて行う。
# 例外は、クラスと文を出して続ける。引数には、範囲の外・種類の違うもの・大きい整数を混ぜる。

require_relative "random_compare"

seed = 1
count = 120
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/io_buffer_check.rb [--seed N] [--count N]"
  end
end

class BufferProgram
  TYPES = %w[U8 S8 u16 U16 s16 S16 u32 U32 s32 S32 u64 U64 s64 S64 f32 F32 f64 F64].map { |x| ":#{x}" }.freeze
  VALUES = ["0", "1", "-1", "127", "128", "255", "256", "65535", "-32768", "70000", "2**31", "-2**31", "2**32 - 1", "2**62", "2**63 - 1", "-2**63", "2**64 - 1", "2**64", "1.5", "-0.0", "1e40", "3.99", "nil", '"a"'].freeze

  def initialize(rng) = @rng = rng

  def source
    @names = %w[a b]
    lines = ["a = #{made}", "b = #{made}"] + Array.new(16) { step }
    <<~RUBY
      # Encoding: UTF-8
      def t
        yield
      rescue IO::Buffer::LockedError, IO::Buffer::AllocationError, IO::Buffer::AccessError, IO::Buffer::InvalidatedError, IO::Buffer::MaskError, StandardError => e
        [e.class, e.message]
      end
      #{lines.join("\n")}
      #{@names.map { |x| "p t { #{x}.get_string }, t { #{x}.size }, t { #{x}.valid? }" }.join("\n")}
    RUBY
  end

  private

  def made
    pick(["IO::Buffer.new(#{pick([1, 4, 8, 13, 16, 24])})", "IO::Buffer.for(#{text})", "IO::Buffer.for(#{text}).dup", "IO::Buffer.new(#{pick([8, 16])}, IO::Buffer::#{pick(%w[INTERNAL MAPPED])})"])
  end

  def step
    x = pick(@names)
    if @rng.rand < 0.1 && @names.size < 5
      n = %w[c d e][@names.size - 2]
      @names << n
      return "#{n} = #{pick(["#{x}.dup", "IO::Buffer.new(12)", "IO::Buffer.for(#{text})"])}"
    end
    call = pick([
      -> { "get_value(#{type}, #{at})" }, -> { "get_value(#{type}, #{at})" }, -> { "set_value(#{type}, #{at}, #{value})" }, -> { "set_value(#{type}, #{at}, #{value})" }, -> { "set_value(#{type}, #{at}, #{value})" },
      -> { "get_values([#{type}, #{type}], #{at})" }, -> { "set_values([#{type}, #{type}], #{at}, [#{value}, #{value}])" }, -> { "values(#{type})" }, -> { "values(#{type}, #{at}, #{pick([0, 1, 2, 9])})" },
      -> { "each(#{type}) { |i, v| p [i, v] }.equal?(#{x})" }, -> { "each_byte { |v| p v }.equal?(#{x})" }, -> { "set_string(#{text}, #{at})" }, -> { "set_string(#{text}, #{at}, #{size}, #{at})" },
      -> { "copy(#{pick(@names)}, #{at})" }, -> { "copy(#{pick(@names)}, #{at}, #{size}, #{at})" }, -> { "get_string(#{at})" }, -> { "get_string(#{at}, #{size})" }, -> { "get_string(#{at}, #{size}, \"UTF-8\")" },
      -> { "clear(#{pick([0, 1, 255, 65])}).equal?(#{x})" }, -> { "clear(#{pick([0, 7])}, #{at}, #{size}).equal?(#{x})" }, -> { "resize(#{pick([0, 4, 9, 20, 32])}).equal?(#{x})" }, -> { "slice(#{at}, #{size}).get_string" },
      -> { "slice(#{at}).size" }, -> { "slice(#{at}, #{size}).set_value(:U8, 0, 66)" }, -> { "hexdump" }, -> { "hexdump(#{pick([0, 1, 4])}, #{pick([1, 3, 8])}, #{pick([8, 16, 5])})" }, -> { "size" }, -> { "readonly?" }, -> { "internal?" },
      -> { "external?" }, -> { "mapped?" }, -> { "empty?" }, -> { "null?" }, -> { "free.equal?(#{x})" }, -> { "locked { #{x}.resize(4) }" }, -> { "locked { #{x}.locked? }" }, -> { "locked { #{x}.free }" }, -> { "locked?" },
      -> { "and!(IO::Buffer.for(#{mask})).equal?(#{x})" }, -> { "or!(IO::Buffer.for(#{mask})).equal?(#{x})" }, -> { "xor!(IO::Buffer.for(#{mask})).equal?(#{x})" }, -> { "not!.equal?(#{x})" }, -> { "transfer.size" }, -> { "clear.size" }
    ]).call
    return "p t { (#{x} #{pick(%w[& | ^])} IO::Buffer.for(#{mask})).get_string }" if @rng.rand < 0.05
    return "p t { (~#{x}).get_string }" if @rng.rand < 0.02
    return "p t { #{x} #{pick(%w[<=> == < >=])} #{pick(@names)} }" if @rng.rand < 0.06
    return "p t { IO::Buffer.size_of(#{pick([type, "[#{type}, #{type}]", ":q", "3"])}) }" if @rng.rand < 0.03

    "p t { #{x}.#{call} }"
  end

  def type = @rng.rand < 0.03 ? ":X9" : pick(TYPES)
  def at = pick([0, 0, 0, 1, 2, 3, 4, 7, 8, 12, 40, -1])
  def size = pick([0, 1, 2, 3, 4, 8, 50, "nil"])
  def value = pick(VALUES)
  def text = pick(['"abc"', '"hello world"', '"\x00\xff\x80\x7f"', '"héé"', '""', '"0123456789abcdef"', '"zz".b'])
  def mask = pick(['"\x0f"', '"\xff\x00"', '"abc"', '""'])
  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
RandomCompare.compare("io-buffer-check", seed, Array.new(count) { BufferProgram.new(rng).source }, fresh: true, read_all: true)
