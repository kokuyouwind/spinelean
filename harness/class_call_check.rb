# frozen_string_literal: true

# クラスの値の `k.f(...) { }`・`k.f(..., &p)`・`k.new`・`k[...]`・`k.members`・`k.frozen?` のランダムな差分テスト
# （docs/decisions/2026-12-25-class-value-calls.md）。クラスの値は、配列に入れてブロックの引数で受けるので、文面からは決まらない。
#
#   harness/class_call_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 150
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/class_call_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

CLASSES = {
  "Tray" => <<~RUBY,
    class Tray
      attr_reader :items
      def initialize(size = 2, &fill)
        @items = []
        size.times { |i| @items << (fill ? fill.call(i) : i) }
      end
      def self.each_slot(n, m = 1)
        n.times { |i| yield i * m }
        :slots
      end
      def self.keep(*xs, &blk) = blk ? blk.call(xs.size) : xs
      def self.pick(tag) = block_given? ? yield(tag) : [name, tag]
      def self.[](*xs) = [:tray, xs]
    end
  RUBY
  "Deep" => <<~RUBY,
    class Deep < Tray
      def self.pick(tag) = super("d" + tag.to_s)
      def self.each_slot(n, m = 2) = yield(n + m)
    end
  RUBY
  "Plain" => <<~RUBY,
    class Plain
      def initialize(a, b = 5)
        @a = block_given? ? yield(a, b) : [a, b]
      end
      def items = @a
    end
  RUBY
  "Pair" => "Pair = Struct.new(:left, :right)\n",
  "Spot" => "Spot = Data.define(:x, :y)\n",
  "Oops" => "class Oops < StandardError; end\n"
}.freeze
CORE = %w[Array Hash String Integer StandardError].freeze
ARGS = ["", "1", "2", "2, 3", "0", "-1", "1, 2, 3", "nil", "\"ab\"", "[4, 5]", "[[1, 2], [3]]", "{ a: 1 }", "{ a: 1 }.freeze", "2.7", ":s"].freeze
BLOCKS = [" { |x| x }", " { |x, y| [x, y] }", " { |x| break [:out, x] }", " { |x| next 9 }", " { |x| total += 1; total }"].freeze
PROCS = ["proc { |x| [x, 1] }", "lambda { |x| x }", "nil"].freeze

sources = Array.new(count) do
  names = CLASSES.keys.sample(rng.rand(2..4), random: rng)
  names |= ["Tray"] if names.include?("Deep")
  names.sort_by! { CLASSES.keys.index(_1) }
  lines = Array.new(8) do
    ks = Array.new(rng.rand(1..3)) { rng.rand(4).zero? ? pick.(CORE) : pick.(names) }
    a = pick.(ARGS)
    f = pick.(%w[new new each_slot keep pick])
    # Struct などのあるファイルの `k.new { }` は読めない
    plain_new = (names - %w[Tray Deep Plain]).any?
    call = case plain_new && f == "new" ? rng.rand(5) : rng.rand(8)
           when 0, 1 then "k[#{a}]"
           when 2 then names.include?("Pair") ? "k.members" : "k.frozen?"
           when 3 then "k.frozen?"
           when 4 then "k.#{f}(#{a})"
           when 5 then "k.#{f}(#{[a, "&#{pick.(%w[pr pr]) }"].reject(&:empty?).join(", ")})"
           else "k.#{f}#{"(#{a})" unless a.empty?}#{pick.(BLOCKS)}"
           end
    pr = call.include?("&pr") ? "pr = #{pick.(PROCS)}; " : ""
    "[#{ks.join(", ")}].each { |k| tried { #{pr}total = 0; shown(#{call}) } }"
  end
  [*names.map { CLASSES.fetch(_1) }, <<~RUBY, *lines].join("\n") + "\n"
    def shown(v)
      case v
      when Array, Hash, String, Integer, Symbol, nil, true, false then p v
      else puts(v.class)
      end
      p v.items if v.class.to_s == "Tray" || v.class.to_s == "Deep" || v.class.to_s == "Plain"
      p v.to_a if v.class.to_s == "Pair"
    end
    def tried
      yield
    rescue NoMethodError, ArgumentError, TypeError, LocalJumpError => e
      puts e.class, e.message
    end
  RUBY
end
RandomCompare.compare("class-call-check", seed, sources)
