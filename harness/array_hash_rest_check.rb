# frozen_string_literal: true

# Array と Hash の残りの形のランダムな差分テスト（docs/decisions/2026-12-29-array-hash-rest.md）。
#
# Array・Hash のメソッドを、正しい型とそうでない型の引数で呼ぶ。凍結した受け手（FrozenError と引数の例外のどちらが先か）、`Array.new` の引数、
# `fill` の Range、`zip` の相手、演算子の名前を渡す `inject`、`==` の途中で受け手を書き換えるオブジェクトの検索を試す。値、呼んだ後の受け手、
# 例外のクラスと文を CRuby・意味論・Spinel で比べる。
#
#   harness/array_hash_rest_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/array_hash_rest_check.rb [--seed N] [--count N]"
  end
end

class ArrayHashProgram
  ARRAYS = ["[]", "[1, 2, 3]", "[3, 1, 2, 1]", '["b", "a"]', "[nil, 1]", "[[1, 2], [3, 4]]", "[1.5, 2]", "[:a, :b]", "[[1], 2]"].freeze
  HASHES = ["{}", "{a: 1}", '{"x" => 1, "y" => 2}', "{1 => 2, 3 => 4}", "{b: 2, a: 1}"].freeze
  INTEGERS = %w[0 1 2 3 -1 -4 7 2**62 2**63-1 2**63 -2**63 -2**63-1 -2**63-2 2**70].freeze
  ODD = ["nil", "true", ":a", '"1"', "1.9", "-0.5", "1..2", "(0.0 / 0)", "2r", "2i", "/a/", "[2]", "{a: 1}", "Km", "Comparable", "Km.new",
         "StandardError.new", "proc { 1 }", "Set[1]"].freeze
  OPERATORS = %w[:+ :* :- :& :| :max :<=> "+" "nope" :nope nil 3].freeze
  FORMS = [
    ->(g) { "#{g.pick(%w[first last take drop pop shift sample rotate rotate! flatten flatten! cycle combination permutation min max])}(#{g.arg})" },
    ->(g) { "#{g.pick(%w[at delete_at delete include? index rindex count dig fetch values_at slice slice! assoc rassoc << push unshift])}(#{g.arg})" },
    ->(g) { "#{g.pick(%w[concat difference union intersection intersect? product replace transpose zip + - & | * <=> == eql?])}(#{g.either})" },
    ->(g) { "#{g.pick(%w[/ % ** < <= > >= >> ^])}(#{g.arg})" },
    ->(g) { "#{g.pick(%w[concat difference union intersection product zip])}(#{g.either}, #{g.either})" },
    ->(g) { "#{g.pick(%w[slice slice! [] insert fetch fill first])}(#{g.arg}, #{g.arg})" },
    ->(g) { "fill(9, #{g.range})" }, ->(g) { "fill(#{g.range}) { |i| i * 2 }" }, ->(g) { "fill(0, #{g.arg}, #{g.arg})" },
    ->(g) { "fetch(#{g.arg}) { |i| [i] }" }, ->(g) { "zip(#{g.pair}) { |x| p x }" }, ->(g) { "zip(#{g.pair})" },
    ->(g) { "#{g.pick(%w[inject reduce])}(#{g.pick(OPERATORS)})" }, ->(g) { "inject(#{g.arg}, #{g.pick(OPERATORS)})" },
    ->(g) { "#{g.pick(%w[sort! uniq! compact! reverse! shuffle! clear transpose sort uniq])}#{"(#{g.arg})" if g.one_in(3)}" },
    ->(g) { "#{g.pick(%w[inject reduce])}(#{g.arg}, #{g.pick(OPERATORS)}) { |x, y| p x }" }, ->(g) { "count(#{g.arg}) { |x| p x }" },
    ->(g) { "entries { |x| p x }" },
    ->(g) { "send(:[]=, #{g.arg}, #{g.arg})" }, ->(g) { "delete(#{g.arg}) { |x| [:none, x] }" }
  ].freeze
  HASH_FORMS = [
    ->(g) { "#{g.pick(%w[fetch key key? value? delete dig any? assoc rassoc values_at fetch_values except slice])}(#{g.arg})" },
    ->(g) { "#{g.pick(%w[merge merge! update replace == eql? to_a invert <= < >= >])}(#{g.either})" },
    ->(g) { "#{g.pick(%w[merge update])}(#{g.either}, #{g.either})" }, ->(g) { "#{g.pick(%w[+ - * / % ** << >> & | ^])}(#{g.arg})" },
    ->(g) { "store(#{g.arg}, #{g.arg})" }, ->(g) { "fetch(#{g.arg}) { |k| [k] }" }, ->(g) { "zip(#{g.pair})" },
    ->(g) { "#{g.pick(%w[each_pair each each_key each_value map])}.to_a" }, ->(g) { "#{g.pick(%w[clear shift compact! rehash sort min max])}" },
    ->(g) { "#{g.pick(%w[first min max sum])}(#{g.arg})" }, ->(g) { "#{g.pick(%w[inject reduce])}(#{g.pick(OPERATORS)})" }
  ].freeze
  SEARCHES = ["index(K.new(a))", "include?(K.new(a))", "count(K.new(a))", "delete(K.new(a))", "rindex(K.new(a))", "assoc(K.new(a))",
              "rassoc(K.new(a))"].freeze
  EDITS = ["@a.clear", "@a.pop", "@a.shift", "@a << 5 if @a.size < 6", "@a.unshift(0) if @a.size < 6", "@a.delete_at(1)", "@a[0] = 1"].freeze

  def initialize(rng) = @rng = rng
  def pick(xs) = xs.sample(random: @rng)
  def one_in(n) = @rng.rand(n).zero?
  def arg = pick(one_in(2) ? ODD : INTEGERS)
  def either = one_in(3) ? arg : pick(one_in(4) ? HASHES : ARRAYS)
  def edge = pick(["", "0", "1", "-1", "-9", "5", "2**63", "1.5", '"a"', "nil"])

  def range
    lo, hi = edge, edge
    lo = "nil" if lo.empty? && (hi.empty? || hi == '"a"')
    hi = "\"b\"" if lo == '"a"' && !hi.empty? && hi != "nil"
    "(#{lo}#{pick(%w[.. ...])}#{lo == '"a"' || hi != '"a"' ? hi : ""})"
  end

  def pair = Array.new(@rng.rand(1..2)) { pick([either, "(1..2)", "(1..)", "[7, 8].each", "{a: 1}.each", "[4, 5].each_with_index", "Es.new", "Es.new.each_entry"]) }.join(", ")

  def source
    [<<~RUBY, *Array.new(5) { line }].join
      require "set"
      class Km
        def inspect = "km"
      end
      class Es
        include Enumerable
        def each
          yield 1
          yield [2, 3]
        end
      end
      class K
        def initialize(a)
          @a = a
          @n = 0
        end

        def inspect = "k"

        def ==(o)
          @n += 1
          #{pick(EDITS)} if @n == #{@rng.rand(1..3)}
          o == #{@rng.rand(1..4)}
        end
      end

      def tried(r)
        p yield
        p r
      rescue StandardError, NoMemoryError => e
        puts e.class, e.message
        p r
      end

    RUBY
  end

  def line
    case @rng.rand(12)
    when 0 then "n = #{arg}\ntried(0) { Array.new(n) }\n"
    when 1 then "n = #{arg}\nv = #{arg}\ntried(0) { Array.new(n, v) }\n"
    when 2, 3 then "a = #{pick(["[1, 2, 3]", "[1, 3, 4, 1]", "[[1, 2], [3, 4]]", "[2, 2, 2]"])}\ntried(a) { a.#{pick(SEARCHES)} }\n"
    when 4, 5, 6 then "h = #{pick(HASHES)}#{".freeze" if one_in(3)}\ntried(h) { h.#{pick(HASH_FORMS).call(self)} }\n"
    else "a = #{pick(ARRAYS)}#{".freeze" if one_in(3)}\ntried(a) { a.#{pick(FORMS).call(self)} }\n"
    end
  end
end

rng = Random.new(seed)
RandomCompare.compare("array-hash-rest-check", seed, Array.new(count) { ArrayHashProgram.new(rng).source })
