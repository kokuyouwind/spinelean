# frozen_string_literal: true

# クラスが自分で決める約束ごと（docs/decisions/2026-12-25-own-protocols.md）の、ランダムな差分テスト。
#
#   $CRUBY harness/own_protocol_check.rb [--seed N] [--count N]
#
# - forward: 中の値にそのまま渡す `method_missing`。中の値・ほかの値・配列に入れたものを、変換を尋ねる組み込みのメソッドと、
#   引数が2つ以上のブロックに渡す
# - class_hash: クラスの関数 `def self.to_hash`（継承・TypeError・LocalJumpError・途中の凍結）を `merge` などと `**` に渡す
# - own_clone: `freeze:` を受け取る自作の `clone`
#
# CRuby、書き換えた後の CRuby、意味論の結果を比べる。

require_relative "semantics_compare"

class OwnProtocolCase
  KINDS = %i[forward forward class_hash own_clone].freeze
  INNER = ["[3, 1, 2]", "[[1, 2], [3, 4]]", "{ a: 1, b: 2 }", "(1..4)", "\"abc\"", "5", "[]", "nil"].freeze
  CALLS = [".first(2)", ".size", ".sum", ".min", ".max", ".sort", ".to_a", ".count(1)", ".include?(2)", ".inspect", ".reverse", ".map { |x| [x] }", ".each { |x| p x }", ".each { |a, b| p [a, b] }",
           ".map { |a, b| [b, a] }", ".select { |x| x }", ".each_with_index { |x, i| p [i, x] }", ".inject { |a, b| [a, b] }", ".each_slice(2) { |a, b| p [a, b] }", ".find { |a, b| b.nil? }", ".each { |x| break x if x }", ".max_by { |a, b| a.to_s }", ".sort_by { |a, b| b.to_s }", ".flatten", ".join(\"-\")", " + 1", " * 2", "[0]", "[1]", " > 1", ".zip([7, 8])", ".length", ".nope"].freeze

  def initialize(rng)
    @rng = rng
  end

  def source = "#{send(pick(KINDS))}\n"

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x

  # 例外は、クラスと文面を書き出す
  def try(text) = "begin\n  #{text}\nrescue StandardError => e\n  puts \"\#{e.class}: \#{e.message}\"\nend"

  def forward
    sender = pick(%w[send __send__ public_send])
    answer = pick(["", "def respond_to_missing?(name, all = false) = true", "def respond_to_missing?(name, all = false) = @o.respond_to?(name, all)"])
    values = Array.new(4) { chance(0.6) ? "W.new(#{chance(0.2) ? "W.new(#{pick(INNER)})" : pick(INNER)})" : pick(INNER) }
    <<~RUBY
      class W
        def initialize(o) = @o = o
        def method_missing(m, *a, &b) = @o.#{sender}(m, *a, &b)
        #{answer}
      end
      def ask(x) = x#{pick(CALLS)}
      xs = [#{values.join(", ")}]
      #{Array.new(3) { forward_action }.join("\n")}
    RUBY
  end

  def forward_action
    call = pick(CALLS)
    pick([
           "xs.each { |x| #{try("r = x#{call}\n  p r unless r.is_a?(W)").gsub("\n", "\n  ")} }",
           "#{try("r = ask(xs[#{@rng.rand(4)}])\n  p r unless r.is_a?(W)")}",
           "w = W.new(#{pick(INNER)})\n#{try("p w#{call}")}",
           try("p [xs[#{@rng.rand(4)}]].#{pick(["size", "first.nil?", "each { |a, b| p b.nil? }.size", "flatten.size", "each { |x| p x.class }.size"])}")
         ])
  end

  def class_hash
    body = pick(["{ a: 2 }", "(p :hash; { a: 2, b: 3 })", "nil", "1", "(block_given? ? yield : { c: 4 })", "yield", "@h", "($d.freeze; { a: 5 })", "raise(\"no\")"])
    <<~RUBY
      class Source
        @h = { z: 1 }
        def self.to_hash = #{body}
        #{"def to_hash = { i: 1 }" if chance(0.3)}
      end
      class Sub < Source
        #{pick(["@h = { s: 1 }", "", "def self.to_hash = { sub: 1 }"])}
      end
      class Plain; end
      def take(a: 0, **rest) = [a, rest]
      #{Array.new(5) { "$d = { a: 1 }\n#{try(class_hash_action)}\np $d" }.join("\n")}
    RUBY
  end

  def class_hash_action
    k = pick(%w[Source Source Sub Plain Source.new Plain.new 3 nil])
    block = pick(["", "", " { |_, x, y| [x, y] }"])
    pick(["p $d.merge(#{k})#{block}", "p($d.merge(#{k})#{block})", "p($d.merge!(#{k})#{block})", "p($d.update(#{k})#{block})", "p($d.merge({ b: 1 }, #{k})#{block})", "p take(**#{k})", "p $d.replace(#{k})",
          "p #{pick(%w[Source Sub])}.to_hash"])
  end

  def own_clone
    body = pick(["self", "K.new(@n)", "super", "(c = super; c.n = 9; c)", "(freeze = false; super)", "[freeze, @n]", "(p freeze; super)"])
    <<~RUBY
      class K
        attr_accessor :n
        def initialize(n) = @n = n
        def clone(freeze: nil) = #{body}
        #{pick(["def dup = K.new([@n])", "", "def dup = super"])}
      end
      class L < K
        #{"def clone(freeze: nil) = super" if chance(0.3)}
      end
      class Q
        attr_accessor :n
        def initialize(n) = @n = n
      end
      xs = [K.new(1), L.new(2), Q.new(3), K.new(4)#{".freeze" if chance(0.5)}, [5]]
      def look(x) = x.is_a?(Array) ? x : [x.class, x.n, x.frozen?]
      v = #{pick(["true", "false", "nil", "5", ":x"])}
      #{Array.new(4) { "xs.each { |x| #{try("p look(x.#{pick(["clone", "dup", "clone(freeze: true)", "clone(freeze: false)", "clone(freeze: v)", "clone(freeze: nil)"])})").gsub("\n", "\n  ")} }" }.join("\n")}
    RUBY
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 100)
  SemanticsCompare.run("own-protocol-check", opts) { |rng| OwnProtocolCase.new(rng).source }
end
