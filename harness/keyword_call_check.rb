# frozen_string_literal: true

# 組み込みのメソッドに渡すキーワード引数の残り（harness/source_rewrite_keyword_calls.rb）と、引数の数が合わない呼び出し
# （harness/source_rewrite_counts.rb）の書き換えの、ランダムな差分テスト（docs/decisions/2026-12-25-keyword-calls.md）。
#
#   $CRUBY harness/keyword_call_check.rb [--seed N] [--count N]
#
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了ステータスを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

class KeywordCallProgram
  FLAGS = %w[true false nil 1 note(true)].freeze
  # いろいろなメソッドに渡す `**h`・知らないキーワードなど
  EXTRA = ["**e", "**e", "**n", "**{}", "zz: 1", "zz: note(1), yy: 2", "**o", "**e, zz: 3"].freeze
  TEXTS = ["\"a\\nb\\n\"", "\"\"", "\"x,y,\"", "\"é\\r\\nz\"", "note(\"k\\nl\")", "\"abc\""].freeze
  # 受け手（組み込みの値と、同じ名前のメソッドを持たない自作のクラスのオブジェクト）
  VALUES = ["[3, 1]", "[]", "{ a: 1 }", "\"ab\"", ":s", "7", "2.5", "nil", "true", "(1..3)", "Rational(1, 2)", "K.new", "proc { |x| x }", "note([1])", "xs", "h"].freeze
  NAMES = %i[size length first last push pop index include? fetch keys values merge upcase reverse to_a to_i to_s abs succ round empty? key? delete slice take drop
             min max sum count zip join split sub tr center chars ord chr times gcd divmod between? clamp dig values_at rotate insert concat any? all? find
             map select nil? frozen? is_a? respond_to? itself hash call arity begin end cover? each_slice flatten uniq compact transpose assoc invert store].freeze
  ERRORS = "ArgumentError, TypeError, NoMethodError, KeyError, IndexError, FrozenError, RangeError, EncodingError, FloatDomainError, LocalJumpError, EOFError"

  def initialize(rng) = @rng = rng

  def source
    lines = Array.new(3) { "begin; #{shown_line}; rescue #{ERRORS} => err; p err.class, err.message; end" }
    ["def note(v) = (puts \"note \#{v.inspect}\"; v)", "class K; def own = 1; end", "class E < StandardError; end", "xs = [1, 2]", "h = { j: 1 }", "e = {}", "n = nil", "w = 1", "o = { half: :even }", "fl = #{pick(FLAGS)}", "ks = [String, Hash, K]", *lines].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def extra(*own) = pick([*own, *own, pick(EXTRA)])

  def pos(*list) = pick(["", "", *list.map { "#{_1}, " }])

  # 番地の出る行は、動かすたびに出力が変わる。Array の `find(1, 2)` は意味論の誤り（決定の記録の「直していない意味論の誤り」）が見つかっているので作らない
  def shown_line
    l = line
    l = line while l.match?(/(?:K\.new|proc).*\b(?:to_s|itself|hash)\b/) || l.match?(/\Ap\(\((?:\[|note|xs).*\bfind\b.*,/)
    l
  end

  def line
    case @rng.rand(20)
    when 0 then "p #{pick(%w[2.5 -3.5 5 15 Rational(5,2) 2.675])}.round(#{pos("1", "-1", "0", "1, 2")}#{extra("half: note(:even)", "half: (fl ? :down : :up)", "half: :even, **e", "**o")})"
    when 1 then "p #{pick(TEXTS)}.lines(#{pos("\",\"", "note(\",\")", "\"\\n\", 1")}#{extra("chomp: fl", "chomp: true, **e", "chomp: !fl")})"
    when 2 then "#{pick(["p", ""])}(#{pick(TEXTS)}.each_line(#{pos("\",\"")}#{extra("chomp: fl", "chomp: true, **e")})#{pick([" { |l| p l }", ".to_a", ".size", ".map(&:size)", ".with_index.to_a"])})"
    when 3 then "m = \"k=v\".match(/(?<a>\\w)=(?<b>#{pick(%w[\\w x?])})/); p m.named_captures(#{extra("symbolize_names: fl", "symbolize_names: true, **e")})"
    when 4 then "p \"abcdef\".#{pick(%w[unpack unpack1])}(\"#{pick(["a2", "C*", "a x a"])}\", #{extra("offset: xs[1]", "offset: 1, **e", "offset: note(6)", "offset: 9")})"
    when 5 then "x = #{pick(["[1]", "+\"s\"", "{ a: 1 }", "7", "nil", "K.new", "[3].freeze", "2.5"])}; y = x.clone(#{extra("freeze: fl", "freeze: true, **e", "freeze: note(false)")}); p y.frozen?, y.equal?(x)"
    when 6, 7 then "p #{pick(["\"a\\u00e9b\"", "\"abc\"", "\"a\\xffb\".b", "\"a\\r\\nb\\n\"", "\"\\u00e9\\u3042\"", "\"z\\xff\"", "\"q\".b"])}.encode(#{pos("\"US-ASCII\"", "\"UTF-8\"", "\"US-ASCII\", \"UTF-8\"", "\"UTF-8\", \"US-ASCII\"", "\"UTF-8\", \"BINARY\"", "\"UTF-8\", \"ASCII-8BIT\"")}#{encoding_options}).bytes"
    when 8 then "s = String.new(#{pos("\"ab\"", "note(\"é\")", "nil", "5", "\"a\", \"b\"")}#{extra("capacity: 10", "encoding: \"ASCII-8BIT\"", "encoding: \"UTF-8\", capacity: note(3)", "encoding: nil", "capacity: \"x\"")}); p s.bytes, s.encoding.to_s, s.frozen?"
    when 9 then "g = Hash.new(#{pos("0", "note([])", "1, 2")}#{extra("capacity: 3", "capacity: note(3), **e", "capacity: \"3\"", "capacity: nil")}); p g, g[1]"
    when 10 then "x = #{pick(["E", "RuntimeError", "ArgumentError"])}.new(#{pick(["\"a\\nb\"", "\"\"", "\"m\"", "\"m\\n\"", "\"a\\n\\nb\\n\""])}); p x.detailed_message(#{extra("highlight: true", "highlight: fl", "highlight: false")})"
    when 11 then "p #{pick(%w[format sprintf])}(\"#{pick(["%<a>05d", "%{a}", "%<z>d %<a>d", "%<a>d|%d", "%d|%<a>d", "%s %s", "%%%{b}", "x%{z}"])}\", #{pos("5", "note(5)", "1, 2", "w")}#{pick(["a: 12, b: 3", "b: note(1), a: note(9)", "a: 3", "a: (w = 9), b: w", "b: w, a: (w = 8)"])})"
    when 12 then "p #{pick(%w[Rational Complex])}(#{pick(["\"1/3\"", "\"x\"", "nil", "[1]", "0.5", "true", "false", "2"])}#{pick(["", "", ", 2"])}, exception: #{pick(["fl", "!fl", "note(false)", "true", "false"])})"
    when 13 then "p((#{pick(VALUES)}).#{pick(%w[send public_send __send__])}(:#{pick(NAMES)}, #{pos("1")}#{pick(["k: 1", "**e", "**h", "**n"])}))"
    when 14 then "p warn(#{pos("\"w\"", "note(\"w\")")}#{pick(["**e", "uplevel: xs[0]", "uplevel: -xs[0]", "category: nil", "zz: 1"])}), GC.start(#{extra("full_mark: true", "immediate_sweep: fl", "full_mark: false, **e")})"
    when 15 then "k = ks[#{@rng.rand(3)}]; p k.new(#{pos("\"q\"")}#{pick(["**e", "capacity: 4", "**n", "zz: 1"])}).to_s.size"
    when 16 then "p #{pick(["proc { |a, b| }", "->(a, b = 1) {}", "proc { |a, *r, k:, j: 1, **w, &b| }", "lambda { |(a, b), c| }", "proc { _1 + _2 }", "proc {}", "proc { it }"])}.parameters(lambda: #{pick(%w[true false nil 1])})"
    when 17 then "p((#{pick(VALUES)}).#{pick(NAMES)}(#{pos("1", "\"b\"")}#{pick(["k: 1", "**e", "**h", "**n", "k: note(1), **h"])}))"
    else "p((#{pick(VALUES)}).#{pick(NAMES)}#{pick(["", "(1)", "(1, 2)", "(1, 2, 3)", "(note(1), note(2), 3, 4)", "(w, (w = 2))", "((xs = [w]), w, (w = 2))", "(&:to_s)", "(1, &:to_s)", "(1, 2, 3, &:to_s)"])})"
    end
  end

  def encoding_options
    pick(["undef: :replace", "invalid: :replace", "invalid: :replace, undef: :replace", "undef: (fl ? :replace : nil), replace: \"?\"", "invalid: :replace, undef: :replace, replace: note(\"\")", "universal_newline: true", "crlf_newline: fl", "cr_newline: true",
          "undef: :bad", "invalid: 1", "replace: \"x\"", "replace: 5", "**e", "zz: 1", "undef: :replace, **e"])
  end
end

# 乱数では出にくい形（自作の同名のメソッドや定数、評価の順、break、freeze したもの）
KEYWORD_CALL_CASES = <<'RUBY'.lines.freeze
fl = true; r = "a\nb\n".each_line(chomp: fl) { |l| break l + "!" }; p r
e = {}; begin; "é".dup.freeze.encode!("US-ASCII", **e); rescue => x; p x.class; end
e = {}; begin; "a".dup.freeze.encode!("US-ASCII", undef: (e.empty? ? :bad : :replace)); rescue => x; p x.class; end
module M; class Hash; end; def self.f(e) = Hash.new(capacity: 3, **e).class; end; begin; p M.f({}); rescue ArgumentError => x; p x.message; end
module M; Hash = Struct.new(:capacity, keyword_init: true); def self.f(v) = Hash.new(capacity: v); end; p M.f(3).capacity
module M; class KeyError < StandardError; def initialize(m, key:) = super("#{m}#{key}"); end; def self.f = KeyError.new("a", key: 1).message; end; p M.f
module M; class KeyError < StandardError; end; def self.f = KeyError.new("a", key: 1).message; end; begin; p M.f; rescue ArgumentError => x; p x.message; end
module M; module GC; def self.start(full_mark:) = 7; end; def self.f(v) = GC.start(full_mark: v); end; p M.f(true)
class K; def ==(o) = true; end; begin; p "é".encode("US-ASCII", undef: K.new); rescue => x; p x.class; end
class K; attr_accessor :a; def initialize_copy(o) = (puts "copy"); end; f = false; x = K.new; x.a = [1]; y = x.clone(freeze: f); p y.a.equal?(x.a), y.frozen?
class K; def initialize_copy(o) = (puts "copy"); end; f = true; x = K.new; y = x.clone(freeze: f); p y.frozen?
s = "é"; p s.encode("US-ASCII", undef: (s = "zz"; :replace)), s
xs = [1]; e = { a: 1 }; p xs.push((xs = [9]; 2), **e), xs
class K; def include?(x) = x; end; e = {}; e2 = { a: 1 }; p K.new.include?(**e2); begin; p K.new.include?(**e); rescue ArgumentError => x; p x.message; end
class S2 < String; end; v = :replace; r = S2.new("é").encode("US-ASCII", undef: v); p r, r.class
r = "a\nb\n".each_line(chomp: true) { |l| break l + "!" }; p r
r = "a\nb\n".lines(chomp: true) { |l| break l + "!" }; p r
fl = true; r = "a\nb\n".each_line(chomp: fl) { |l| [1].each { |q| break }; break if l == "b" }; p r
fl = true; r = "a\nb\n".each_line(chomp: fl) { |l| [1].each { |q| break }; while true do break; end }; p r
fl = true; s = "a\nb\n"; 2.times { |i| p(s.each_line(chomp: fl) { |l| (i == 0 and break l, i); p l }) }
module M; class Hash; def self.new(capacity:) = 5; end; def self.f = Hash.new(capacity: 3); end; p M.f
module M; class String; def initialize(capacity: 1) = @c = capacity; def c = @c; end; def self.f = String.new(capacity: 3).c; end; p M.f
class K; def freeze = (puts "fr"; self); end; x = K.new.clone(freeze: true); p x.frozen?
class K; def freeze = (puts "fr"; self); end; f = true; x = K.new.clone(freeze: f); p x.frozen?
class K; def frozen? = true; end; f = false; x = K.new.clone(freeze: f); p x.frozen?
x = Object.new; def x.hi = 3; f = false; y = x.clone(freeze: f); p y.hi
class K; end; x = K.new; def x.hi = 3; f = true; y = x.clone(freeze: f); p y.hi, y.frozen?
class K; def round(half: 0) = half; end; f = 3; [K.new, 2.5].each { |v| p v.round(half: (v.is_a?(Float) ? :down : f)) }
class K; def round(h) = h; end; f = :down; [K.new, 2.5].each { |v| p v.round(half: f) }
class K; def round(a, b = 0) = [a, b]; end; f = :down; e = {}; [K.new, 25.0].each { |v| p v.round(1, **e) }
class K; def lines(h) = h; end; class L < K; end; f = true; p L.new.lines(chomp: f), "a\n".lines(chomp: f)
RUBY

if $PROGRAM_NAME == __FILE__
  opts = { seed: 7, count: 200 }
  OptionParser.new do |o|
    o.on("--seed N", Integer) { opts[:seed] = _1 }
    o.on("--count N", Integer) { opts[:count] = _1 }
  end.parse!
  rng = Random.new(opts[:seed])
  sources = Array.new(opts[:count]) { KeywordCallProgram.new(rng).source }
  bad = sources.find { !Prism.parse(_1).success? }
  abort "keyword-call-check: 作ったプログラムに文法の誤りがあります\n#{bad}" if bad
  sources.concat(KEYWORD_CALL_CASES)
  compare_rewrites("keyword-call-check", sources, "seed #{opts[:seed]}")
end
