# frozen_string_literal: true

# ないメソッドの呼び出しと `respond_to?` のランダムな差分テスト（docs/decisions/2026-12-25-missing-methods.md）。
#
# 組み込みの値・ファイルのクラスのオブジェクト・クラスの値などに、CRuby の組み込みのクラスのどれかが持つ名前と、作った名前を、呼ぶか
# `respond_to?` で尋ねる。NoMethodError の文と、true・false を比べる。あるメソッドを呼んだときの値は比べない（ほかの検査の仕事）。
#
#   harness/missing_method_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/missing_method_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

CLASSES = {
  "Plain" => "class Plain; def initialize(x = 1) = @x = x; attr_reader :x; def self.make = new(2); end",
  "Child" => "class Child < Plain; attr_writer :x; def grown = 3; end",
  "Mixed" => "module Extra; def extra = 4; end; class Mixed; include Extra; end",
  "Ordered" => "class Ordered; include Comparable; def <=>(other) = 0; end",
  "Walked" => "class Walked; include Enumerable; def each; yield 1; yield 2; end; end",
  "Pair" => "Pair = Struct.new(:left, :right)",
  "Point" => "Point = Data.define(:a, :b)",
  "Oops" => "class Oops < ArgumentError; end"
}.freeze
OBJECTS = {
  "Plain" => ["Plain.new"], "Child" => ["Child.new"], "Mixed" => ["Mixed.new"], "Ordered" => ["Ordered.new"], "Walked" => ["Walked.new"],
  "Pair" => ["Pair.new(1, 2)"], "Point" => ["Point.new(a: 1, b: 2)"], "Oops" => ['Oops.new("m")']
}.freeze
VALUES = ["5", "-1.5", "nil", "true", "false", ":sym", '"text"', '+"text"', "[1, 2]", "{ k: 1 }", "(1..3)", "(1.0..2.0)", '("a".."c")', "3r", "2i", "/x/",
          "[1].each", "(1..4).each_slice(2)", "1.step(5, 2)", "-> { 1 }", "Set[1]", 'KeyError.new("k")', 'RuntimeError.new("r")', '"ab".match(/a/)'].freeze
CORE = %w[Integer Float String Symbol Array Hash Range Proc NilClass Set Rational Complex Enumerator Regexp Time Struct StandardError Object].freeze
UNAWARE = ["nil", "true", "false", ":sym", "[1, 2]", "{ k: 1 }", "(1..3)", "(1.0..2.0)", '("a".."c")', "-> { 1 }", 'KeyError.new("k")',
           'RuntimeError.new("r")', 'Oops.new("m")'].freeze
MADE = %w[zork blip x= left left= a a= extra make grown x between? call! tally_up].freeze
# 呼ぶと、止まる・待つ・書き出すもの
UNSAFE = /\A(?:exit!?|abort|sleep|wait|join|stop|raise|kill|pass|wakeup|run|gets|read.*|write.*|puts|print.*|putc|display|each_entry|cycle|loop|fork|exec|system|instance_.*|define_.*|public_send|send|__send__|trap|syswrite|sysread|close.*|reopen|lock|synchronize|shift|pop|deq|push|method|public_method|singleton_.*|extend|freeze|taint|remove_.*|undef_.*|alias_.*|attr.*|class_.*|module_.*|const_.*|autoload.*|include|prepend|refine|set_temporary_name|bind.*|ractor.*|box|to_enum|enum_for|new|allocate|then|tap|yield_self|private.*|protected.*|public.*|methods|hash|object_id|__id__|inspect|to_s|clone|dup|subclasses|attached_object|superclass|srand|rand.*|bytes|seed|binding|ruby2_keywords|backtrace.*|full_message|detailed_message|curry|source_location|set_backtrace|instance_variables|itself|exception|const_source_location|lazy|zip|pack|unpack.*)\z/
NAMES = [Integer, Float, String, Symbol, Array, Hash, Range, Struct, Set, Rational, Complex, Enumerator, Regexp, MatchData, Proc, Time, Exception, KeyError,
         Comparable, Class].flat_map { |k| k.public_instance_methods(false).map(&:to_s) }.uniq.sort.grep(/\A[a-z]\w*[?!=]?\z/).freeze

sources = Array.new(count) do
  classes = CLASSES.keys.sample(rng.rand(2..4), random: rng)
  classes |= ["Plain"] if classes.include?("Child")
  classes.sort_by! { CLASSES.keys.index(_1) }
  top = pick.([nil, nil, "zork", "blip"])
  names = Array.new(8) { rng.rand(3).zero? ? pick.(MADE) : pick.(NAMES) }
  receivers = classes.flat_map { OBJECTS.fetch(_1) } * 2 + Array.new(3) { pick.(VALUES) } + classes + Array.new(2) { pick.(CORE) }
  # 名前を、レシーバつきで読ませるためのクラス
  known = (names + %w[zork blip]).uniq.grep(/\A[a-z]\w*[?!=]?\z/) - SpinelAst::TOP_RESERVED - CoreMethods::OBJECT - CoreMethods::VALUE_CLASSES.values.flatten
  lines = Array.new(8) do
    r = pick.(receivers)
    n = pick.(names)
    n = pick.(MADE) if n.match?(UNSAFE)
    # トップレベルの def と同じ名前を、evalSend がそのまま扱う組み込みの値に呼ぶと、意味論の文は private method にならない（知られている違い）
    n = "tally_up" if n == top && UNAWARE.include?(r)
    case rng.rand(5)
    when 0, 1 then "p [#{r}].map { |v| v.respond_to?(:#{n.end_with?("=") ? "\"#{n}\"" : n}) }"
    when 2 then "tried { [#{r}].each { |v| v.__send__(:#{n.end_with?("=") ? "\"#{n}\", 1" : n}) } }"
    else "tried { [#{r}].each { |v| #{n.end_with?("=") ? "v.#{n[0..-2]} = 1" : "v.#{n}#{pick.(["", "", "", "(1)", " { 1 }"])}"} } }"
    end
  end
  [*classes.map { CLASSES.fetch(_1) },
   "class Names; #{known.map { |n| n.end_with?("=") ? "def #{n}(v); end" : "def #{n}(*) = nil" }.join('; ')}; end",
   (top && "def #{top}(*) = nil"),
   "def tried\n  yield\n  puts \"ran\"\nrescue NoMethodError => e\n  puts e.message\nrescue StandardError\n  puts \"raised\"\nend", *lines].compact.join("\n") + "\n"
end
RandomCompare.compare("missing-method-check", seed, sources)
