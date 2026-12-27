# frozen_string_literal: true

# 引数の数や型が合わない呼び出しの例外と、同じ変更で足した String・Integer のメソッドのランダムな差分テスト
# （docs/decisions/2026-12-25-argument-errors.md）。組み込みの値のメソッドを、引数の数と型を選ばずに呼び、値か、例外のクラスとメッセージを、
# CRuby・Spinel・意味論で比べる。引数の決まりの表そのものは harness/arg_error_tables.rb が CRuby と照合する。
#
#   harness/arg_error_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/arg_error_check.rb [--seed N] [--count N]"
  end
end

class ArgErrorProgram
  RECEIVERS = {
    "Integer" => ["12", "(-7)", "0"], "Float" => ["2.5", "(-0.5)"],
    "String" => ['(+"hello")', '(+"a-b\\\\c")', '(+"Ii")', '(+"")'],
    "Symbol" => [":hello"], "Array" => ["[3, 1, 2]", "[]"], "Hash" => ["{ a: 1, b: 2 }", "{}"], "Range" => ["(1..5)", "(1...1)"], "NilClass" => ["nil"],
    "Rational" => ["Rational(1, 3)"], "Regexp" => ["/l+/"], "Set" => ["Set[1, 2]", "Set[]"]
  }.freeze
  ARGS = ["nil", "0", "1", "-1", "2.5", '"l"', '"ab"', ":a", "[1]", "{ b: 3 }", "(1..2)", "/l/", "true", "Rational(1, 2)", "2**70"].freeze
  # 結果が実行ごとに変わるもの、組み込みの値でなく呼び出し方を調べるもの、`%` で終わる内部の名前になるもの
  SKIP = %w[object_id __id__ hash display send __send__ public_send method methods singleton_methods public_method instance_eval instance_exec
            define_singleton_method singleton_method extend instance_variable_set instance_variable_get instance_variable_defined?
            remove_instance_variable instance_variables private_methods protected_methods public_methods singleton_class to_enum enum_for sample
            shuffle shuffle! then yield_self tap bytesplice crypt binding pp respond_to? instance_of? is_a? kind_of?].freeze
  SETS = ["\\\\-", "a\\\\-c", "\\\\^a", "^\\\\-", "a-c", "c-a", "\\\\\\\\", "a\\\\"].freeze
  SUBS = ["<\\\\0>", "\\\\&\\\\&", "\\\\\\\\", "\\\\1", "\\\\z", "\\\\"].freeze
  OPTS = [":ascii", ":turkic", ":fold", ":lithuanian", ":zz", "nil", "1"].freeze
  FLOATS = ["2.5", "-2.5", "0.0", "Float::INFINITY", "-Float::INFINITY", "Rational(3, 2)", "Rational(-3, 2)", "1.0"].freeze

  def initialize(rng) = @rng = rng

  def source
    calls = Array.new(8) { "t { #{@rng.rand(4).zero? ? added : call} }\n" }
    "def t\n  p yield\nrescue => e\n  puts e.class, e.message\nend\n#{calls.join}"
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def call
    cls = pick(RECEIVERS.keys)
    recv = pick(RECEIVERS[cls])
    m = pick(names(cls))
    as = Array.new([0, 1, 1, 1, 2, 2, 3][@rng.rand(7)]) { pick(ARGS) }
    return "#{recv}.#{m}(#{as.join(', ')})" if m.match?(/\A[a-z_]\w*[?!]?\z/)

    m == "[]" ? "#{recv}[#{as.join(', ')}]" : "#{recv} #{m} #{pick(ARGS)}"
  end

  # 前は意味論の対象外だった形
  def added
    s = pick(RECEIVERS["String"])
    case @rng.rand(6)
    when 0 then "#{s}.#{pick(%w[upcase downcase capitalize swapcase upcase! downcase!])}(#{Array.new(@rng.rand(1..2)) { pick(OPTS) }.join(', ')})"
    when 1 then "#{pick(['7', '(-7)', '0', '(2**70)'])}.#{pick(%w[div remainder ceildiv])}(#{pick(FLOATS)})"
    when 2 then "#{s}.#{pick(%w[tr tr_s])}(\"#{pick(SETS)}\", \"#{pick(SETS + %w[* xy])}\")"
    when 3 then "#{s}.#{pick(%w[count delete squeeze delete!])}(\"#{pick(SETS)}\")"
    when 4 then "#{s}.#{pick(%w[sub gsub])}(\"#{pick(['l', 'a', '', 'zz'])}\", \"#{pick(SUBS)}\")"
    else
      change = pick(["u.upcase!", "u.reverse!", "u[0] = \"l\"", "u << \"x\"", "u << \"\"", "u.setbyte(1, 108)", "u.replace(\"olleh\")"])
      "u = #{s}\n  a = []\n  u.scan(#{pick(['/l/', '/./', '/(.)(l)/', '/x*/'])}) { |m| a << m\n  #{change} }\n  [a, u]"
    end
  end

  def names(cls)
    (@names ||= {})[cls] ||=
      (CoreMethods.public_names(cls) - SKIP).reject { _1.include?("%") || _1.match?(/\w=\z/) || %w[! !~ =~ []= +@ -@ ~].include?(_1) }.sort
  end
end

# CRuby のクラスが自分で定義するメソッドの名前（Object から受け継ぐものは除く）
module CoreMethods
  def self.public_names(cls)
    c = Object.const_get(cls)
    (c.public_instance_methods - Object.public_instance_methods + (Object.public_instance_methods & c.public_instance_methods(false))).map(&:to_s)
  end
end

rng = Random.new(seed)
# ランダムな式で前に見つかった形（同じクラスでも値や自作のメソッドで、引数の数え方が変わる）
FOUND = [
  "p((1...1).last(:a, -1))", "p((3..1).last(1, 2))", "p((\"b\"..\"a\").last(1, 2))", "p(-12.digits(1, 2))", "p((-3).chr(1, 2))", "p(12.digits(1, 2))",
  "p({}.each_entry(\"ab\", [1]))", "class S\n  def each_entry(*xs) = 1\nend\np(S.new.each_entry(5))\np({}.each_entry(\"ab\"))"
].map { |s| s.sub(/^p(.*)\z/) { "begin\n  p#{$1}\nrescue StandardError => e\n  puts e.class, e.message\nend\n" } }.freeze
RandomCompare.compare("arg-error-check", seed, FOUND + Array.new(count) { ArgErrorProgram.new(rng).source })
