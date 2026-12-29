# frozen_string_literal: true

# Ruby が暗黙に呼ぶ名前のメソッド（`to_str`・`to_ary`・`to_int`・`to_hash`・`to_proc`・`coerce`・`method_missing`・`respond_to_missing?`・
# `respond_to?`）を定義したクラスのオブジェクトを、組み込みのメソッド・演算子・構文に渡す、ランダムな差分テスト
# （docs/decisions/2026-12-29-implicit-names.md）。半分は、書き換えを使わない読み方（harness/ast_implicit.rb）だけで読む。
#
#   $CRUBY harness/implicit_name_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

# `# implicit` で始まるプログラムは、新しい読み方だけで読む
module ImplicitOnly
  def read_ways(source, path, reread: true)
    return super unless reread && source.start_with?("# implicit\n")

    implicit_read(source, path) || raise(SpinelAst::Unsupported, "the reading with implicit calls")
  end
end
SpinelAst.singleton_class.prepend(ImplicitOnly)

class ImplicitNameCase
  HEAD = <<~RUBY
    def try
      r = yield
      print "=> "
      p r
    rescue StandardError => e
      puts "\#{e.class}: \#{e.message.lines.first.to_s.gsub(/0x\\h+/, "0x")}"
    end

  RUBY
  # 変換のメソッド => 返す値の候補（先頭のほうが正しい種類）
  RETURNS = {
    "to_str" => ['"b"', '"b"', '"ab"', '+"x"', "nil", "1", ":b"], "to_ary" => ["[1, 2]", "[1, 2]", "[]", "[3]", "[[1, 2], 3]", "nil", "5", '"s"'],
    "to_int" => ["1", "1", "0", "-1", "2", "nil", "1.5", '"1"'], "to_hash" => ["{ a: 1 }", "{ a: 1 }", "{}", "nil", "[1]"],
    "to_proc" => ["proc { |x| [x, :pr] }", "proc { |x| [x, :pr] }", ":to_s.to_proc", "nil", "3"], "to_s" => ['"TS"', '"TS"', "nil", "7"], "to_a" => ["[7, 8]", "[7, 8]", "nil"],
    "to_sym" => [":a"], "to_i" => ["4"], "to_f" => ["2.5"], "to_h" => ["{ h: 1 }"]
  }.freeze
  NAMES = RETURNS.keys.freeze
  OPERATORS = %w[+ - * / % ** < <= > >= <=> == & | ^ << >>].freeze

  def initialize(rng) = @rng = rng

  def source
    @classes = %w[A B C].first(1 + @rng.rand(3))
    kinds = @classes.map { |c| klass(c) }
    (chance(0.6) ? "# implicit\n" : "") + HEAD + kinds.join("\n") + "\n" + Array.new(4) { "try { #{line} }\n" }.join + "puts :done\n"
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x

  # --- クラス ---

  def klass(name)
    names = Array.new(1 + @rng.rand(3)) { chance(0.8) ? pick(NAMES) : pick(%w[== <=> coerce]) }.uniq
    names |= ["coerce"] if chance(0.25)
    hooks = chance(0.35)
    body = names.map { |n| "  #{conversion(n)}" }
    if hooks
      body << "  #{missing}" if chance(0.8)
      body << "  def respond_to_missing?(m, all = false) = #{responds("m")}" if chance(0.5)
      body << "  def respond_to?(m#{pick([", all = false", "", ", *"])}) = #{responds("m")}" if chance(0.15)
    end
    body << "  private #{names.reject { _1 =~ /\W/ }.first(1).map { ":#{_1}" }.join}" if chance(0.08) && names.any? { _1 !~ /\W/ }
    body.shuffle!(random: @rng) unless body.last.start_with?("  private")
    parent = name != "A" && chance(0.15) ? " < A" : ""
    return "#{name} = Struct.new(:u, :v) do\n#{body.join("\n")}\nend\n" if chance(0.08) && parent.empty?

    "class #{name}#{parent}\n#{"  def initialize(u = 0, v = 0) = (@u, @v = u, v)\n" if chance(0.4) || parent.empty?}  def inspect = \"#{name}!\"\n#{body.join("\n")}\nend\n"
  end

  def trace(what) = chance(0.6) ? "(puts #{what}; " : "("

  def conversion(name)
    case name
    when "coerce" then "def coerce(o) = #{trace('"coerce #{o.inspect}"')}#{pick(["[o, 2]", "[o, 2]", "[3, o]", "[2.0, 1]", "nil", "[1]", "5", "[self, o]"])})"
    when "==" then "def ==(o) = #{trace('"eq #{o.class}"')}#{pick(["true", "false", "o.class == String", "o == 1", "nil"])})"
    when "<=>" then "def <=>(o) = #{trace(":cmp")}#{pick(["0", "1", "-1", "nil"])})"
    else "def #{name} = #{trace(":#{name}")}#{chance(0.04) ? pick(['raise("no")', "raise(TypeError, \"mine\")", "zork"]) : pick(RETURNS[name])})"
    end
  end

  def missing
    args = pick(["m, *a", "m, *a, &b", "m, *", "m, *a"])
    show = args.include?("a") ? "[m, a#{", b ? b.call(9) : nil" if args.include?("&b")}]" : "m"
    body = pick([show, show, "super", "m == :zork ? #{show} : super", "m == :#{pick(NAMES)} ? #{pick(RETURNS.values.first(5).map(&:first))} : super", "nil"])
    chance(0.4) ? "def method_missing(#{args})\n    puts \"mm \#{m}\"\n    #{body}\n  end" : "def method_missing(#{args}) = #{body}"
  end

  def responds(m) = pick(["true", "false", "#{m} == :#{pick(NAMES)}", "(puts \"rt \#{#{m}}\"; #{m} == :#{pick(NAMES)})", "%i[to_str to_ary zork].include?(#{m})", "super"])

  # --- 式 ---

  def object = "#{pick(@classes)}.new#{"(1, 2)" if chance(0.2)}"
  def boxed(s) = chance(0.2) ? "[#{s}, 1][0]" : s
  def plain = pick(["1", "0", "-1", "2", "nil", '"b"', '"ab"', ":a", "1.5", "[1, 2]", "[]", "{ a: 1 }", "true", "(1..3)", "2**70"])
  def any = chance(0.75) ? object : plain
  def number = pick(["1", "5", "2.5", "0", "2**70", "-3", "3r"])
  def string = pick(['"abcab"', '"b"', '""', '"a,b"', '+"abc"', '"b".dup', '"abc".freeze'])
  def list = pick(["[1, 2, 3]", "[]", "[#{any}, #{any}]", "[#{any}]", "[#{object}, 1, \"b\"]", "[[1, 2], #{object}]", "[1, [#{any}]]", '["a", "b"]', "[3, 1, 2].freeze"])
  def hash = pick(["{ a: 1 }", "{}", "{ a: #{any} }", "{ 1 => 2, 3 => 4 }", "{ a: 1, b: 2 }"])

  def line = send(pick(%i[on_string on_string on_list on_list on_list on_hash on_number on_number syntax syntax syntax own own own functions blocks blocks equal]))

  def on_string
    s = boxed(string)
    case @rng.rand(3)
    when 0 then "#{s}.#{pick(%w[+ * == != <=> === [] =~ start_with? end_with? include? prepend replace count delete squeeze delete_prefix delete_suffix chomp lines << concat index rindex split partition rpartition eql? equal? casecmp casecmp? to_i sum center ljust rjust insert tr sub upto each_line chomp! delete! squeeze! %])}(#{any})"
    when 1 then "#{s}.#{pick(%w[[] slice ljust rjust center count delete tr insert byteslice start_with? end_with? sub gsub squeeze tr_s index split tr! slice! prepend concat])}(#{any}, #{any})"
    else "s = #{string}; r = s.#{pick(["<< #{any}", "[#{any}] = #{any}", "concat(#{any}, #{any})", "replace(#{any})", "insert(#{any}, #{any})"])}; [s, r]"
    end
  end

  def on_list
    a = boxed(list)
    case @rng.rand(5)
    when 0 then "#{a}.#{pick(%w[first last take drop at min max rotate values_at delete_at fetch [] slice pop shift slice! dig + - & | replace concat union difference intersection intersect? product join * == != eql? <=> include? index find_index rindex delete count assoc rassoc push << unshift zip transpose flatten cycle sample each_slice each_cons combination none? any? all? one? sum fill member? grep inject reduce insert append])}(#{any})"
    when 1 then "#{a}.#{pick(%w[[] slice fetch slice! insert values_at product zip union concat push unshift fill inject dig delete_if])}(#{any}, #{any})"
    when 2 then "#{a}.#{pick(%w[flatten join sort min max minmax sum uniq compact to_h transpose reverse tally inspect to_s hash size first last flatten! sort! uniq! to_a each_slice(2).to_a sum(0) join("-") flatten(1) inject(:+) reduce(:*) max(1) pack("C*") cycle.first(3) each_with_index.to_a zip([1,2])])}"
    when 3 then "a = #{list}; a[#{any}#{", #{any}" if chance(0.3)}] = #{any}; a"
    else "a = #{list}; r = a.#{pick(%w[concat push replace insert delete fill unshift << - +])}(#{any}); [a, r]"
    end
  end

  def on_hash
    h = boxed(hash)
    pick([
      -> { "#{h}.#{pick(%w[merge update merge! replace < <= > >= == != eql? fetch [] key? value? key dig delete values_at has_value? store any? assoc rassoc default= to_h slice except fetch_values include? sum])}(#{any})" },
      -> { "#{h}.#{pick(%w[merge update fetch dig store merge!])}(#{any}, #{any})" },
      -> { "#{h}.#{pick(["to_a", "map { |k, v| v }", "to_h { |k, v| #{any} }", "sum { |k, v| #{any} }", "flat_map { |k, v| #{any} }", "min_by { |k, v| #{any} }", "sort", "invert", "any? { |k, v| v }", "each_value { |x, y| p x, y }", "to_a.flatten", "transform_values { |v| #{any} }"])}" }
    ]).call
  end

  def on_number
    n = boxed(number)
    case @rng.rand(4)
    when 0, 1 then "#{n} #{pick(OPERATORS)} #{any}"
    when 2 then "#{n}.#{pick(%w[fdiv divmod div modulo remainder pow == eql? equal? === [] round floor ceil truncate digits gcd lcm to_s coerce between? clamp step upto times <=> != quo ceildiv bit_length])}(#{any})"
    else "#{n}.#{pick(%w[clamp between? pow step round])}(#{any}, #{any})"
    end
  end

  def equal = pick([-> { "#{plain} #{pick(%w[== != === eql? equal?]).then { |o| o =~ /\w/ ? ".#{o} " : o }} #{object}" }, -> { "[#{plain}, #{object}] == [#{any}, #{any}]" }, -> { "[#{any}] #{pick(%w[== <=> != - & |])} [#{any}]" }, -> { "{ a: #{any} } == { a: #{any} }" }]).call

  def syntax
    pick([
      -> { "a, b = #{object}; [a, b]" }, -> { "a, *b = #{object}; [a, b]" }, -> { "a, (b, c), d = 1, #{object}, 2; [a, b, c, d]" }, -> { "*a = #{object}; a" }, -> { "a = *#{object}; a" },
      -> { "[*#{object}, 1]" }, -> { "[1, *#{object}]" }, -> { "\"\#{#{object}}|\"" }, -> { "\"\#{#{list}}|\"" }, -> { "puts #{any}, #{any}" }, -> { "puts #{list}" }, -> { "print #{any}, #{any}; puts" }, -> { "p #{any}, #{any}" },
      -> { "case #{any} when #{any} then 1 when #{any}, 1 then 2 else 3 end" }, -> { "case #{any} when String then 1 when 1..2 then 2 when /b/ then 4 else 3 end" }, -> { "[1, 2].map(&#{object})" }, -> { "[[1, 2]].each(&#{object})" }, -> { "{ **#{object} }" }, -> { "raise #{object}" },
      -> { "raise ArgumentError, #{object}" }, -> { "format(\"%d %s\", #{any}, #{any})" }, -> { "\"%s\" % #{any}" }, -> { "\"%d-%s\" % [#{any}, #{any}]" }, -> { "x = #{any}; x += #{any}; x" }, -> { "x = #{any}; x ||= 3; x" }, -> { "(#{any}..#{any})" }, -> { "!#{object}" }, -> { "not #{object}" },
      -> { "#{object} && 1" }, -> { "#{object} =~ /a/" }, -> { "/b/ =~ #{any}" }, -> { "/b/.match?(#{any})" }, -> { "/b/ === #{any}" }, -> { "(1..3) === #{any}" }, -> { "(1..3).#{pick(%w[include? first step last cover? to_a.first member? take each_slice])}(#{any})" }, -> { ":ab.#{pick(%w[== <=> start_with? [] end_with? =~])}(#{any})" }
    ]).call
  end

  def functions = "#{pick(%w[Integer Float String Array Hash Rational Complex])}(#{any}#{", 2" if chance(0.05)})#{pick(["", "", "", ".class"])}"

  def own
    o = object
    name = pick(%w[zork zork blip to_str to_ary to_int to_hash to_proc coerce to_s to_a class nil? hash size map inspect dup freeze frozen? respond_to? == equal? is_a? instance_of? then tap itself send zork? zork! method display !])
    args = case name
           when "respond_to?" then "(#{pick(NAMES.map { ":#{_1}" } + %w[:zork "to_str" :class])}#{pick(["", ", true", ", false"])})"
           when "is_a?", "instance_of?" then "(#{pick(%w[A Object String])})"
           when "send" then "(#{pick([":zork", '"zork"', ":to_str", ":to_s", ":class", ":puts, 1", ":zork, 1, 2", object])})"
           when "coerce", "==", "equal?" then "(#{any})"
           when "then", "tap" then " { |x| #{pick(["x", "x.zork", "1"])} }"
           when "method" then "(:#{pick(%w[zork to_s to_str])}).call"
           else pick(["", "", "()", "(#{any})", "(1, *[2, 3])", " { |x| [x, 1] }", "(1) { |x| x }", "(*#{list})", "(&:to_s)", "(a: 1)"])
           end
    pick([
      -> { "#{o}.#{name}#{args}" }, -> { "#{o}.#{name}#{args}" }, -> { "#{o}.#{name}#{args}" }, -> { "#{o} #{pick(OPERATORS)} #{any}" }, -> { "#{o}[#{any}]" }, -> { "o = #{o}; (o.zork = #{any})" }, -> { "o = #{o}; (o[1] = #{any})" },
      -> { "o = #{o}; o.zork += 1" }, -> { "#{pick(%w[- + ~])}#{o}" }, -> { "#{o}.#{pick(%w[__send__ public_send])}(:#{pick(NAMES + %w[zork class puts + inspect])}#{", #{any}" if chance(0.4)})" }, -> { "#{o}&.zork" }, -> { "#{o}.()" }
    ]).call
  end

  def blocks
    v = any
    pick([
      -> { "#{list}.#{pick(%w[each map select reject flat_map find each_with_index partition group_by sort_by min_by max_by sum each_entry reverse_each any? all? count uniq filter_map collect_concat to_h each_with_object([]) each_slice(2) inject take_while find_index cycle(1) map! detect sum(0) zip([1])])} { |a, b| #{pick(["[a, b]", "p a, b", "a", "b", v])} }" },
      -> { "#{list}.#{pick(%w[map flat_map sort_by min_by max_by sum group_by uniq filter_map collect_concat to_h minmax_by partition count inject(0) each_slice(1) delete_if])} { |a| #{pick([v, "a", "[a, #{v}]", "next #{v} if a == 1; a"])} }" },
      -> { "#{list}.#{pick(%w[sort min max minmax sort!])} { |a, b| #{pick([v, "a <=> b", "1", "nil"])} }" }, -> { "#{list}.each_with_index.#{pick(%w[map to_a flat_map])}#{pick([" { |(a, b), i| [a, b, i] }", " { |a, i| [a, i] }"])}" },
      -> { "proc { |a, b| [a, b] }.call(#{any}#{", #{any}" if chance(0.3)})" }, -> { "proc { |a, *b| [a, b] }.call(#{any})" }, -> { "proc { |a, (b, c)| [a, b, c] }.call(1, #{any})" }, -> { "proc { |a| a }.call(#{any})" }, -> { "lambda { |a, b| [a, b] }.call(#{any}, 2)" }, -> { "Array.new(#{any})#{" { |i| i }" if chance(0.5)}" },
      -> { "Array.new(#{any}, 5)" }, -> { "#{pick(%w[3 1])}.times.map { |i, j| [i, j] }" }, -> { "#{list}.#{pick(%w[map flat_map each select])}(&:#{pick(%w[to_s class to_ary zork itself])})" }, -> { "[1, 2, 3].#{pick(%w[each_slice each_cons first take])}(#{any})#{".to_a" if chance(0.4)}" }
    ]).call
  end
end

if __FILE__ == $PROGRAM_NAME
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 400)
  SemanticsCompare.run("implicit-name-check", opts, least: 12) { |rng| ImplicitNameCase.new(rng).source }
end
