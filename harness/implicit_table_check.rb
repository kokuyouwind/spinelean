# frozen_string_literal: true

require_relative "implicit_name_check"

# 引数を変換する組み込みのメソッドの表（lean/SpinelSem/Eval.lean の `implicitTable`）の行を1つずつ、変換のメソッドを持つオブジェクトを渡して
# 動かし、CRuby と意味論を比べる（docs/decisions/2026-12-29-implicit-names.md）。表は Lean のソースから読むので、行を足せば検査も増える。
#   $CRUBY harness/implicit_table_check.rb [--every N]    N 個に1個だけ動かす
# 意味論が途中で対象外になったら、そこまでの出力を比べる。
module ImplicitTableCheck
  TABLE = File.read(File.expand_path("../lean/SpinelSem/Eval.lean", __dir__))[/^def implicitTable.*?\n\n/m]
  RECEIVERS = {
    "Array" => ["[1, 2, 3]", "[]", "[1, 2].freeze", '[[1], "b"]'], "String" => ['+"abcab"', '+""', '"abc".freeze', '"b".dup'], "Integer" => %w[5 0 -3 2**70],
    "Float" => %w[2.5 -0.0], "Hash" => ["{ a: 1 }", "{}", "{ a: 1 }.freeze"], "Range" => ["(1..3)", "(1..0)"], "Symbol" => [":ab"]
  }.freeze
  # 変換できるもの・nil を返すもの・method_missing だけのもの・何もないもの・変わった値を返すもの
  CLASSES = <<~RUBY
    class G; def to_str = (puts :to_str; "b"); def to_int = (puts :to_int; 1); def to_ary = (puts :to_ary; [1, 2]); def to_hash = (puts :to_hash; { a: 2 }); def inspect = "G!"; end
    class N; def to_str = (puts :to_str; nil); def to_int = (puts :to_int; nil); def to_ary = (puts :to_ary; nil); def to_hash = (puts :to_hash; nil); def inspect = "N!"; end
    class M; def method_missing(m, *a) = (puts "mm \#{m}"; super); def inspect = "M!"; end
    class P; def inspect = "P!"; end
    class Z; def to_int = (puts :z; -1); def to_str = (puts :z; ""); def to_ary = (puts :z; []); def to_hash = (puts :z; {}); def inspect = "Z!"; end
  RUBY
  OBJECTS = %w[G.new N.new M.new P.new Z.new].freeze
  PLAIN = { "p" => '"b"', "i" => "1", "s" => '"a"', "a" => "[2]", "h" => "{ a: 3 }", "-" => "7" }.freeze
  HEAD = "# implicit\n#{ImplicitNameCase::HEAD}#{CLASSES}".freeze
  # 1つのプログラムに並べて CRuby で動かすときの区切り
  SPLIT = "@@\n"

  module_function

  # [クラス, メソッド, 引数の種類の並び]
  def rows
    owner = nil
    TABLE.scan(/\("([A-Z]\w+)", \[|\("([^"]+)", \[((?:"[^"]*"(?:, )?)+)\]\)/).flat_map do |klass, name, forms|
      next (owner = klass) && [] if klass

      forms.scan(/"([^"]*)"/).map do |(form)|
        kinds = form.delete("<>")
        [owner, name, (kinds.end_with?("*") ? kinds[0..-3] + kinds[-2] * 2 : kinds).chars]
      end
    end
  end

  def cases
    rows.flat_map do |owner, name, kinds|
      call = ->(args) { RECEIVERS.fetch(owner).map { |r| "r = #{r}; x = r.#{name}(#{args.join(", ")}); [x, r]" } }
      one = kinds.each_index.reject { kinds[_1] == "-" }.flat_map { |i| OBJECTS.flat_map { |o| call[kinds.each_with_index.map { |k, j| j == i ? o : PLAIN.fetch(k) }] } }
      next one if kinds.size == 1

      one + call[kinds.map { _1 == "-" ? "7" : "G.new" }] + call[["P.new"] + ["G.new"] * (kinds.size - 1)]
    end.uniq
  end

  def cruby(list)
    list.each_slice(400).flat_map do |some|
      out, status = output(HEAD + some.map { "try { #{_1} }\nprint #{SPLIT.inspect}\n" }.join)
      abort "implicit-table-check: CRuby の実行が失敗した" unless status == 0
      out.split(SPLIT, -1)[0...some.size]
    end
  end

  def semantics(source)
    json = ProgramInput.ruby_json(JSON.generate(SpinelAst.program(source, "implicit_table_check"), max_nesting: false), "cruby")
    Open3.capture3("timeout", "-k", "1", "60", SemanticsCompare::SEM, "cruby", stdin_data: json).first(2)
  rescue SpinelAst::Unsupported
    ["", "LeanOutOfModel"]
  end

  def run(every)
    list = cases.each_slice(every).map(&:first)
    kinds = in_processes(list.zip(cruby(list)), Etc.nprocessors) do |call, want|
      out, err = semantics("#{HEAD}try { #{call} }\n")
      next [:out] if err.include?("LeanOutOfModel") && want.b.start_with?(out.b)
      next [:same] if err.empty? && out.b == want.b

      [:different, "#{call}\n--- CRuby\n#{want}--- 意味論\n#{out}#{err}"]
    end
    if (bad = kinds.find { _1[0] == :different })
      puts bad[1]
      abort "implicit-table-check: 違う出力になりました"
    end
    same = kinds.count { _1[0] == :same }
    abort "implicit-table-check: 比べられたものが少なすぎます（#{same} / #{kinds.size}）" if same * 2 < kinds.size
    puts "implicit-table-check: #{kinds.size} 通りの呼び出しで、CRuby と意味論が全部同じ #{same}、途中で対象外 #{kinds.size - same}（そこまでの出力は同じ）"
  end
end

if __FILE__ == $PROGRAM_NAME
  every = 1
  OptionParser.new { |o| o.on("--every N", Integer) { every = _1 } }.parse!(ARGV)
  ImplicitTableCheck.run(every)
end
