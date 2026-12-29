# frozen_string_literal: true

# 組み込みのメソッドに、to_int・to_str・to_hash を持つオブジェクトを渡す書き換え（harness/source_rewrite_convert.rb の ConvertTable）が、
# CRuby と同じところで、同じ順に変換するかを確かめる（docs/decisions/2026-12-25-argument-conversions.md）。
# 表のすべての行について、変換できる値・変換した結果の種類が違う値・変換を持たない値を引数の位置ごとに入れたプログラムを作り、CRuby と意味論の出力を比べる。
#
#   ruby harness/convert_check.rb [--part N/M] [--only NAME] [--verbose]
#
# --part 2/5 は、5つに分けた2つ目だけを流す。make check は --part で一部だけを流す。
require "etc"
require "json"
require "open3"
require_relative "ast"
require_relative "rewrite_output"

ENV["LC_ALL"] = "C.UTF-8"
Encoding.default_external = Encoding::UTF_8
SEM = File.expand_path("../lean/.lake/build/bin/spinel-sem-run", __dir__)

PRELUDE = <<~RUBY
  $log = []
  class I; def to_int; $log << "i"; 1; end; def inspect = "I"; end
  class S; def to_str; $log << "s"; "b"; end; def inspect = "S"; end
  class H; def to_hash; $log << "h"; { k: 7 }; end; def inspect = "H"; end
  class A
    def to_int; $log << "ai"; 2; end
    def to_str; $log << "as"; "c"; end
    def to_hash; $log << "ah"; { "b" => "y" }; end
    def inspect = "A"
  end
  # 変換の途中で受け手を変える
  class M
    def change = $r.frozen? ? nil : $r.is_a?(String) ? $r << "cb" : $r.is_a?(Array) ? $r << 4 : $r.is_a?(Hash) ? $r[:m] = 1 : nil
    def to_int; $log << "mi"; change; 1; end
    def to_str; $log << "ms"; change; "b"; end
    def to_hash; $log << "mh"; change; { m: 2 }; end
    def inspect = "M"
  end
  # 引数なしで呼べる形と、変換の途中の例外
  class P
    def to_int(a = 1, &b); $log << "pi"; a; end
    def to_str(*r, k: "b"); $log << "ps"; k; end
    def to_hash(**o); $log << "ph"; o; end
    def to_i = 6
    def inspect = "P"
  end
  class K
    def to_int; $log << "ki"; raise "int"; end
    def to_str; $log << "ks"; raise "str"; end
    def to_hash; $log << "kh"; raise "hash"; end
    def inspect = "K"
  end
  class N; def inspect = "N"; end
  class W
    def to_int; $log << "wi"; "1"; end
    def to_str; $log << "ws"; 1; end
    def to_hash; $log << "wh"; nil; end
    def inspect = "W"
  end
RUBY
OPERANDS = %w[I S H A N W M].freeze
RECEIVERS = { Array: "[3, 1, 2]", String: '+"abcb"', Integer: "5", Float: "2.5", Hash: "{ k: 0, z: 1 }", Range: "(1..4)", Symbol: ":abcb", Proc: "->(a, b) { [a, b] }",
              NilClass: "nil", TrueClass: "true", FalseClass: "false", Rational: "3r", Complex: "2i", Set: "Set[1, 2]", Regexp: "/b/" }.freeze
BASE = { "E" => '"UTF-8"', "i" => "1", "d" => "1", "s" => '"b"', "S" => '"b"', "e" => '"b"', "p" => '"b"', "n" => '"b"', "o" => '"b"', "h" => "{ k: 2 }", "r" => '"y"', "m" => "2", "w" => '"yy"', "-" => "8", "c" => '"b"', "b" => '"c"' }.freeze
# 中身を変えるメソッド。凍結した文字列にも呼ぶ
STRING_CHANGES = [:<<, :concat, :prepend, :insert, :delete_prefix!, :delete_suffix!, :chomp!, :[]=].freeze
# 組み込みの値。式の書き方から種類がわからないように、配列から取り出す
FUNCTIONS = ["Integer(Q)", "Integer(Q, 16)", "Integer(Q, exception: false)", "String(Q).is_a?(String)", "Hash(Q)", "/b/.match?(Q)", "/b/.match(Q).to_a", "/b/.match?(Q, 0)", "/b/.match?(+\"xb\", Q)",
             "/b/.match?(Q, Q)", "/b/ =~ Q", "/b/ === Q", "[Q].grep(/b/).size", "[Q].any?(/b/)", "case Q when /b/ then 1 else 2 end", "case Q when \"b\" then 1 else 2 end", "\"b\" == Q",
             "\"%d,%s\" % [Q, 1]", "\"%d\" % Q", "\"%x\" % Q", "format(\"%d|%5d\", 7, Q)", "\"c\".between?(Q, Q)", "\"a\".between?(\"b\", Q)", "[1, 2].dig(Q)", "[1, [2, 3, 4]].dig(Q, Q)", "[{ a: [5, 6, 7] }].dig(0, :a, Q)", "[1, nil].dig(Q, Q)", "Array.new(Q, 0)", "Array.new(Q) { 3 }",
             "String.new(Q)", "Integer.sqrt(Q)", "[[1, 2], [3]].flatten(*[Q])", "[4, 5, 6].values_at(*[0, Q])", "{ a: 1 }.merge(*[Q, Q])", "{ a: 1 }.merge(**Q)", "{ a: 1, **Q }",
             "[\"x\", [Q]].join(\"-\").size", "[1, 2] * Q", "[4, 5, 6][Q] += 1", "[4, 5, 6][Q] ||= 1", "[nil, nil, nil][Q] ||= Q", "\"ab\".sub(/b/, Q)", "\"ab\" + Q", "5 + 1.round(Q)"].freeze
PLAIN = %w<"b" 1 1.5 :q [1] {a:1} true nil>.map { |v| "[#{v}].last" }.freeze
BLOCKS = SourceRewrite::ConvertTable::BLOCKS

def text(name, recv, args, block)
  return "#{recv} #{name} #{args[0]}" if name.match?(/\A[^\w\[]+\z/)
  return "#{recv}[#{args.join(", ")}]" if name == :[]
  return "#{recv}[#{args[0..-2].join(", ")}] = #{args.last}" if name == :[]=

  "#{recv}.#{name}(#{args.join(", ")})#{block}"
end

def program(name, recv, args, block)
  tail = name == :curry ? ".is_a?(Proc)" : ""
  "$r = r = #{recv}\nbegin\n  x = #{text(name, "r", args, block)}#{tail}\n  p x, r, $log\nrescue => e\n  p e.class, e.message, $log\nend\n"
end

cases = []
SourceRewrite::ConvertTable::TABLE.each do |owner, methods|
  methods.each do |name, forms|
    forms.each do |form|
      ks = form.delete("!><")
      [ks, ks.end_with?("*") ? ks.chop + ks[-2] : nil].compact.map { _1.delete("*").chars }.uniq.each do |kinds|
        base = kinds.map { BASE.fetch(_1) }
        lists = (OPERANDS + PLAIN).flat_map { |o| base.each_index.map { |i| base.dup.tap { |b| b[i] = PLAIN.include?(o) ? o : "#{o}.new" } } }
        lists += [%w[I I], %w[A A], %w[I S], %w[S I], %w[S S], %w[W W], %w[W A], %w[M I], %w[I M]].map { |a, b| ["#{a}.new", "#{b}.new", *base.drop(2)] } if base.size > 1
        block = %i[sub gsub sub! gsub!].include?(name) ? (base.size == 1 ? ' { "z" }' : "") : (BLOCKS.include?(name) ? (name == :cycle ? " { }" : " { |q| $log << q; 0 }") : "")
        receivers = [RECEIVERS.fetch(owner)]
        receivers << "#{receivers[0].delete("+")}.freeze" if form.include?("!") || owner == :String && STRING_CHANGES.include?(name)
        receivers << '["a", "b", "c"]' if owner == :Array && name == :*
        # 数の引数が範囲を外れるとき
        kinds.each_index { |j| %w[70 -9].each { |v| lists += %w[I S A W].flat_map { |o| kinds.each_index.filter_map { |i| base.dup.tap { |b| b[j] = v; b[i] = "#{o}.new" } if i != j } } if kinds[j] == "i" } }
        # 文字列の `s[i] = v` の i は、文字列と Range のこともある
        lists += ['"b"', '"z"', "1..2", "9..10", "-9..1"].flat_map { |v| %w[S A W N].map { |o| [v, "#{o}.new"] } } if owner == :String && name == :[]= && base.size == 2
        # 終わらない
        lists.delete(["[nil].last"]) if name == :cycle
        receivers.each { |r| lists.each { |as| cases << program(name, r, as, block) } }
      end
    end
  end
end
SourceRewrite::ConvertTable::PASS.each do |owner, names|
  recv = RECEIVERS[owner] or next
  names.each do |name|
    next unless Object.const_get(owner).method_defined?(name)

    argc = Object.const_get(owner).instance_method(name).arity.then { _1.negative? ? 1 : _1 }
    next if argc.zero?

    %w[A N].each { |o| cases << program(name, recv, ["#{o}.new", *["8"] * (argc - 1)], %i[tap then each_entry each_with_object with_object].include?(name) ? " { |*q| 0 }" : "") }
  end
end

FUNCTIONS.each { |f| (OPERANDS + %w[P K]).each { |o| cases << "begin\n  x = #{f.gsub("Q", "#{o}.new")}\n  p x, $log\nrescue => e\n  p e.class, e.message, $log\nend\n" } }
cases << "h = { a: 1 }\nbegin\n  h.merge!(H.new, W.new)\nrescue => e\n  p e.message\nend\np h, $log\n" << "h = { a: 1 }\nbegin\n  h.update(*[A.new, N.new, H.new])\nrescue => e\n  p e.message\nend\np h, $log\n"

part = (i = ARGV.index("--part")) ? ARGV[i + 1].split("/").map(&:to_i) : [1, 1]
only = (i = ARGV.index("--only")) && ARGV[i + 1]
cases = cases.uniq
cases = cases.select { _1.include?(only) } if only
cases = cases.each_with_index.filter_map { |c, i| c if i % part[1] == part[0] - 1 }

MARK = "\u{1}"
combined = PRELUDE + cases.map { |c| "$log = []\n#{c}puts #{MARK.dump}\n" }.join
want, status = output(combined)
abort "convert-check: CRuby が最後まで動きません\n#{want[-500..]}" unless status == 0
wants = want.split("#{MARK}\n")

tally = Hash.new(0)
failures = []
stopped = Hash.new(0)
abort "convert-check: 出力の数（#{wants.size}）が呼び出しの数（#{cases.size}）と違います" unless wants.size == cases.size

check = lambda do |source, i|
  json = JSON.generate(SpinelAst.program(PRELUDE + source, "convert"), max_nesting: false)
  out, err, st = Open3.capture3("timeout", "-k", "1", "60", SEM, "cruby", stdin_data: json)
  kind = if err.include?("LeanOutOfModel") then wants[i].b.start_with?(out.b) ? :stopped : :different
         else st.success? && out.b == wants[i].b ? :same : :different
         end
  [kind, source, wants[i], out, err]
rescue SpinelAst::Unsupported => e
  [:unread, source, wants[i], "", e.message]
end

# 読むところが重いので、プロセスに分ける
jobs = Etc.nprocessors
pipes = Array.new(jobs) do |k|
  r, w = IO.pipe(binmode: true)
  fork do
    r.close
    w.write(Marshal.dump(cases.each_with_index.filter_map { |c, i| check.call(c, i) if i % jobs == k }))
    exit!(0)
  end
  w.close
  r
end
pipes.flat_map { |r| Thread.new { Marshal.load(r.read) } }.flat_map(&:value).each do |kind, source, want, out, err|
  tally[kind] += 1
  failures << "#{source}CRuby: #{want.inspect}\n意味論: #{out.inspect} #{err}" if kind == :different
  stopped["#{source[/x = (.*)/, 1]}  #{source[/r = (.*)/, 1]}  #{err.to_s.lines.first.to_s.strip[0, 130]}"] += 1 if %i[stopped unread].include?(kind)
end
Process.waitall

puts stopped.keys.sort if ARGV.include?("--verbose")
puts ARGV.include?("--verbose") ? failures : failures.min_by(&:size)
puts "convert-check: #{cases.size} 個の呼び出しのうち、CRuby と意味論で全部同じ #{tally[:same]} 個、対象外 #{tally[:stopped]} 個、読めない #{tally[:unread]} 個、違う #{tally[:different]} 個"
exit 1 if failures.any? || tally[:same] < cases.size / 2
