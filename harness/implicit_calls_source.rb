# frozen_string_literal: true

# Ruby が値に暗黙に問い合わせる名前の一覧（トップレベルに定義させない名前）の裏づけを、CRuby のソースからも確かめる
# （docs/decisions/2026-12-04-top-def-names.md）。
#
# make check の tables-check は、harness/implicit_calls_probe.rb で固定した CRuby を動かして「持っていない名前を問い合わせた」操作を
# 実測する。実測は、試した値と操作の組み合わせにない問い合わせを見落としうる。ここでは CRuby のソース（*.c）から、ほかの値に
# メソッドを呼ぶ・問い合わせる関数（rb_funcall・rb_check_funcall・rb_respond_to・rb_check_convert_type など）に渡している
# メソッドの名前を集め、トップレベルに定義できない名前（harness/ast.rb の TOP_RESERVED か CoreMethods::OBJECT）に入っているか、
# 下の EXPLAINED に理由つきで載っているかを確かめる。
#
# CRuby のソースは環境にないので make check には入れない。CRuby の版を上げたときに手で流す:
#
#   curl -LO https://cache.ruby-lang.org/pub/ruby/4.0/ruby-4.0.4.tar.gz && tar xzf ruby-4.0.4.tar.gz
#   ruby harness/implicit_calls_source.rb ruby-4.0.4
#
# 集め方は字面の照合なので、関数ポインタやマクロを通した呼び出しは拾えない（実測と合わせて使う）。

require_relative "ast"

src = ARGV[0] or abort "usage: ruby harness/implicit_calls_source.rb CRUBY_SOURCE_DIR"
abort "#{src}/defs/id.def がありません" unless File.exist?(File.join(src, "defs", "id.def"))

# トップレベルに定義できない名前ではないが、ソースでほかの値に呼んでいる名前と、そのままでよい理由。
# 理由は次のどれか:
#   own:   呼ぶ相手が、その名前のメソッドを Object より手前で必ず持つ（トップレベルの def は Object の private メソッドなので、
#          相手のクラスのメソッドが先に見つかり、挙動は変わらない）
#   out:   その操作か相手のクラスが意味論にない（spinelean の Ruby で書けない）
EXPLAINED = {
  "abs" => "out: Complex・Rational の内部",
  "arg" => "out: Complex の内部",
  "ceil" => "out: Rational の内部",
  "fdiv" => "out: Rational の内部",
  "quo" => "out: Complex・Rational の内部",
  "rationalize" => "out: Complex の内部",
  "real?" => "out: Complex の内部",
  "finite?" => "out: Complex の内部",
  "any?" => "out: Set の内部",
  "each_entry" => "out: Set の内部",
  "sub" => "out: Pathname の内部",
  "bytes" => "out: Random の内部（乱数生成器のオブジェクト）",
  "set_encoding" => "out: ruby.c の起動時の処理（-E など）",
  "_fork" => "out: Process の fork",
  "dst?" => "out: Time のタイムゾーンのオブジェクト",
  "local_to_utc" => "out: Time のタイムゾーンのオブジェクト",
  "utc_to_local" => "out: Time のタイムゾーンのオブジェクト",
  "find_timezone" => "out: Time のタイムゾーンの探索",
  "name" => "out: Time のタイムゾーンのオブジェクト",
  "divmod" => "out: Time の内部",
  "fileno" => "out: IO の内部",
  "flush" => "own: $stdout（IO）に呼ぶ",
  "write" => "own: $stdout（IO）に呼ぶ（puts・print の出力先）",
  "errno" => "out: SystemCallError の内部",
  "message" => "own: 例外のオブジェクト（Exception）に呼ぶ",
  "detailed_message" => "own: 例外のオブジェクト（Exception）に呼ぶ",
  "backtrace" => "own: 例外のオブジェクト（Exception）に呼ぶ",
  "set_backtrace" => "own: 例外のオブジェクト（Exception）に呼ぶ",
  "default" => "own: Hash 自身に呼ぶ（Hash#default）",
  "flatten!" => "own: Hash#flatten が作った配列に呼ぶ",
  "dig" => "out: dig は意味論にない",
  "min" => "own: Range#minmax が Range 自身に呼ぶ",
  "max" => "own: Range#minmax が Range 自身に呼ぶ",
  "div" => "own: each_slice などの大きさ（意味論では Integer）と ArithmeticSequence（意味論にない）の内部",
  "const_added" => "own: Module・Class に呼ぶフック",
  "const_missing" => "own: Module・Class に呼ぶフック",
  "inherited" => "own: Class に呼ぶフック",
  "included" => "own: Module に呼ぶフック",
  "extended" => "own: Module に呼ぶフック",
  "prepended" => "own: Module に呼ぶフック",
  "append_features" => "own: Module に呼ぶフック",
  "prepend_features" => "own: Module に呼ぶフック",
  "extend_object" => "own: Module に呼ぶフック",
  # Fiber のスケジューラ（Fiber.set_scheduler で渡したオブジェクト）に呼ぶ名前。スケジューラは意味論にない
  **%w[address_resolve block blocking_operation_wait close fiber fiber_interrupt io_close io_pread io_pwrite io_read
       io_select io_wait io_write kernel_sleep process_wait scheduler_close timeout_after unblock]
    .to_h { [_1, "out: Fiber のスケジューラ"] }
}.freeze

# defs/id.def の名前と、C の識別子（idTo_ary など）の対応
iddef = File.read(File.join(src, "defs", "id.def"))
idmap = {}
iddef[/predefined = __LINE__\+1, %\[\\\n(.*?)\]/m, 1].each_line do |l|
  l = l.sub(/#.*/, "").strip
  next if l.empty?
  name, tok = l.split(/\s+/, 2)
  tok ||= name.sub(/\?\z/, "P").sub(/!\z/, "Bang").sub(/=\z/, "Set").then { _1[0].upcase + _1[1..] }
  idmap["id#{tok}"] = name
end

CALLERS = /\b(rb_check_funcall\w*|rb_funcall\w*|rb_respond_to|rb_obj_respond_to|check_funcall\w*|
             rb_convert_type_with_id|rb_check_convert_type_with_id|convert_type_with_id)\s*\(([^;]*?)\)\s*[;),]/mx
CONVERTERS = /\b(rb_check_convert_type|rb_convert_type|rb_check_to_integer|rb_to_integer|convert_type)\s*\([^;]*?"(\w+[?!]?)"\s*\)/m

found = Hash.new { |h, k| h[k] = [] }
Dir[File.join(src, "*.c")].sort.each do |f|
  s = File.read(f, encoding: "BINARY")
  local = {}
  s.scan(/(\w+)\s*=\s*rb_intern(?:_const)?\(\s*"([^"]+)"\s*\)/) { local[$1] = $2 }
  s.scan(/CONST_ID\(\s*(\w+)\s*,\s*"([^"]+)"\s*\)/) { local[$1] = $2 }
  s.scan(/#define\s+(id_\w+)\s+(id\w+|rb_intern\("([^"]+)"\))/) { local[$1] = $3 || idmap[$2] }
  resolve = lambda do |tok|
    tok = tok.to_s.strip
    if tok =~ /\Arb_intern(?:_const)?\(\s*"([^"]+)"\s*\)\z/ then $1
    else idmap[tok] || local[tok]
    end
  end
  base = File.basename(f)
  s.scan(CALLERS) do
    fn, args = $1, $2
    parts = args.split(",")
    name = resolve.(parts[fn.include?("convert_type_with_id") ? 3 : 1])
    found[name] << "#{base}:#{fn}" if name
  end
  s.scan(CONVERTERS) { found[$2] << "#{base}:#{$1}" }
end

names = found.keys.select { SpinelAst::METHOD_NAME.match?(_1) }.sort
covered = SpinelAst::TOP_RESERVED | CoreMethods::OBJECT
unexplained = names - covered - EXPLAINED.keys
stale = EXPLAINED.keys - names

puts "implicit-calls-source: CRuby のソースで、ほかの値に呼んでいるメソッドの名前 #{names.size} 個"
puts "  トップレベルに定義できない名前に入っている: #{(names & covered).size} 個"
puts "  理由つきで外してある（EXPLAINED）: #{(names & EXPLAINED.keys).size} 個"
warn "  EXPLAINED にあるがソースで見つからない（消してよい）: #{stale.join(' ')}" unless stale.empty?
if unexplained.empty?
  puts "implicit-calls-source: ok"
else
  unexplained.each { |n| warn "implicit-calls-source: #{n}（#{found[n].uniq.first(4).join(', ')}）が TOP_RESERVED にも EXPLAINED にもありません" }
  exit 1
end
