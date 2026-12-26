# frozen_string_literal: true

require "date"
require "prism"

module SourceRewrite
  # `require` を、読める形に書き換える（docs/decisions/2026-12-23-library-rewrite.md）。
  #
  # - 何も変えない `require`（組み込みになった set、そのファイルが使わないライブラリ）は消す。stringio は先頭に移す
  # - strscan・ostruct・json は、spinelean の Ruby で書いた定義（harness/library_sources/）のうち、使うメソッドだけを `require` の行に入れる
  # - forwardable の def_delegator などは、同じに動く def に展開する
  #
  # 定義にないメソッド・定数を使うファイルでは `require` を残し、読めない理由として知らせる。
  class LibraryPass < Pass
    # 読み込むと、ほかに読み込まれるもの
    BRINGS = { "time" => %w[date], "tmpdir" => %w[etc fileutils], "tempfile" => %w[etc tmpdir delegate fileutils] }.freeze

    # 読み込んでも、ここに書いた名前を使わなければ何も変わらないライブラリ
    ADDS = {
      "set" => nil,
      "time" => /\b(?:parse|strptime|httpdate|rfc2822|rfc822|iso8601|xmlschema|zone_offset|force_zone!|respond_to\?)/n,
      "date" => /\b(?:Date|DateTime|to_date|to_time|to_datetime|respond_to\?)/n,
      "json" => /JSON|to_json|json_creat|\bj\b|\bjj\b|respond_to\?/n,
      "ostruct" => /OpenStruct/n,
      "strscan" => /StringScanner/n,
      "monitor" => /Monitor|MonitorMixin/n,
      "forwardable" => /Forwardable/n,
      "delegate" => /Delegat/n,
      "etc" => /\bEtc\b/n,
      "stringio" => /StringIO/n,
      "securerandom" => /SecureRandom|Random/n,
      "digest" => /Digest/n,
      "base64" => /Base64/n,
      "shellwords" => /[Ss]hell/n,
      "timeout" => /Timeout/n,
      "benchmark" => /Benchmark/n,
      "optparse" => /OptionParser|OptParse|ARGV/n,
      "tmpdir" => /Dir\b|Tmpname/n,
      "tempfile" => /Tempfile|File/n,
      "fileutils" => /FileUtils/n,
      "socket" => /Socket|TCPServer|UNIXServer|Addrinfo|\bIO\b/n,
      "uri" => /URI/n
    }.freeze
    # ライブラリの定義にないメソッド（使っていれば書き換えない）。source_rewrite_check.rb が CRuby と照らす
    MISSING = {
      "strscan" => %i[concat values_at named_captures get_byte scan_byte scan_integer fixed_anchor? freeze],
      "ostruct" => %i[freeze eql? hash table new_ostruct_member! marshal_dump marshal_load encode_with init_with],
      "json" => nil,
      "date" => %i[to_time to_datetime new_offset jisx0301 marshal_dump marshal_load _dump _load _parse _iso8601 _strptime]
    }.freeze
    # 定義にないが、使っていても書き換えるメソッド（Array や String の `<<` と見分けられない）。意味論は、クラスにないメソッドの呼び出しを対象外にする
    UNDEFINED = { "strscan" => %i[<<] }.freeze
    CLASS_OF = { "strscan" => :StringScanner, "ostruct" => :OpenStruct, "json" => :JSON, "date" => :Date }.freeze
    ALWAYS = %i[initialize inspect __sr_library].freeze
    # 名前が文面になくても、組み込みのメソッドが呼ぶもの
    ALSO = { "date" => %i[<=> succ to_s] }.freeze
    # クラスの中に書く定義
    BODIES = { "date" => "include Comparable; " }.freeze
    REFLECTIVE = /\b(?:instance_methods|public_methods|method_defined\?|instance_method|define_method|method_missing|class_eval|instance_eval|instance_exec|instance_variable_get|instance_variable_set|instance_variables|Marshal|dup|clone|encoding|frozen\?|extend(?!\s+(?:Forwardable|SingleForwardable|self)\b))(?!\w)/n

    # ライブラリの定義: 名前 => [クラスかモジュールの見出し, メソッド名 => 1行にした def]
    def self.source(lib)
      (@sources ||= {})[lib] ||= begin
        text = File.read(File.join(__dir__, "library_sources", "#{lib}.rb"), encoding: "UTF-8")
        node = Prism.parse(text).value.statements.body[0]
        defs = node.body.body.to_h { |d| [d.name, d] }
        ["#{node.is_a?(Prism::ModuleNode) ? "module" : "class"} #{node.constant_path.name}", defs]
      end
    end

    # 定義の並び。同じ名前の `def self.f` と `def f` は両方ある
    def self.methods_of(lib)
      (@methods ||= {})[lib] ||= Prism.parse(File.read(File.join(__dir__, "library_sources", "#{lib}.rb"), encoding: "UTF-8")).value.statements.body[0].body.body
    end

    # 1行に1つの文だけを書いたものを、`;` でつなぐ
    def self.one_line(text) = text.lines.map(&:strip).reject { |l| l.empty? || l.start_with?("#") }.join("; ")

    private

    def plan
      top = @root.statements.body
      requires = @nodes.grep(Prism::CallNode).select { |n| n.name == :require && n.receiver.nil? && library(n) }
      return if requires.empty? && !@src.include?("Forwardable")
      return if @nodes.grep(Prism::DefNode).any? { |n| n.name == :require }

      @hoist = []
      seen = {}
      requires.sort_by { _1.location.start_offset }.each do |n|
        next unless (direct = top.include?(n)) || unused?(n)

        lib = library(n)
        if inert?(lib) && Array(BRINGS[lib]).all? { |x| inert?(x) || supplied?(x) }
          @edits[n] = -> { direct ? "" : "nil" }
        elsif direct && seen[lib]
          @edits[n] = -> { "" }
        elsif direct && lib == "stringio" && !@src.byteslice(0, n.location.start_offset).include?("StringIO")
          @hoist << lib
          @edits[n] = -> { "" }
        elsif direct && lib == "forwardable"
          forwardable(n)
        elsif direct && CLASS_OF.key?(lib)
          library_class(lib, n)
        end
        seen[lib] = true if @edits[n]
      end
      hoist(top) unless @hoist.empty?
      # OpenStruct は、どんな名前の変換にも nil を返して、ふつうのオブジェクトと違う例外になる
      guard_messages(["OpenStruct into ", "class/object expected"]) if seen["ostruct"]
    end

    # 読み込んでも、このファイルの動きが変わらないか
    def inert?(lib) = ADDS.key?(lib) && (ADDS[lib].nil? || !without_requires.match?(ADDS[lib]))

    # lib の足すものを使う前に、lib をトップレベルで読み込むか
    def supplied?(lib)
      return false if ADDS[lib].nil?

      at = @root.statements.body.find { |n| n.is_a?(Prism::CallNode) && n.name == :require && n.receiver.nil? && library(n) == lib }
      !at.nil? && !without_requires.byteslice(0, at.location.start_offset).match?(ADDS[lib])
    end

    def library(n)
      as = n.arguments&.arguments.to_a
      as.size == 1 && as[0].is_a?(Prism::StringNode) && n.block.nil? ? as[0].unescaped : nil
    end

    # 値が使われないとわかる場所（トップレベルの if・unless・begin の中の文）にあるか
    def unused?(n)
      up = @parent[n]
      while up.is_a?(Prism::StatementsNode) || up.is_a?(Prism::ElseNode) || ((up.is_a?(Prism::IfNode) || up.is_a?(Prism::UnlessNode)) && !up.predicate.equal?(n))
        n, up = up, @parent[up]
      end
      up.is_a?(Prism::ProgramNode)
    end

    # コメントと `require` を除いた文面
    def without_requires
      @without_requires ||= begin
        out = code.dup
        @nodes.grep(Prism::CallNode).each { |n| out[n.location.start_offset, n.location.length] = " " * n.location.length if n.name == :require }
        out
      end
    end

    def hoist(top)
      s = top[0]
      before = @edits[s]
      @edits[s] = -> { "require \"stringio\"; ".b + (before ? instance_exec(&before) : inner(s)).b }
    end

    # --- 定義を入れるライブラリ ---

    # 文面に出てくる、呼び出しうる名前（呼び出しと、Symbol・文字列）
    def mentioned
      @mentioned ||= @nodes.flat_map { |n|
        case n
        when Prism::CallNode then [n.name]
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then [n.read_name, n.write_name]
        when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode then %i[[] []=]
        when Prism::CallTargetNode then [n.name]
        when Prism::SymbolNode, Prism::StringNode then n.unescaped.valid_encoding? && n.unescaped.match?(/\A[a-zA-Z_]\w*[?!=]?\z/) ? [n.unescaped.to_sym] : []
        else []
        end
      }.uniq
    end

    def library_class(lib, node)
      name = CLASS_OF[lib]
      return if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) && n.name == name }
      return if @nodes.grep(Prism::ClassNode).any? { |n| n.superclass&.slice&.delete_prefix("::") == name.to_s }
      return date(node) if lib == "date"
      return if @nodes.grep(Prism::ConstantPathNode).any? { |n| n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == name }
      return if MISSING[lib] && !(MISSING[lib] & called).empty?
      return if without_requires.match?(REFLECTIVE) || (lib == "strscan" && code.include?("\\K"))
      return json(node) if lib == "json"

      extra = lib == "ostruct" ? members : []
      return if extra.nil?

      text = build(lib, mentioned, extra)
      @edits[node] = -> { text }
    end

    # 受け手つきで呼ぶ名前
    def called
      @called ||= @nodes.flat_map { |n|
        case n
        when Prism::CallNode then n.receiver ? [n.name] : []
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then [n.read_name, n.write_name]
        when Prism::BlockArgumentNode then n.expression.is_a?(Prism::SymbolNode) ? [n.expression.unescaped.to_sym] : []
        else []
        end
      }.uniq
    end

    # names のメソッドと、そこから呼ぶメソッドだけを残した定義
    def build(lib, names, extra = [])
      head, defs = LibraryPass.source(lib)
      keep = {}
      queue = defs.keys & (names + ALWAYS + ALSO.fetch(lib, []))
      queue.delete(:==) unless compares?
      queue << :to_s if defs.key?(:to_s) && (names.include?(:puts) || names.include?(:print) || @nodes.of(Prism::EmbeddedStatementsNode, Prism::EmbeddedVariableNode).any? { |n| n.is_a?(Prism::EmbeddedStatementsNode) || n.is_a?(Prism::EmbeddedVariableNode) })
      while (m = queue.shift)
        next if keep[m]

        keep[m] = true
        queue.concat(LibraryPass.methods_of(lib).select { |d| d.name == m }.flat_map { |d| d.body ? descendants(d).flat_map { |x| calls_in(x) } : [] } & defs.keys)
      end
      body = LibraryPass.methods_of(lib).filter_map { |d| LibraryPass.one_line(d.slice) if keep[d.name] } + extra
      own = "%i[#{hiding(defs.keys).join(" ")}]"
      "#{head}; #{BODIES[lib]}#{body.join("; ")}; end".gsub("__SR_OWN__", own).b
    end

    def calls_in(x)
      return [x.name] if x.is_a?(Prism::CallNode)

      []
    end

    # 値どうしの `==` が起こりうるか。書いた値との比較は、ライブラリのオブジェクトの `==` でなくても同じ結果になる
    def compares?
      @nodes.grep(Prism::CallNode).any? do |n|
        (%i[== !=].include?(n.name) ? [n.receiver, *n.arguments&.arguments].none? { |x| x.nil? || constant?(x) } : (OperatorPass::EQUALITY + %i[include? member?]).include?(n.name))
      end
    end

    # OpenStruct の項目の名前になると、もともとあるメソッドを隠すもののうち、このファイルで呼ばれうるもの
    def hiding(own)
      implicit = %i[inspect to_s == class is_a? hash nil? respond_to? to_h each_pair dig]
      ((CoreMethods::OBJECT.map(&:to_sym) & Object.public_instance_methods) + %i[puts p print raise new to_str to_ary to_hash to_proc to_sym coerce to_path to_io to_int to_regexp] + own.grep(/\A[a-z]/)).uniq & (called + implicit)
    end

    # OpenStruct の項目を読み書きするメソッド。`o.x` は、項目がなければ nil
    def members
      _, defs = LibraryPass.source("ostruct")
      asked = @nodes.grep(Prism::CallNode).select { |n| n.name == :respond_to? }
      # OpenStruct は、もとのメソッドに `!` をつけた別名を持つ
      return nil if called.any? { |m| m.end_with?("!") && (defs.key?(m[0..-2].to_sym) || CoreMethods::OBJECT.include?(m[0..-2])) }
      return nil if asked.any? || without_requires.match?(/\b(?:uniq|tally|to_set|Set|group_by|send|__send__|public_send|method)\b/n)

      fixed = defs.keys | hiding(defs.keys)
      writes, reads = (called - fixed).partition { _1.end_with?("=") }
      with_args = @nodes.grep(Prism::CallNode).select { |n| n.receiver && n.arguments }.map(&:name)
      reads.select { _1.match?(/\A[a-z_]\w*[?!]?\z/) && !_1.start_with?("__sr") && _1 != :new }.map { |m|
        with_args.include?(m) ? "def #{m}(*a) = a.empty? ? @table[:#{m}] : __sr_out_of_model(\"an OpenStruct member called with arguments\")" : "def #{m} = @table[:#{m}]"
      } + writes.select { _1.match?(/\A[a-z_]\w*=\z/) }.map { |m| "def #{m}(value); __sr_store(:#{m.to_s.chomp("=")}, value); end" }
    end

    # --- date ---

    DATE_NAMES = { MONTHNAMES: Date::MONTHNAMES, ABBR_MONTHNAMES: Date::ABBR_MONTHNAMES, DAYNAMES: Date::DAYNAMES, ABBR_DAYNAMES: Date::ABBR_DAYNAMES }.transform_values(&:inspect).freeze
    DATE_CONSTANTS = DATE_NAMES.merge(ITALY: "2299161", ENGLAND: "2361222", JULIAN: "Float::INFINITY", GREGORIAN: "(-Float::INFINITY)").freeze

    # 日の単位の Date だけのファイル。DateTime や、Time との変換を使うファイルは読まない
    def date(node)
      return if without_requires.gsub(/\b(?:dup|clone|encoding|frozen\?)(?!\w)/n, "").match?(REFLECTIVE) || without_requires.match?(/DateTime/n) || !(MISSING["date"] & mentioned).empty?

      paths = @nodes.grep(Prism::ConstantPathNode).select { |n| n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == :Date }
      return unless paths.all? { |n| n.name == :Error || DATE_CONSTANTS.key?(n.name) }

      paths.each { |n| @edits[n] = -> { DATE_CONSTANTS[n.name] } unless n.name == :Error }
      text = build("date", mentioned + (@nodes.any?(Prism::HashPatternNode) ? [:deconstruct_keys] : []) + (hashed? ? %i[eql? hash] : []))
      # `Date::Error` の名前がどこに出るかを追えないファイルでは、正しくない日付は意味論の対象外にする
      named = paths.any? { |n| n.name == :Error } || @nodes.grep(Prism::RescueNode).none? { |n| n.reference } && !code.match?(/\$!/n)
      text = named ? text.sub("include Comparable; ", "include Comparable; class Error < ArgumentError; end; ") : text.gsub('raise(Error, "invalid date")', "#{PREFIX}out_of_model(\"an invalid date\")")
      @edits[node] = -> { text }
    end

    # 値を Hash のキーや、同じ値をまとめるメソッドに使うかもしれないか。使わないと言えるときだけ、eql? と hash を置かない
    def hashed?
      @nodes.any? do |n|
        case n
        when Prism::AssocNode then !constant?(n.key)
        when Prism::HashNode then n.elements.empty? || n.elements.any?(Prism::AssocSplatNode)
        when Prism::ConstantReadNode then %i[Set Hash].include?(n.name)
        when Prism::CallNode then %i[uniq uniq! tally tally_by group_by to_h to_set hash eql? union difference intersection intersect? disjoint? & | ^ invert transform_keys chunk product].include?(n.name) || n.name == :- && !(a = n.arguments&.arguments&.first).nil? && !constant?(a) && !(a.is_a?(Prism::CallNode) && a.receiver.is_a?(Prism::ConstantReadNode)) || %i[[]= store].include?(n.name) && !(a = n.arguments&.arguments&.first).nil? && !constant?(a)
        when Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexOperatorWriteNode, Prism::IndexTargetNode then n.arguments.nil? || !n.arguments.arguments.all? { constant?(_1) }
        when Prism::SymbolNode then %w[uniq tally group_by to_h to_set hash eql? & | - ^].include?(n.unescaped)
        else false
        end
      end
    end

    # --- json ---

    JSON_CALLS = %i[generate pretty_generate dump parse].freeze

    def json(node)
      calls = @nodes.grep(Prism::CallNode).select { |n| n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :JSON }
      uses = @nodes.grep(Prism::ConstantReadNode).count { |n| n.name == :JSON }
      return unless uses == calls.size && calls.all? { json_call?(_1) }

      defs = @nodes.grep(Prism::DefNode).select { |n| n.name == :to_json }
      own = defs.map { |d| json_owner(d) }
      return if own.any?(&:nil?) || (own.any? && calls.any? { _1.name == :pretty_generate })
      return if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == "to_json" }

      sends = @nodes.grep(Prism::CallNode).select { |n| n.name == :to_json }
      return unless sends.all? { |n| n.receiver && !n.safe_navigation? && n.block.nil? && json_arguments?(n) }

      sends.each { |n| @edits[n] = -> { "__sr_to_json(#{text(n.receiver)}, 1)" } }
      calls.each { |n| symbolize(n) if n.name == :parse && n.arguments.arguments.size == 2 }
      defs.each { |d| @edits[d] = -> { json_def(d) } }
      names = calls.map(&:name).uniq
      names << :__sr_generate unless sends.empty? && (names - [:parse]).empty?
      names << :__sr_own if own.any?
      before, after = own.uniq.partition { _1.location.start_offset < node.location.start_offset }
      text = build("json", names)
      after.sort_by! { _1.location.start_offset }
      once = after.any? && defines_only?(after.last)
      text = "#{text}; #{json_helper(before)}".b unless names == [:parse] || once
      @edits[node] = -> { text }
      after.each_with_index do |c, i|
        next if once && !c.equal?(after.last)

        @edits[c] = -> { "#{inner(c)}; #{json_helper(before + after.first(i + 1))}".b }
      end
    end

    # 引数1つの呼び出しか、`parse(s, symbolize_names: …)`
    def json_call?(n)
      as = n.arguments&.arguments.to_a
      return false if !JSON_CALLS.include?(n.name) || n.block || as.empty? || as.any?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode)
      return true if as.size == 1

      kw = as[1]
      n.name == :parse && as.size == 2 && kw.is_a?(Prism::KeywordHashNode) && kw.elements.size == 1 && kw.elements[0].is_a?(Prism::AssocNode) && kw.elements[0].key.slice == "symbolize_names:" &&
        [Prism::TrueNode, Prism::FalseNode].any? { kw.elements[0].value.is_a?(_1) }
    end

    def symbolize(n)
      kw = n.arguments.arguments[1]
      @edits[kw] = -> { kw.elements[0].value.slice }
    end

    # to_json を定義したクラス（トップレベルのもの）。引数を、ほかの to_json に渡すほかに使っていれば nil
    def json_owner(d)
      c = @parent[@parent[d]]
      return nil unless c.is_a?(Prism::ClassNode) && c.superclass.nil? && @parent[@parent[c]].is_a?(Prism::ProgramNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && d.receiver.nil?
      return nil if descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || x.is_a?(Prism::YieldNode) || (x.is_a?(Prism::CallNode) && x.name == :block_given?) }

      names = d.parameters ? descendants(d.parameters).filter_map { |p| p.name if p.respond_to?(:name) } : []
      used = descendants(d).select { |x| x.respond_to?(:name) && names.include?(x.name) && x.class.name.include?("LocalVariable") }
      used.all? { |x| up = @parent[x]; up = @parent[up] if up.is_a?(Prism::SplatNode); up.is_a?(Prism::ArgumentsNode) && @parent[up].is_a?(Prism::CallNode) && @parent[up].name == :to_json } ? c : nil
    end

    def json_arguments?(n)
      as = n.arguments&.arguments.to_a
      d = enclosing(n, Prism::DefNode)
      return true if as.empty?

      as.size == 1 && d && d.name == :to_json && (as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::LocalVariableReadNode) || as[0].is_a?(Prism::ForwardingArgumentsNode))
    end

    def json_def(d)
      from = d.name_loc.end_offset
      rest = d.parameters ? (d.rparen_loc || d.parameters.location).end_offset : (d.rparen_loc&.end_offset || from)
      "def #{PREFIX}op_json#{render(rest, d.location.end_offset, [d.body].compact)}".b
    end

    def json_helper(classes)
      mine = classes.reverse.map { |c| "x.is_a?(#{c.constant_path.name}) ? JSON.__sr_own(x.#{PREFIX}op_json) : " }.join
      "def __sr_to_json(x, depth) = #{mine}JSON.__sr_generate(x, depth)"
    end

    # --- forwardable ---

    DELEGATORS = { def_delegator: :one, def_instance_delegator: :one, def_delegators: :many, def_instance_delegators: :many,
                   def_single_delegator: :one, def_single_delegators: :many }.freeze

    def forwardable(node)
      extends = @nodes.grep(Prism::CallNode).select { |n| n.name == :extend && n.arguments&.arguments.to_a.any? { |a| a.is_a?(Prism::ConstantReadNode) && %i[Forwardable SingleForwardable].include?(a.name) } }
      uses = @nodes.grep(Prism::ConstantReadNode).count { |n| %i[Forwardable SingleForwardable].include?(n.name) }
      return unless extends.all? { |n| n.receiver.nil? && n.arguments.arguments.size == 1 && class_body?(n) } && uses == extends.size

      return if code.match?(/\b(?:class_eval|module_eval|instance_eval|eval)\b/n)

      calls = @nodes.grep(Prism::CallNode).select { |n| n.receiver.nil? && DELEGATORS.key?(n.name) }
      return if @nodes.grep(Prism::CallNode).any? { |n| %i[instance_delegate single_delegate delegate].include?(n.name) }

      texts = calls.to_h { |n| [n, class_body?(n) && delegators(n, extends)] }.compare_by_identity
      return unless texts.values.all?

      texts.each { |n, t| @edits[n] = -> { t } }
      extends.each { |n| @edits[n] = -> { "" } }
      @edits[node] = -> { "" }
    end

    def class_body?(n)
      c = @parent[@parent[n]]
      c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode) || c.is_a?(Prism::SingletonClassNode)
    end

    def delegators(n, extends)
      as = n.arguments&.arguments.to_a
      names = as.map { |a| (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) ? a.unescaped : (return nil) }
      return nil if names.size < 2

      single = n.name.start_with?("def_single") || extends.any? { |e| @parent[e].equal?(@parent[n]) && e.arguments.arguments[0].name == :SingleForwardable }
      return nil if @parent[@parent[n]].is_a?(Prism::ModuleNode) && !single

      target = names[0].match?(/\A[A-Za-z_@$][\w.:]*[?!]?\z/) ? names[0] : (return nil)
      pairs = DELEGATORS[n.name] == :many ? names.drop(1).map { [_1, _1] } : [[names[1], names[2] || names[1]]]
      return nil if pairs.any? { |m, a| %w[__send__ __id__].include?(m) || [m, a].any? { |x| x.match?(/\A(?:!|!=|=~|===|<=>|`)\z/) } }

      defs = pairs.map { |m, a| delegator(target, m, a, single) }
      defs.all? ? defs.join("; ").b : nil
    end

    # `def a(…) = t.m(…)`。引数の数は、このファイルの `x.a(…)` の呼び出しから決める
    def delegator(target, method, name, single)
      head = "def #{"self." if single}#{name}"
      return nil if single && name.match?(/\W\z/) && !name.match?(/\w[?!]\z/)
      return name.match?(/\A[a-z_]\w*=\z/) ? "#{head}(v); #{target}.#{method.chomp("=")} = v; end" : nil if method.match?(/\A[a-z_]\w*=\z/)

      calls = @nodes.grep(Prism::CallNode).select { |n| n.name == name.to_sym }
      return nil if calls.any? { |c| c.arguments&.arguments.to_a.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } }
      return "#{head}; return #{target}.each unless block_given?; #{target}.each { |x| yield x }; end" if method == "each" && name == "each"
      return nil if @nodes.grep(Prism::SymbolNode).any? { |n| n.unescaped == name && @parent[n].is_a?(Prism::BlockArgumentNode) && !method.match?(/\A[a-z_]/) }

      block = calls.any?(&:block)
      sizes = (calls.map { |c| c.arguments&.arguments.to_a.size } | (calls.empty? ? [0] : [])).sort
      return operator_delegator(head, target, method, sizes, block) unless method.match?(/\A[a-z_]\w*[?!]?\z/)
      return nil unless name.match?(/\A[a-z_]\w*[?!]?\z/)

      b = block ? "&b" : nil
      if sizes.size == 1
        list = %w[x y z w v].first(sizes[0])
        return nil if list.size < sizes[0]

        return "#{head}(#{[*list, b].compact.join(", ")}) = #{target}.#{method}(#{[*list, b].compact.join(", ")})"
      end
      call = sizes.map { |k| "a.size == #{k} ? #{target}.#{method}(#{[*(0...k).map { "a[#{_1}]" }, b].compact.join(", ")}) : " }.join
      "#{head}(#{["*a", b].compact.join(", ")}) = #{call}__sr_out_of_model(\"a delegator with this number of arguments\")"
    end

    def operator_delegator(head, target, method, sizes, block)
      return nil if block || !OperatorPass::NAMES.key?(method.to_sym) || !head.match?(/\W\z|\w\z/)

      sizes = [method == "[]=" ? 2 : 1] if sizes == [0]
      return nil unless sizes.size == 1

      case method
      when "[]" then sizes[0].between?(1, 2) ? "#{head}(#{%w[x y].first(sizes[0]).join(", ")}) = #{target}[#{%w[x y].first(sizes[0]).join(", ")}]" : nil
      when "[]=" then sizes[0] == 2 ? "#{head}(x, y); #{target}[x] = y; end" : nil
      when /@\z|~/ then nil
      else sizes[0] == 1 ? "#{head}(x) = #{target} #{method} x" : nil
      end
    end
  end
end
