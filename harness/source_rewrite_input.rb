# frozen_string_literal: true

require "prism"

module SourceRewrite
  # 標準入力（`gets`・`$stdin`・`ARGF`）と `ENV` を、起動したときの入力を持つ定数を読み書きする形に書き換える
  # （docs/decisions/2026-12-23-stdin-env.md）。
  #
  # - `__sr_stdin`: まだ読んでいない行の配列。`__sr_env`: 名前と値の Hash。どちらも harness/ast.rb が定数 `STDIN`・`ENV` に読み、
  #   最初の値は SpinelAst.with_input（差分テスト）と `spinel-sem lean-src`（定理）が入れる
  # - 表にない使い方が1つでもあれば、その入力は何も書き換えない（ast.rb が読めない理由を知らせる）
  class InputPass < Pass
    # 標準入力と区別できないとき（引数があれば、引数の名前のファイルを読む）
    FILES = '__sr_out_of_model("reading the files named in ARGV")'
    # 読んだ行を覚える・行の区切りを変える変数
    LINE_GLOBALS = %i[$_ $. $< $/ $-0].freeze
    LINE_CALLS = %i[gets readline readlines].freeze
    IO_CALLS = %i[gets readline readlines read each_line eof?].freeze
    # ARGF.eof? は読む前だと IOError。ARGF.readline は終わりで Spinel が nil を返す
    ARGF_CALLS = %i[gets readlines read each_line].freeze

    # キーを受け取るメソッドと、引数の数
    ENV_KEYS = { "[]": 1..1, fetch: 1..2, key?: 1..1, has_key?: 1..1, include?: 1..1, member?: 1..1, delete: 1..1,
                 values_at: 0.., slice: 0.. }.freeze
    ENV_BARE = %i[to_h to_hash keys values size length empty? to_a].freeze
    ENV_BLOCKS = %i[map flat_map filter_map select filter reject any? all? none? count find sum].freeze
    ENV_SELF = %i[each each_pair].freeze

    # 標準入力と環境変数を、このファイルに書いた呼び出しの外で読むもの（子プロセスが受け継ぐ、Time が TZ を読む）と、読んだ行のエンコーディングを変えるもの
    SHARING_CONSTS = %i[Process IO Signal Open3 PTY Time Date DateTime].freeze
    SHARING_CALLS = %i[system spawn exec fork syscall trap ` default_external= default_internal=].freeze

    private

    def plan
      # Object のメソッドを持たない受け手と、行ごとに回す起動の指定（`#!ruby -n`）があるファイルでは、何を読むか決められない
      return if @src.include?("BasicObject") || @src.match?(/\A#!.*\s-/n)
      return if @nodes.any? { |n| shares_input?(n) }

      @defs = []
      @wraps = []
      stdin
      env
      return if @defs.empty?

      # 引数の中の書き換えと重なるので、包む書き換えは最後に重ねる
      @wraps.each { |n, name| wrap(n, name) }
      at = @root.statements.body.find { |s| !(s.is_a?(Prism::CallNode) && s.name == :require) }
      before = @edits[at]
      @edits[at] = -> { "#{@defs.uniq.join("; ")}; ".b + (before ? instance_exec(&before) : inner(at)).b }
    end

    def shares_input?(n)
      return true if n.is_a?(Prism::XStringNode) || n.is_a?(Prism::InterpolatedXStringNode)
      return SHARING_CALLS.include?(n.name) if n.is_a?(Prism::CallNode)

      n.class.name.match?(/\APrism::Constant/) && n.respond_to?(:name) && SHARING_CONSTS.include?(n.name)
    end

    def wrap(n, name)
      before = @edits[n]
      @edits[n] = -> { "#{name}(".b + (before ? instance_exec(&before) : inner(n)).b + ")".b }
    end

    # --- 標準入力 ---

    def stdin
      calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && input_call?(n) }
      return if calls.empty? || calls.any? { |c| !readable?(c) }
      return if input_objects.any? { |n| !calls.include?(@parent[n]) }
      return if @nodes.any? { |n| last_line?(n) }
      # ARGF.each_line で終わりまで読んだ後の ARGF.read は nil（Spinel は空文字列）
      return if calls.any? { argf?(_1) && _1.name == :each_line } && calls.any? { argf?(_1) && _1.name == :read }

      @fresh = frozen_seen? || strings_mutated?
      pieces, lines = calls.partition { piece?(_1) }
      @bytes = pieces.any? { %i[bytes byte].include?(unit(_1)) }
      calls.each { |c| @edits[c] = pieces.include?(c) ? -> { piece_text(c) } : -> { read_text(c) } }
      stdin_defs(lines)
      piece_defs(pieces)
    end

    def input_objects
      @nodes.select do |n|
        (n.class.name.start_with?("Prism::GlobalVariable") && n.name == :$stdin) ||
          (n.class.name.match?(/\APrism::Constant(?!Path)/) && n.respond_to?(:name) && %i[STDIN ARGF].include?(n.name))
      end
    end

    def input_call?(n)
      return bare_names.include?(n.name) if n.receiver.nil?

      input_object?(n.receiver)
    end

    # レシーバなしで Kernel のものを呼ぶ名前。同じ名前を定義するか Symbol に書いたファイルでは、どれを呼ぶか決められない
    def bare_names
      @bare_names ||= LINE_CALLS - @nodes.grep(Prism::DefNode).map(&:name) - @nodes.grep(Prism::SymbolNode).map { _1.unescaped.to_sym }
    end

    def input_object?(r) = (r.is_a?(Prism::GlobalVariableReadNode) && r.name == :$stdin) || (r.is_a?(Prism::ConstantReadNode) && %i[STDIN ARGF].include?(r.name))

    def argf?(c) = c.receiver.nil? || (c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :ARGF)

    def readable?(c)
      return false if c.safe_navigation?
      return piece_readable?(c) if piece?(c)
      return false unless (c.receiver.nil? ? LINE_CALLS : argf?(c) ? ARGF_CALLS : IO_CALLS).include?(c.name)
      return c.block.is_a?(Prism::BlockNode) && chomp_arg?(c, argf: !argf?(c)) && unused_value?(c) if c.name == :each_line

      # `gets(chomp: true)`・`readline(chomp: true)` は、Spinel が受け手のないものを断る
      c.block.nil? && chomp_arg?(c, argf: !%i[read eof?].include?(c.name) && (c.receiver || c.name == :readlines))
    end

    # 引数なしか、（argf なら）`chomp: true` だけ
    def chomp_arg?(c, argf:)
      return true if c.arguments.nil?

      argf && chomp?(c)
    end

    def chomp?(c)
      as = c.arguments&.arguments.to_a
      as.size == 1 && as[0].is_a?(Prism::KeywordHashNode) && as[0].elements.size == 1 && as[0].elements[0].slice.match?(/\Achomp:\s*true\z/)
    end

    def last_line?(n)
      (n.class.name.start_with?("Prism::GlobalVariable") && LINE_GLOBALS.include?(n.name)) ||
        n.is_a?(Prism::MatchLastLineNode) || n.is_a?(Prism::InterpolatedMatchLastLineNode) ||
        (n.is_a?(Prism::CallNode) && ((n.name == :print && n.arguments.nil?) || n.name == :~)) || (n.is_a?(Prism::AliasGlobalVariableNode))
    end

    def read_text(c)
      name = { eof?: "__sr_stdin.empty?", each_line: "__sr_#{"argf_" if argf?(c)}each_line#{"_chomp" if chomp?(c)}" }.fetch(c.name) { "__sr_#{c.name}" }
      return "#{name} #{text(c.block)}" if c.name == :each_line

      out = argf?(c) ? "(ARGV.empty? ? #{name} : #{FILES})" : name
      return out unless chomp?(c)

      x = temp
      c.name == :readlines ? "#{out}.map { |#{x}| __sr_chomp(#{x}) }" : "__sr_chomp(#{out})"
    end

    def stdin_defs(calls)
      names = calls.map(&:name)
      @defs.concat(gets_defs) if names.any? { %i[gets readline each_line].include?(_1) || (@bytes && _1 == :readlines) }
      @defs << 'def __sr_readline = __sr_gets || raise(EOFError, "end of file reached")' if names.include?(:readline)
      @defs << readlines_def if names.include?(:readlines)
      @defs.concat(read_defs) if names.include?(:read)
      @defs << CHOMP if calls.any? { chomp?(_1) }
      calls.select { _1.name == :each_line }.each do |c|
        gets = argf?(c) ? "(ARGV.empty? ? __sr_gets : #{FILES})" : "__sr_gets"
        value = chomp?(c) ? "__sr_chomp(s)" : "s"
        @defs << "def __sr_#{"argf_" if argf?(c)}each_line#{"_chomp" if chomp?(c)}; while (s = #{gets}); yield #{value}; end; end"
      end
    end

    # 新しい String
    FRESH = '+"#{s}"'
    CHOMP = 'def __sr_chomp(s) = !s.nil? && s.end_with?("\n") ? s.chomp : s'

    # 次の行（文字の途中まで読みうるファイルでは、読み始めた行の残り）を読む
    def gets_defs
      return [*take_defs, "def __sr_gets = #{fresh("__sr_take")}"] if @bytes

      ["def __sr_gets#{@fresh ? "; s = __sr_stdin.shift; s.nil? ? nil : #{FRESH}; end" : " = __sr_stdin.shift"}"]
    end

    def readlines_def
      return "def __sr_readlines; a = []; while (s = __sr_gets); a << s; end; a; end" if @bytes

      "def __sr_readlines; a = __sr_stdin.#{@fresh ? "map { |s| #{FRESH} }" : "dup"}; __sr_stdin.clear; a; end"
    end

    def read_defs
      return [*take_defs, "def __sr_read; i = $__sr_pos; $__sr_pos = 0; s = __sr_stdin.join; __sr_stdin.clear; #{fresh("i == 0 ? s : __sr_slice(s, i, s.bytesize - i)")}; end"] if @bytes

      ["def __sr_read; s = __sr_stdin.join; __sr_stdin.clear; #{@fresh ? FRESH : "s"}; end"]
    end

    # 読んだ行を書き換えるか、同じオブジェクトかを調べるファイルでは、行ごとに新しい String を作る。
    # 配列のリテラルしか代入しない変数への `<<` は数えない（FreshStrings.mutates? と同じ理由）
    def strings_mutated?
      @nodes.any? do |n|
        next false unless n.is_a?(Prism::CallNode) && n.receiver
        next true if %i[equal? object_id __id__].include?(n.name)

        FreshStrings::MUTATORS.include?(n.name.to_s) && !(n.name == :<< && array_variable?(n.receiver))
      end
    end

    def array_variable?(r)
      return false unless r.is_a?(Prism::LocalVariableReadNode)

      @nodes.none? { |n| n.is_a?(Prism::RequiredParameterNode) && n.name == r.name } &&
        @nodes.select { |n| n.is_a?(Prism::LocalVariableWriteNode) && n.name == r.name }.then { |ws| ws.any? && ws.all? { _1.value.is_a?(Prism::ArrayNode) } }
    end

    # ast.rb の input_frozen? が「凍結を調べる」と見るもの
    def frozen_seen? = @src.match?(/frozen\?|FrozenError/n)

    # 値を使わない場所にあるか。メソッドの最後の文なら、そのメソッドの呼び出しがどれも値を使わない場所にあるか
    def unused_value?(n, seen = [])
      up = @parent[n]
      case up
      when Prism::StatementsNode then !up.body.last.equal?(n) || unused_value?(up, seen)
      when Prism::ProgramNode, Prism::WhileNode, Prism::UntilNode then !(up.respond_to?(:predicate) && up.predicate.equal?(n))
      when Prism::IfNode, Prism::UnlessNode then !up.predicate.equal?(n) && unused_value?(up, seen)
      when Prism::ElseNode then unused_value?(up, seen)
      when Prism::DefNode
        return true if seen.include?(up.name)
        return false if @nodes.any? { |s| s.is_a?(Prism::SymbolNode) && s.unescaped == up.name.to_s }

        @nodes.select { |c| c.is_a?(Prism::CallNode) && c.name == up.name }.all? { unused_value?(_1, seen + [up.name]) }
      else false
      end
    end

    # --- ENV ---

    def env
      uses = @nodes.select { |n| n.class.name.match?(/\APrism::Constant(?!Path)/) && n.respond_to?(:name) && n.name == :ENV }
      return if uses.empty?

      owners = uses.map { @parent[_1] }
      writes = owners.any? { |c| !c.is_a?(Prism::CallNode) || %i[[]= store delete].include?(c.name) }
      return unless uses.zip(owners).all? { |u, c| env_use?(u, c, writes) }

      uses.zip(owners).each { |u, c| env_edit(u, c) }
      @defs << 'def __sr_env_key(k) = k.is_a?(String) && !k.include?("\0") ? k : __sr_out_of_model("an ENV name that is not a String without NUL")' if @wraps.any?
      return unless writes

      @defs << (frozen_seen? ? 'def __sr_env_copy(v) = (+"#{v}").freeze' : 'def __sr_env_copy(v) = "#{v}"')
      @defs << 'def __sr_env_set(k, v); ' \
               '__sr_out_of_model("setting ENV to a name or a value that is not allowed") unless k.is_a?(String) && !k.empty? && !k.include?("=") && !k.include?("\0") && (v.nil? || (v.is_a?(String) && !v.include?("\0"))); ' \
               'v.nil? ? __sr_env.delete(k) : __sr_env[k] = __sr_env_copy(v); v; end'
    end

    def env_use?(use, c, writes)
      return c.receiver.equal?(use) && env_args(c)&.size == 1 && literal_name?(env_args(c)[0]) && !c.safe_navigation? if c.is_a?(Prism::IndexOrWriteNode)
      return false unless c.is_a?(Prism::CallNode) && c.receiver.equal?(use) && !c.safe_navigation?

      as = env_args(c) or return false
      block = c.block
      return as.size == 2 && block.nil? if %i[[]= store].include?(c.name)
      return ENV_KEYS[c.name].cover?(as.size) && (block.nil? || default_block?(c, as)) if ENV_KEYS.key?(c.name)
      return as.empty? && block.nil? if ENV_BARE.include?(c.name)
      return as.size == 1 && block.nil? && as[0].is_a?(Prism::StringNode) if %i[value? has_value?].include?(c.name)

      as.empty? && block.is_a?(Prism::BlockNode) && !writes && (ENV_BLOCKS.include?(c.name) || (ENV_SELF.include?(c.name) && unused_value?(c)))
    end

    # `ENV.fetch("A") { 値 }` の、名前を受け取らず、変数を作らない1つの式のブロック（Hash#fetch のブロックは意味論にない）
    def default_block?(c, as)
      b = c.block
      c.name == :fetch && as.size == 1 && literal_name?(as[0]) && b.is_a?(Prism::BlockNode) && b.parameters.nil? && b.body.is_a?(Prism::StatementsNode) && b.body.body.size == 1 &&
        descendants(b.body).none? { |n| n.class.name.match?(/LocalVariable.*Write|LocalVariableTarget|BreakNode|NextNode|RedoNode|DefNode/) }
    end

    # ふつうの引数だけなら、その並び
    def env_args(c)
      as = c.arguments&.arguments.to_a
      as if as.none? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::BlockArgumentNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } || heredocs_in?(a) }
    end

    # そのまま Hash のキーにしてよい名前
    def literal_name?(k) = k.is_a?(Prism::StringNode) && !heredoc?(k) && k.unescaped.match?(/\A[^=\0]+\z/)

    def env_edit(use, c)
      as = env_args(c)
      if c.is_a?(Prism::IndexOrWriteNode)
        @edits[c] = -> { "(__sr_env[#{text(as[0])}] || __sr_env_set(#{text(as[0])}, #{text(c.value)}))" }
      elsif c.name == :fetch && c.block
        @edits[c] = -> { "(__sr_env.key?(#{text(as[0])}) ? __sr_env[#{text(as[0])}] : (#{text(c.block.body)}))" }
      elsif %i[[]= store].include?(c.name)
        @edits[c] = -> { "__sr_env_set(#{text(as[0])}, #{text(as[1])})" }
      else
        @edits[use] = -> { "__sr_env" }
        keys = ENV_KEYS.key?(c.name) ? (c.name == :fetch ? as.first(1) : as) : []
        keys.each { |k| @wraps << [k, "__sr_env_key"] unless literal_name?(k) }
        # Hash#to_h は自分を返す
        @edits[c] = -> { "__sr_env.merge({})" } if %i[to_h to_hash].include?(c.name)
      end
    end
  end
end
