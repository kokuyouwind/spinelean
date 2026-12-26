# frozen_string_literal: true

require_relative "source_rewrite_exit_hooks"

module SourceRewrite
  # `exit`・`abort` と `SystemExit`（docs/decisions/2026-12-25-exit.md）。Ruby の `exit` は SystemExit を起こし、
  # だれも受け取らなければ、メッセージを出さずに終わる。意味論には SystemExit も静かな終わりもないので、文面で作る。
  #
  #   exit                class SystemExit < Exception; … end; …
  #   puts "after"        begin; __sr_exit(true); puts "after"; rescue SystemExit => t; __sr_quit(t); end
  #
  # トップレベルの文の並びごとに受け取り、状態が 0 なら残りの文を動かさずに終わる。1 なら受け取らなかったことにして（意味論の終了の状態は、
  # 受け取られない例外と同じ 1）、ほかの状態は意味論で表せないので対象外で止める。
  class ExitPass < ExitHookPass
    # 終わり方がほかのスレッド・プロセスで決まるもの、名前からメソッドを呼ぶもの、
    # クラスの定義やメソッドの定義で動くフック（`begin` に入れられないところで動く）
    HIDDEN = /\b(?:inherited|included|extended|prepended|extend_object|append_features|method_added|singleton_method_added|const_missing|const_added|fork|exec|trap|Thread|Ractor|Signal|ObjectSpace|TracePoint|exit!|set_trace_func|binding|eval|autoload|method_missing|exit_value)(?!\w)|\$stderr\s*=|\bBasicObject\b/n
    # ExitHookPass が読まずに残した at_exit と、別のプロセスを動かすもの
    LEFT = %i[at_exit spawn popen system `].freeze
    NAMES = %i[exit abort].freeze
    # 例外の値をファイルから見るもの。見なければ、中身のない例外クラスで足りる
    SEEN = /\bSystemExit\b|\$!|\bcause\b|\bException\b|\$ERROR_INFO/n

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| quits?(n) }
      made = @nodes.grep(Prism::ConstantReadNode).any? { |n| n.name == :SystemExit }
      return if (calls.empty? && !made) || code.match?(HIDDEN) || helpers_redefined?
      return if @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::DefNode) && NAMES.include?(n.name)) || (n.is_a?(Prism::SymbolNode) && NAMES.include?(n.unescaped.to_sym)) }
      return if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.slice == "SystemExit" }
      return if @nodes.of(Prism::PostExecutionNode, Prism::XStringNode, Prism::InterpolatedXStringNode, Prism::CallNode).any? { |n| n.is_a?(Prism::PostExecutionNode) || n.is_a?(Prism::XStringNode) || n.is_a?(Prism::InterpolatedXStringNode) || (n.is_a?(Prism::CallNode) && LEFT.include?(n.name)) }
      return if @nodes.of(Prism::PreExecutionNode, Prism::ReturnNode).any? { |n| n.is_a?(Prism::PreExecutionNode) || (n.is_a?(Prism::ReturnNode) && enclosing(n, Prism::DefNode, Prism::LambdaNode).nil?) }
      return if calls.any? { |n| !callable?(n) } || !bodies_plain?

      @seen = code.gsub(/\brescue Exception; #{PREFIX}run_hooks; raise; end/n, "").match?(SEEN)
      calls.each { |n| @edits[n] = -> { "#{PREFIX}#{n.name == :abort ? "abort" : "exit"}(#{arguments(n).empty? ? (n.name == :abort ? "" : "true") : text(arguments(n)[0])})" } }
      catch_all
      note_failures
      prepend_definitions { definitions(calls) }
    end

    def arguments(n) = n.arguments&.arguments || []

    def quits?(n)
      n.is_a?(Prism::CallNode) && NAMES.include?(n.name) && (n.receiver.nil? || (n.receiver.is_a?(Prism::ConstantReadNode) && %i[Kernel Process].include?(n.receiver.name)))
    end

    def callable?(n)
      as = arguments(n)
      as.size <= 1 && n.block.nil? && !n.safe_navigation? && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
    end

    DECLARING = %i[attr_reader attr_writer attr_accessor include extend private public protected private_class_method public_class_method module_function private_constant].freeze

    # クラスの本体は `begin` に入れられない。動く文があると、終わった後に動いたり、そこで終わったりしうる
    def bodies_plain?
      @nodes.all? do |c|
        next true unless [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { |k| c.is_a?(k) }
        next false if c.is_a?(Prism::ClassNode) && c.superclass && (!settled?(c.superclass) || descendants(c.superclass).any? { |n| n.is_a?(Prism::CallNode) && !record?(n) })

        c.body.nil? || (c.body.is_a?(Prism::StatementsNode) && c.body.body.all? { |s| declares?(s) })
      end
    end

    def declares?(s)
      return true if [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::AliasMethodNode, Prism::UndefNode].any? { |k| s.is_a?(k) }
      return settled?(s.value) && descendants(s.value).all? { |n| !n.is_a?(Prism::CallNode) || record?(n) || n.name == :freeze } || record_made?(s) if s.is_a?(Prism::ConstantWriteNode)

      s.is_a?(Prism::CallNode) && s.receiver.nil? && DECLARING.include?(s.name) && settled?(s)
    end

    # 式の中の定数は、どれも終わった後に読めるか。`K = Later` の Later に終わる前の文が代入していなければ、NameError になる
    def settled?(e)
      [e, *descendants(e)].grep(Prism::ConstantReadNode).all? do |c|
        Object.const_defined?(c.name) || @nodes.any? do |d|
          d.location.start_offset < c.location.start_offset &&
            (d.is_a?(Prism::ClassNode) || d.is_a?(Prism::ModuleNode) ? d.constant_path.slice == c.slice : d.is_a?(Prism::ConstantWriteNode) && d.name == c.name && (definition?(d) || in_class?(d)))
        end
      end
    end

    def in_class?(d) = !enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil?

    def catch_all
      runs = @root.statements.body.chunk_while { |a, b| definition?(a) == definition?(b) }.reject { |r| definition?(r[0]) }
      @exited = "$#{PREFIX}exited" if runs.size > 1
      runs.each_with_index do |r, i|
        t = temp
        around(r[0], "#{"if #{@exited}.nil?; " if i > 0}begin; ", "")
        around(r[-1], "", "; rescue SystemExit => #{t}; #{PREFIX}quit(#{t}); end#{"; end" if i > 0}")
      end
    end

    # 終わるときのブロックが、ほかの例外で終わりかけているところを `exit` で終わらせると、CRuby は前の例外を標準エラーに出してから、
    # `exit` の状態で終わる。意味論の終わり方は1つなので、対象外で止める
    def note_failures
      run = @nodes.grep(Prism::DefNode).find { |n| n.name == :"#{PREFIX}run_hooks" } or return
      @failed = "$#{PREFIX}failed"
      call = descendants(run).find { |n| n.is_a?(Prism::CallNode) && n.name == :call }
      @edits[call] = -> { "(#{PREFIX}note($!); #{inner(call)})" }
    end

    def definitions(calls)
      stop = ->(why) { "#{PREFIX}out_of_model(\"#{why}\")" }
      raised = @seen ? ->(s, m) { "raise(SystemExit.new(#{s}, #{m}))" } : ->(s, m) { "$#{PREFIX}status = #{s}; raise(SystemExit, #{m})" }
      out = +""
      if @seen
        out << "class SystemExit < Exception; def status = @status; def success? = @status.nil? || @status == 0; " \
               "def initialize(*r); a = r[0]; n = 1; if r.empty?; n = 0; @status = 0; elsif a.is_a?(TrueClass); @status = 0; elsif a.is_a?(FalseClass); @status = 1; elsif a.is_a?(Integer); @status = a; " \
               "elsif a.is_a?(Float); @status = a.to_i; elsif a.nil? || a.is_a?(String) || a.is_a?(Symbol); n = 0; @status = 0; else; #{stop["SystemExit.new with these arguments"]}; end; " \
               "raise(ArgumentError, \"wrong number of arguments (given \#{r.size - n}, expected 0..1)\") if r.size - n > 1; b = r[n]; #{stop["SystemExit.new with these arguments"]} unless b.nil? || b.is_a?(String) || b.is_a?(Symbol); super(b); end; end; "
      else
        out << "class SystemExit < Exception; end; $#{PREFIX}status = 0; "
      end
      out << "#{@exited} = nil; " if @exited
      out << "def #{PREFIX}quit(e); #{"#{stop["exit after another exception"]} if #{@failed}; " if @failed}s = #{@seen ? "e.status" : "$#{PREFIX}status"}; " \
             "if s.is_a?(Integer) && s % 256 == 0; #{"#{@exited} = true; " if @exited}elsif s.nil? || (s.is_a?(Integer) && s % 256 == 1); raise(SystemExit, \"exit\"); else; #{stop["an exit status other than 0 and 1"]}; end; nil; end; "
      out << "#{@failed} = false; def #{PREFIX}note(e); #{@failed} = true unless e.nil? || e.is_a?(SystemExit); nil; end; " if @failed
      if calls.any? { |n| n.name != :abort }
        out << "def #{PREFIX}exit(v); if v.is_a?(TrueClass); s = 0; elsif v.is_a?(FalseClass); s = 1; elsif v.is_a?(Integer) && v.abs < 2147483648; s = v; elsif v.is_a?(Float) && v.abs < 2147483648.0; s = v.to_i; " \
               "elsif v.nil?; raise(TypeError, \"no implicit conversion from nil to integer\"); elsif v.is_a?(String) || v.is_a?(Symbol) || v.is_a?(Array) || v.is_a?(Hash); raise(TypeError, \"no implicit conversion of \#{v.class} into Integer\"); " \
               "else; #{stop["exit with this status"]}; end; #{raised["s", "\"exit\""]}; end; "
      end
      if calls.any? { |n| n.name == :abort }
        out << "def #{PREFIX}abort(m = \"exit\"); unless m.is_a?(String); #{stop["abort with a message other than a String"]}; end; #{raised["1", "m"]}; end; "
      end
      out
    end
  end
end
