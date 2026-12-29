# frozen_string_literal: true

require_relative "source_rewrite_namespaces"

module SourceRewrite
  # Ruby の処理系が決めるグローバル変数の、読み書き（docs/decisions/2026-12-29-short-forms.md）。
  #
  #   old = $VERBOSE; $VERBOSE = nil      old = $__sr_verbose; $__sr_verbose = nil      （はじめは false）
  #   $LOAD_PATH.unshift("lib")           "lib"                                         （値も中身も使わないとき）
  class InterpreterGlobalPass < Pass
    include Prelude

    FLAGS = { :$VERBOSE => "verbose", :$-v => "verbose", :$-w => "verbose", :$DEBUG => "debug", :$-d => "debug" }.freeze
    PATHS = %i[$LOAD_PATH $: $-I].freeze
    # 変数を名前で見るものと、警告を見せうるもの
    SEEN = /\b(?:global_variables|trace_var|binding|eval|Ractor)\b|\bdefined\?|\$stderr\b|\bSTDERR\b/n

    private

    def plan
      return if code.match?(SEEN) || @nodes.any?(Prism::AliasGlobalVariableNode)

      globals = @nodes.select { |n| n.class.name.start_with?("Prism::GlobalVariable") }
      flags(globals.select { |n| FLAGS.key?(n.name) })
      load_paths(globals.select { |n| PATHS.include?(n.name) })
    end

    # --- $VERBOSE・$DEBUG ---

    def flags(ns)
      return if ns.empty? || @src.match?(/\A#!.*\s-/n) || ns.any? { |n| !n.is_a?(Prism::GlobalVariableReadNode) && !n.is_a?(Prism::GlobalVariableWriteNode) }

      ns.each do |n|
        g = "$#{PREFIX}#{FLAGS[n.name]}"
        @edits[n] = n.is_a?(Prism::GlobalVariableReadNode) ? -> { g } : -> { set(n, g) }
      end
      used = ns.map { FLAGS[_1.name] }.uniq
      prepend_definitions { used.map { |f| "$#{PREFIX}#{f} = false;" }.join(" ") }
    end

    # $VERBOSE に入る値は、nil・false・true のどれか。$DEBUG は書いた値のまま
    def set(n, g)
      v = n.value
      t = text(v)
      return "#{g} = #{t}" if FLAGS[n.name] == "debug" || [Prism::NilNode, Prism::TrueNode, Prism::FalseNode].include?(v.class) || v.is_a?(Prism::GlobalVariableReadNode) && FLAGS[v.name] == "verbose"

      x = temp
      kept = "#{x}.nil? ? nil : #{x} ? true : false"
      return "#{x} = (#{t}); #{g} = (#{kept})" if @parent[n].is_a?(Prism::StatementsNode) && !@parent[n].body.last.equal?(n)

      "(#{x} = (#{t}); #{g} = (#{kept}); #{x})"
    end

    # --- $LOAD_PATH ---

    def load_paths(ns)
      return if ns.empty?

      calls = ns.map { @parent[_1] }
      fine = calls.zip(ns).all? do |c, n|
        c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && %i[unshift push append prepend <<].include?(c.name) && c.block.nil? && c.arguments&.arguments&.size == 1 &&
          !c.arguments.arguments[0].is_a?(Prism::SplatNode) && !c.arguments.arguments[0].is_a?(Prism::KeywordHashNode) && unused?(c)
      end
      return if !fine || @nodes.grep(Prism::GlobalVariableReadNode).any? { |n| %i[$" $LOADED_FEATURES].include?(n.name) }

      calls.each { |c| @edits[c] = -> { pure?(c.arguments.arguments[0]) ? "nil" : "(#{text(c.arguments.arguments[0])})" } }
    end

    # 読んでも何も起きない、パスの式
    def pure?(x)
      descendants(x).all? do |n|
        [Prism::StringNode, Prism::SourceFileNode, Prism::ConstantReadNode, Prism::ArgumentsNode].include?(n.class) || n.is_a?(Prism::CallNode) && (n.name == :__dir__ || %i[dirname expand_path join].include?(n.name) && n.receiver&.slice == "File")
      end
    end

    def unused?(n) = @parent[n].is_a?(Prism::StatementsNode) && (!@parent[n].body.last.equal?(n) || @parent[@parent[n]].is_a?(Prism::ProgramNode))
  end

  # `print` の終わりに付く `$\`。入れる値が、文字列のリテラルか nil だけのとき
  #
  #   $\ = "!"; print "a", "b"            $__sr_ors = "!"; print("a", "b", $__sr_ors)
  class OutputSeparatorPass < Pass
    include Prelude

    ORS = "$#{PREFIX}ors".freeze

    private

    def plan
      ns = @nodes.select { |n| n.class.name.start_with?("Prism::GlobalVariable") && n.name == :"$\\" }
      return if ns.none?(Prism::GlobalVariableWriteNode) || code.match?(InterpreterGlobalPass::SEEN) || code.match?(/\$,|&:print\b|:print\b|\bARGF\b/n)
      return unless ns.all? { |n| n.is_a?(Prism::GlobalVariableReadNode) || n.is_a?(Prism::GlobalVariableWriteNode) && [Prism::StringNode, Prism::NilNode].include?(n.value.class) }

      prints = @nodes.grep(Prism::CallNode).select { |c| c.name == :print }
      return if method_names.include?(:print) || prints.any? { |c| c.block || heredocs_in?(c) || c.arguments.nil? }

      ns.each { |n| @edits[n] = -> { n.is_a?(Prism::GlobalVariableReadNode) ? ORS : "#{ORS} = #{text(n.value)}" } }
      prints.each { |c| @edits[c] = -> { "#{"#{text(c.receiver)}." if c.receiver}print(#{text(c.arguments)}, #{ORS})" } }
      prepend_definitions { "#{ORS} = nil;" }
    end
  end

  # 最後に読んだ行 `$_`。メソッドごと（トップレベルで1つ）の変数なので、局所変数にする。
  #
  #   $_ = "ab"; puts "x" if /a/; print   __sr_line = __sr_line; __sr_line = "ab"; puts "x" if (/a/ =~ __sr_line); print(__sr_line)
  class LastLinePass < Pass
    include Prelude

    LINE = "#{PREFIX}line".freeze
    READERS = %i[gets readline].freeze
    HIDDEN = /\b(?:binding|eval|instance_eval|class_eval|module_eval|define_method|local_variables|Thread|Fiber|Ractor|global_variables|ARGF)\b|:(?:gets|readline|print)\b|\bdefined\?/n

    private

    def plan
      lines = @nodes.select { |n| n.class.name.start_with?("Prism::GlobalVariable") && n.name == :$_ }
      matches = @nodes.select { |n| n.is_a?(Prism::MatchLastLineNode) || n.is_a?(Prism::InterpolatedMatchLastLineNode) }
      # `~/re/` は `/re/ =~ $_`。正規表現か整数かがわからなければ読まない
      tildes = @nodes.grep(Prism::CallNode).select { |c| c.name == :~ && !c.receiver.is_a?(Prism::IntegerNode) }
      calls = @nodes.grep(Prism::CallNode)
      prints = calls.select { |c| c.name == :print && c.arguments.nil? && c.block.nil? }
      return if lines.none? { |n| !n.is_a?(Prism::GlobalVariableReadNode) } && matches.empty? && tildes.empty? && (lines.empty? && prints.empty? || calls.none? { |c| READERS.include?(c.name) })
      return if code.match?(HIDDEN) || %i[gets readline print =~].intersect?(method_names) || @nodes.any?(Prism::AliasGlobalVariableNode) || matches.any? { |m| m.slice.b.include?("(?<") }

      reads = calls.select { |c| READERS.include?(c.name) }
      return if reads.any? { |c| c.name == :readline || c.safe_navigation? || c.block }

      used = lines + matches + prints + reads + tildes
      return if tildes.any? { |c| !c.receiver.is_a?(Prism::RegularExpressionNode) || c.receiver.slice.b.include?("(?<") }
      return if used.any? { |n| (f = frame(n)).is_a?(Prism::DefNode) ? f.body.nil? || heredocs_in?(f) : !f.is_a?(Prism::ProgramNode) }

      lines.each { |n| line(n) }
      matches.each { |n| @edits[n] = -> { "(#{inner(n)} =~ #{LINE})" } }
      tildes.each { |n| @edits[n] = -> { "(#{text(n.receiver)} =~ #{LINE})" } }
      prints.each { |n| @edits[n] = -> { "#{"#{text(n.receiver)}." if n.receiver}print(#{LINE})" } }
      reads.each { |n| @edits[n] = -> { "(#{LINE} = #{inner(n)})" } }
      used.map { frame(_1) }.uniq(&:__id__).each { |f| start_frame(f) }
    end

    def frame(n) = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode)

    def line(n)
      # 省略できる引数の式で、前に値を入れていない `$_` は nil
      d = enclosing(n, Prism::DefNode)
      if n.is_a?(Prism::GlobalVariableReadNode) && d&.parameters && n.location.end_offset <= d.parameters.location.end_offset &&
         descendants(d.parameters).none? { |x| x.class.name.match?(/GlobalVariable\w*Write/) && x.name == :$_ && x.location.start_offset < n.location.start_offset }
        return @edits[n] = -> { "nil" }
      end

      @edits[n] = -> { LINE.b + render(n.location.start_offset + 2, n.location.end_offset, n.compact_child_nodes) }
    end

    # 値を入れる前に読むと nil
    def start_frame(f)
      return prepend_definitions { "#{LINE} = #{LINE};" } if f.is_a?(Prism::ProgramNode)

      reword_body(f, f.body) { |t| f.end_keyword_loc ? "#{LINE} = #{LINE}; #{t}" : "(#{LINE} = #{LINE}; #{t})" }
    end
  end

  # `#!ruby -lan` のように、1行目に書いたスイッチ
  #
  #   #!ruby -ln                          __sr_1 = $stdin.read.lines(chomp: true); while $_ = __sr_1.shift; puts $_.size; end
  #   puts $_.size
  class SwitchPass < Pass
    include Prelude

    LOOP = /\A#!.*\bruby\b((?:[ \t]+-[^\n]*)?)\r?$/n

    private

    def plan
      words = @src[LOOP, 1]&.split or return
      set = switches(words) or return
      return if set[:n].nil? || code.match?(/\b(?:BEGIN|END|ARGF|ARGV|STDIN|binding|eval|next|redo|break|gets|readlines?|DATA|__END__)\b|\$stdin\b|\$VERBOSE\b|\$-/n)
      return if @nodes.any? { |n| [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode].include?(n.class) } || heredocs_in?(@root)

      values = { :$/ => set.fetch(:sep, "\n").inspect, :"$\\" => set[:ors].inspect, :"$;" => set[:split] || "nil" }
      @nodes.each do |n|
        next unless n.class.name.start_with?("Prism::GlobalVariable") && values.key?(n.name)
        raise GiveUp unless n.is_a?(Prism::GlobalVariableReadNode)

        @edits[n] = -> { values[n.name] }
      end
      prints(set[:ors].inspect) if set[:ors]
      body = @root.statements
      was = body.body.first
      all = temp
      # 本体は標準入力を読まないので、先に全部読んでも同じ
      lines = set.key?(:sep) && set[:sep].nil? ? "[$stdin.read].reject(&:empty?)" : "$stdin.read.lines(#{[(set[:sep].inspect if set.key?(:sep)), ("chomp: true" if set[:l])].compact.join(", ")})"
      head = "__sr_out_of_model(\"files given to the loop of -n\") unless ARGV.empty?; #{all} = #{lines}; while $_ = #{all}.shift;"
      head += " $F = $_.split(#{set[:split]});" if set[:a]
      tail = set[:p] ? "; print($_#{", #{set[:ors].inspect}" if set[:ors]}); end" : "; end"
      @edits[body] = -> { "#{head} ".b + inner(body) + tail.b } if was
      # 標準入力の読み方は、スイッチのないファイルのものになる
      at = @src.index(" -".b)
      @src = @src.dup.tap { |t| t[at...t.index("\n".b)] = " ".b * (t.index("\n".b) - at) }
    end

    def prints(ors)
      raise GiveUp if code.match?(/:print\b/n)

      @nodes.grep(Prism::CallNode).each do |c|
        next unless c.name == :print
        raise GiveUp if c.block

        @edits[c] = -> { "#{"#{text(c.receiver)}." if c.receiver}print(#{c.arguments ? text(c.arguments) : "$_"}, #{ors})" }
      end
    end

    # スイッチを左から読む。知らないものがあれば nil
    def switches(words)
      out = {}
      words.each do |w|
        rest = w.delete_prefix("-")
        return nil if rest == w || rest.empty?

        until rest.empty?
          c = rest.slice!(0)
          case c
          when "n" then out[:n] = true
          when "p" then out[:n] = out[:p] = true
          when "a" then out[:a] = true
          when "w" then nil
          when "l"
            out[:l] = true
            out[:ors] = out.fetch(:sep, "\n")
          when "0"
            digits = rest.slice!(/\A[0-7]{0,3}/)
            code = digits.to_i(8)
            out[:sep] = digits == "0" ? "" : code > 0o377 ? nil : code.chr
          when "F"
            out[:split] = "/#{rest}/"
            return nil if rest.empty? || rest.include?("/")

            rest = +""
          else return nil
          end
        end
      end
      out
    end
  end
end
