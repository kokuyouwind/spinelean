# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_libraries"
require_relative "source_rewrite_sockets"

module SourceRewrite
  # ファイル・パイプ・パスの計算（docs/decisions/2026-12-25-program-files.md）。
  #
  #   File.write("a.txt", "x\n")          File.write("a.txt", "x\n")      （File は、中身をプログラムの中に持つ代わりのクラス）
  #   r, w = IO.pipe; w.puts 1            r, w = IO.pipe; Files__sr.puts_on(w, [1])
  #   File.join(Dir.tmpdir, "a#{$$}")     File.join("/\u{F0000}tmp", "a#{"\u{F0000}pid"}")
  #
  # 代わりのクラスは harness/library_sources/files.rb。プロセス番号と一時ディレクトリの名前は、どんな値でも結果が同じとわかる使い方
  # （パスに入れて、ファイルの操作にだけ渡す）のときだけ印の文字列にする。はじめの状態で結果が変わる使い方は、動いたら対象外で止める
  class FilePass < Pass
    include Prelude
    include SocketForms

    SOURCE = File.join(__dir__, "library_sources", "files.rb")
    MODELS = %i[File IO Dir].freeze
    # File と IO のどちらでも呼べるもの。`IO.read("| cmd")` のような名前は、動いたら対象外で止まる
    SHARED = %i[read write readlines foreach binread binwrite].freeze
    # パスを受け取り、パスを含まない値を返すクラスメソッドのうち、引数の全部がパスのもの（残りは1つ目だけ）
    ALL_PATHS = %i[join delete unlink rename expand_path absolute_path copy_stream].freeze
    # パスの文字列を返すもの
    PATH_VALUES = %i[join basename dirname extname split expand_path absolute_path].freeze
    # パスの文字列やその並びに呼んでも、パスの中身が結果に出ないもの。値は、結果もパスを含むか
    KEEPS = { to_s: true, dup: true, freeze: true, :+ => true, each: true, map: true, each_with_index: true, first: true, last: true, :[] => true, reverse: true, to_a: true,
              reverse_each: true, values: true, each_value: true, nil?: false, is_a?: false, :! => false }.freeze
    CONSTANTS = { "NULL" => '"/dev/null"', "RDONLY" => 0, "WRONLY" => 1, "RDWR" => 2, "CREAT" => 64, "TRUNC" => 512, "APPEND" => 1024, "SEEK_SET" => 0, "SEEK_CUR" => 1, "SEEK_END" => 2,
                  "SEPARATOR" => '"/"', "Separator" => '"/"' }.freeze
    PID = '"\u{F0000}pid"'
    TEMP = '"/\u{F0000}tmp"'
    ASKS = %i[is_a? kind_of? instance_of? == != ===].freeze
    HIDDEN = %r{\b(?:ObjectSpace|instance_eval|instance_exec|Ractor|Thread|Fiber|binding|instance_variables|instance_variable_get|instance_variable_set|Marshal|singleton_class|define_singleton_method|method_missing|ancestors|instance_methods|instance_method|public_methods|methods|undef_method|remove_method|const_get|refine|global_variables|fork|spawn|system|exec|popen|reopen|\w*Socket|TCPServer|UNIXServer|Addrinfo|Tempfile|Gem|autoload|load|require_relative)\b|io/console|\$std(?:out|err)\.syswrite|send(?:__)?[\s(]*:(?:puts|print|printf|putc)\b|\$(?:PROGRAM_NAME|0|\.|_)(?!\w)}n
    SOCKET_HIDDEN = Regexp.new(HIDDEN.source.sub('\w*Socket|TCPServer|UNIXServer|Addrinfo|', ""), Regexp::NOENCODING)
    ALWAYS = %i[__sr_library initialize].freeze

    # { クラスの名前 => { [クラスのメソッドか, 名前] => def } }
    def self.library
      @library ||= Prism.parse(File.read(SOURCE, encoding: "UTF-8")).value.statements.body.to_h do |n|
        [n.constant_path.slice.to_sym, n.body.body.grep(Prism::DefNode).to_h { |d| [[!d.receiver.nil?, d.name], d] }]
      end
    end

    private

    def plan
      @reads = @nodes.select { |n| n.is_a?(Prism::ConstantReadNode) && models.include?(n.name) }
      return if !sockets? && @reads.all? { |n| @parent[n].is_a?(Prism::ConstantPathNode) || asked?(n) }

      check
      check_sockets if sockets?
      @names = Hash.new { |h, k| h[k] = {} }
      taint
      @reads.each { |n| constant(n) }
      shown_classes if sockets?
      @nodes.each { |n| call(n) if n.is_a?(Prism::CallNode) }
      @nodes.each { |n| @edits[n] = -> { PID } if source?(n) && !tmp?(n) }
      at = @root.statements.body.first
      was = @edits[at]
      @edits[at] = -> { "#{definitions} ".b + (was ? instance_exec(&was) : inner(at)).b }
    end

    # クラスメソッドのキーワード引数を渡す位置: 名前 => [位置, 名前, …]。間は既定値で埋める
    KEYWORDS = {
      open: [%w[mode], %w[perm], %w[encoding external_encoding]], read: [[], [], %w[encoding external_encoding], %w[mode]], write: [[], [], %w[encoding external_encoding], %w[mode]],
      readlines: [[], [], %w[chomp], %w[encoding external_encoding]], foreach: [[], [], %w[chomp], %w[encoding external_encoding]]
    }.freeze
    DEFAULTS = { open: %w["r" nil nil], read: %w[nil nil nil "r"], write: ["", "nil", "nil", '"w"'], readlines: %w[:__sr_unset :__sr_unset false nil], foreach: %w[:__sr_unset :__sr_unset false nil] }.freeze

    def keyword_call(n, name, as)
      made = name == :new ? :open : name
      places = KEYWORDS[made] or raise GiveUp
      hash = as.last
      as = as[0...-1]
      raise GiveUp if as.empty? || as.any? { |a| a.is_a?(Prism::SplatNode) } || as.size - 1 > places.size || heredocs_in?(n)

      given = hash.elements.to_h do |e|
        raise GiveUp unless e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !e.value.is_a?(Prism::ImplicitNode) && simple_value?(e.value)

        [places.index { |ks| ks.include?(e.key.unescaped) } || raise(GiveUp), e.value]
      end
      (@keyword_calls ||= []) << [:File, [true, :"#{PREFIX}#{made}"]]
      raise GiveUp if given.size != hash.elements.size || given.keys.min < as.size - 1

      @edits[n] = lambda do
        rest = places.each_index.map { |i| as[i + 1] ? text(as[i + 1]) : given[i] ? text(given[i]) : DEFAULTS[made][i] }
        "File.#{PREFIX}#{made}(#{[text(as[0]), *rest].join(", ")})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}"
      end
      raise GiveUp if n.block && !n.block.is_a?(Prism::BlockNode)
    end

    # 組み込みのクラスの呼び出しの `*xs` は読めないので、配列を受け取る関数にする
    def splat_call(n, as)
      helper = { join: "join", delete: "remove_all", unlink: "remove_all" }.fetch(n.name) { return }
      raise GiveUp if n.block || heredocs_in?(n)

      (@helpers ||= []) << helper.to_sym
      @edits[n] = -> { "Files__sr.#{helper}([#{as.map { |a| text(a) }.join(", ")}]#{", 0" if n.name == :join})" }
    end

    # 計算する順を変えてもよい値
    def simple_value?(v) = [Prism::StringNode, Prism::SymbolNode, Prism::TrueNode, Prism::FalseNode, Prism::NilNode, Prism::IntegerNode, Prism::ConstantPathNode, Prism::LocalVariableReadNode].any? { v.is_a?(_1) }

    # `io.gets(chomp: true)`・`io.read_nonblock(n, exception: false)`
    def keyword_method(n, as)
      hash = as.last
      return unless %i[gets readline readlines each_line read_nonblock write_nonblock].include?(n.name)
      raise GiveUp unless hash.elements.size == 1 && (e = hash.elements[0]).is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !n.safe_navigation? && !heredocs_in?(n)

      as = as[0...-1]
      if e.key.unescaped == "chomp" && e.value.is_a?(Prism::TrueNode) && as.none?(Prism::SplatNode)
        helper = { gets: :gets_chomp, readline: :readline_chomp, readlines: :readlines_chomp, each_line: :lines_chomp }.fetch(n.name) { raise GiveUp }
        raise GiveUp if n.block && !n.block.is_a?(Prism::BlockNode) || (n.name == :each_line && n.block.nil?)

        @edits[n] = -> { "Files__sr.#{helper}(#{[n.receiver, *as].map { |a| text(a) }.join(", ")})#{" #{text(n.block)}" if n.block}" }
      elsif e.key.unescaped == "exception" && as.any? && as.none?(Prism::SplatNode)
        raise GiveUp unless simple_value?(e.value)

        helper = n.name == :read_nonblock ? :quiet_read : :quiet_write
        raise GiveUp if as.size > (n.name == :read_nonblock ? 2 : 1)

        @edits[n] = -> { "Files__sr.#{helper}(#{[n.receiver, e.value, *as].map { |a| text(a) }.join(", ")})" }
      else raise GiveUp
      end
      (@helpers ||= []) << helper
    end

    def models = sockets? ? MODELS + SocketForms::CLASSES : MODELS

    # { クラスの名前 => { [クラスのメソッドか, 名前] => def } }。ソケットのクラスと、IO・File に足すものも入れる
    def library
      return FilePass.library unless sockets?

      @library ||= SocketForms.library.each_with_object(FilePass.library.dup) { |(k, (_, _, ds)), all| all[k] = (all[k] || {}).merge(ds) }
    end

    # ソケットのクラスが、上のクラスから受け継ぐクラスメソッドを持つクラス
    def class_owner(c)
      k = c.receiver.name
      return unless sockets? && SocketForms::CLASSES.include?(k)

      k = SocketForms.library[k]&.first&.to_sym until k.nil? || library[k]&.key?([true, c.name])
      k
    end

    def model_call?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && models.include?(n.receiver.name)

    def model_of(c) = c.receiver.name == :IO && SHARED.include?(c.name) ? :File : c.receiver.name

    def check
      # `/tmp` と Dir.tmpdir は同じ場所のことが多いが、代わりのファイルでは別の名前になる
      raise GiveUp if code.match?(/\b(?:mk)?tmpdir\b/n) && @nodes.any? { |n| n.is_a?(Prism::StringNode) && n.unescaped.b.start_with?("/tmp") }
      raise GiveUp if code.match?(sockets? ? SOCKET_HIDDEN : HIDDEN) || (code.match?(/\brespond_to\?/n) && code.match?(/:size\b/n)) || (code.match?(/\bStringIO\b/n) && !code.match?(/require\s*\(?\s*["']stringio["']/n))

      @nodes.each do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode
          raise GiveUp if n.constant_path.slice.match?(/\A(?:::)?(?:File|IO|Dir|Object|Kernel|StringIO|Process|Errno|SystemCallError)\b/) || (n.is_a?(Prism::ClassNode) && n.superclass&.slice&.match?(/\A(?:::)?(?:File|IO|Dir)\b/))
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode then raise GiveUp if models.include?(n.name)
        when Prism::XStringNode, Prism::InterpolatedXStringNode, Prism::DefinedNode, Prism::ForwardingArgumentsNode, Prism::MatchLastLineNode then raise GiveUp
        when Prism::CallNode then raise GiveUp if (n.name == :each && n.arguments) || %i[to_io to_path ~].include?(n.name) || (n.name == :select && n.receiver.nil?)
        when Prism::DefNode then raise GiveUp if %i[puts print printf open require p].include?(n.name)
        when Prism::ConstantPathNode
          raise GiveUp if n.slice.match?(/\A(?:::(?:File|IO|Dir)|Process|File::Stat)\b/)
        end
      end
      @reads.each do |n|
        c = @parent[n]
        next if asked?(n)

        next if SocketForms::CLASSES.include?(n.name) && !(c.is_a?(Prism::CallNode) && c.receiver.equal?(n))

        if c.is_a?(Prism::ConstantPathNode) then raise GiveUp unless CONSTANTS.key?(c.name.to_s) && !@parent[c].is_a?(Prism::ConstantPathNode)
        else
          raise GiveUp unless c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && !c.safe_navigation?

          own = library[model_of(c)]
          next if (c.name == :new && c.receiver.name == :File && c.block.nil?) || (SocketForms::CLASSES.include?(c.receiver.name) && %i[new class name to_s inspect == ===].include?(c.name) && c.block.nil?) || (c.name == :tmpdir && c.arguments.nil?)
          raise GiveUp unless own.key?([true, c.name]) || class_owner(c) || wait?(c) || (c.name == :pipe && c.receiver.name == :IO && c.arguments.nil?)
        end
      end
    end

    def asked?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::WhenNode)
      return true if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[=== ==].include?(up.name)

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && ASKS.include?(c.name)
    end

    # --- 値のわからない部分を含む文字列の行き先 ---

    def tmp?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Dir && %i[tmpdir mktmpdir].include?(n.name)

    def source?(n)
      return n.name == :$$ if n.is_a?(Prism::GlobalVariableReadNode)

      tmp?(n) || (n.is_a?(Prism::CallNode) && n.name == :pid && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Process && n.arguments.nil?)
    end

    def taint
      raise GiveUp if @nodes.any? { |n| n.is_a?(Prism::ConstantReadNode) && n.name == :Process && !source?(@parent[n]) }
      return if @nodes.none? { |n| source?(n) }

      @hot = {}.compare_by_identity
      @queue = @nodes.select { |n| source?(n) }
      while (n = @queue.shift)
        next if @hot[n]

        @hot[n] = true
        flow(n)
      end
    end

    def heat(n) = @queue << n

    # 変数・定数・メソッドの名前を、値のわからない部分を含むものにする
    def name(kind, name)
      return if @names[kind][name]

      @names[kind][name] = true
      @nodes.each do |n|
        hit = case kind
              when :local then n.is_a?(Prism::LocalVariableReadNode) && n.name == name
              when :ivar then n.is_a?(Prism::InstanceVariableReadNode) && n.name == name
              when :gvar then n.is_a?(Prism::GlobalVariableReadNode) && n.name == name
              when :const then (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == name
              when :def then n.is_a?(Prism::CallNode) && n.name == name
              end
        heat(n) if hit
        raise GiveUp if n.is_a?(Prism::SymbolNode) && kind == :def && n.unescaped == name.to_s
        raise GiveUp if kind == :ivar && n.is_a?(Prism::CallNode) && %i[attr_reader attr_accessor attr].include?(n.name)
        raise GiveUp if kind == :local && (n.is_a?(Prism::ImplicitNode) || n.is_a?(Prism::ItLocalVariableReadNode))
      end
    end

    def parameters(ps)
      return if ps.nil?
      raise GiveUp if ps.is_a?(Prism::NumberedParametersNode) || ps.is_a?(Prism::ItParametersNode)

      descendants(ps).each { |p| name(:local, p.name) if p.respond_to?(:name) && p.name && !p.is_a?(Prism::BlockParameterNode) }
    end

    # n の値が行く先。結果に出うる使い方なら GiveUp
    def flow(n)
      up = @parent[n]
      if n.is_a?(Prism::CallNode) && n.name == :mktmpdir && n.block then parameters(n.block.is_a?(Prism::BlockNode) ? n.block.parameters : raise(GiveUp)) end
      case up
      when Prism::StatementsNode then up.body.last.equal?(n) ? value_of(up) : nil
      when Prism::ParenthesesNode, Prism::EmbeddedStatementsNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::ElseNode, Prism::BeginNode, Prism::OrNode, Prism::AndNode, Prism::SplatNode then heat(up)
      when Prism::IfNode, Prism::UnlessNode then heat(up) unless up.predicate.equal?(n)
      when Prism::LocalVariableWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableOperatorWriteNode then (name(:local, up.name); heat(up))
      when Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode then (name(:ivar, up.name); heat(up))
      when Prism::GlobalVariableWriteNode then (name(:gvar, up.name); heat(up))
      when Prism::ConstantWriteNode then (name(:const, up.name); heat(up))
      when Prism::MultiWriteNode
        up.lefts.each { |t| t.is_a?(Prism::LocalVariableTargetNode) ? name(:local, t.name) : raise(GiveUp) }
        raise GiveUp if up.rest || up.rights.any? || value_used?(up)
      when Prism::OptionalParameterNode then name(:local, up.name)
      when Prism::ArgumentsNode then argument(n, up)
      when Prism::CallNode then receiver(n, up)
      else raise GiveUp
      end
    end

    def value_used?(n) = !(@parent[n].is_a?(Prism::StatementsNode) && (!@parent[n].body.last.equal?(n) || @parent[@parent[n]].is_a?(Prism::ProgramNode)))

    # 文の並びの最後の値が行く先
    def value_of(stmts)
      up = @parent[stmts]
      case up
      when Prism::ProgramNode, Prism::ClassNode, Prism::ModuleNode, Prism::WhileNode, Prism::UntilNode, Prism::EnsureNode then nil
      when Prism::DefNode then name(:def, up.name)
      when Prism::BlockNode then heat(@parent[up])
      when Prism::RescueNode then raise GiveUp
      else heat(up)
      end
    end

    def argument(n, args)
      c = @parent[args]
      return enclosing(c, Prism::DefNode).then { |d| d ? name(:def, d.name) : raise(GiveUp) } if c.is_a?(Prism::ReturnNode)

      if c.is_a?(Prism::YieldNode)
        d = enclosing(c, Prism::DefNode) or raise GiveUp
        return @nodes.each { |x| x.is_a?(Prism::CallNode) && x.name == d.name && x.block && (x.block.is_a?(Prism::BlockNode) ? parameters(x.block.parameters) : raise(GiveUp)) }
      end
      raise GiveUp unless c.is_a?(Prism::CallNode)

      if model_call?(c)
        raise GiveUp unless ALL_PATHS.include?(c.name) || args.arguments.first.equal?(n)

        heat(c) if PATH_VALUES.include?(c.name) || c.name == :mktmpdir
      elsif c.name == :+ then heat(c)
      elsif c.name == :open && c.receiver.nil? && args.arguments.first.equal?(n) then nil
      else
        made = c.name == :new ? :initialize : c.name
        defs = @nodes.select { |d| d.is_a?(Prism::DefNode) && d.name == made }
        raise GiveUp if defs.empty? || (c.receiver && !c.receiver.is_a?(Prism::SelfNode) && !c.receiver.is_a?(Prism::ConstantReadNode) && c.name != :new)

        defs.each { |d| parameters(d.parameters) }
      end
    end

    def receiver(n, c)
      raise GiveUp unless c.receiver.equal?(n)

      if n.is_a?(Prism::CallNode) && n.name == :mktmpdir && n.block then raise GiveUp end
      keep = KEEPS.fetch(c.name) { raise GiveUp }
      raise GiveUp if c.block && !c.block.is_a?(Prism::BlockNode)

      parameters(c.block.parameters) if c.block
      heat(c) if keep
    end

    # --- 書き換え ---

    def constant(n)
      return socket_constant(n) if SocketForms::CLASSES.include?(n.name)

      c = @parent[n]
      @edits[c] = -> { CONSTANTS[c.name.to_s].to_s } if c.is_a?(Prism::ConstantPathNode)
    end

    def call(n)
      as = n.arguments&.arguments.to_a
      if n.receiver.nil?
        case n.name
        when :require then @edits[n] = -> { "nil" } if as[0].is_a?(Prism::StringNode) && ["tmpdir", "stringio", *("socket" if sockets?)].include?(as[0].unescaped)
        when :open
          raise GiveUp if as.empty?

          @edits[n] = -> { "File.#{inner(n)}" }
        end
      elsif model_call?(n)
        if n.name == :tmpdir then @edits[n] = -> { TEMP }
        elsif wait?(n) then wait(n, as)
        elsif as.any?(Prism::SplatNode) then splat_call(n, as)
        elsif as.last.is_a?(Prism::KeywordHashNode) then keyword_call(n, n.name, as)
        elsif n.name == :new && n.receiver.name == :File then replace_name(n, "File.open")
        elsif model_of(n) != n.receiver.name then replace_name(n, "File.#{n.name}")
        end
      elsif as.last.is_a?(Prism::KeywordHashNode) then (sockets? && quiet_socket(n, as)) || keyword_method(n, as)
      elsif %i[puts print printf].include?(n.name) && !stream?(n.receiver)
        raise GiveUp if n.safe_navigation? || n.block || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || heredocs_in?(a) }

        list = -> { "[#{as.map { |a| text(a) }.join(", ")}]" }
        @edits[n] = if n.name == :printf then -> { "Files__sr.print_on(#{text(n.receiver)}, [format(#{as.map { |a| text(a) }.join(", ")})])" }
                    else -> { "Files__sr.#{n.name}_on(#{text(n.receiver)}, #{list.call})" }
                    end
        (@helpers ||= []) << (n.name == :puts ? :puts_on : :print_on)
      end
    end

    # メソッドの名前（受け手も含む）だけを変える
    def replace_name(n, name) = @edits[n] = -> { "#{name}#{render(n.message_loc.end_offset, n.location.end_offset, [n.arguments, n.block].compact)}" }

    def stream?(r) = (r.is_a?(Prism::GlobalVariableReadNode) && %i[$stdout $stderr $>].include?(r.name)) || (r.is_a?(Prism::ConstantReadNode) && %i[STDOUT STDERR].include?(r.name))

    # --- 代わりのクラスの文面 ---

    def mentioned
      @mentioned ||= @nodes.flat_map { |n|
        case n
        when Prism::CallNode then [n.name]
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then [n.read_name, n.write_name]
        when Prism::CallTargetNode then [n.name]
        when Prism::SymbolNode, Prism::StringNode then n.unescaped.valid_encoding? && n.unescaped.match?(/\A[a-zA-Z_]\w*[?!=]?\z/) ? [n.unescaped.to_sym] : []
        else []
        end
      }.uniq
    end

    # 代わりのクラスにない IO・File のメソッド
    def self.missing = @missing ||= (IO.instance_methods(false) | File.instance_methods(false)) - library.values_at(:IO, :File).flat_map(&:keys).map(&:last) - %i[puts print printf to_io to_path]

    def definitions
      lib = library
      names = mentioned + ALWAYS + %i[each inspect]
      queue = lib.flat_map { |k, ds| ds.keys.select { |own, m| k == :Files__sr ? @helpers&.include?(m) : k == :Sockets__sr ? @socket_helpers&.include?(m) : ALWAYS.include?(m) || (own ? wanted?(k, m) : names.include?(m)) }.map { |m| [k, m] } }
      queue.concat(@keyword_calls || [])
      seen = {}
      while (k = queue.shift)
        next if seen[k]

        seen[k] = true
        used = descendants(lib[k[0]][k[1]])
        used.grep(Prism::CallNode).each { |c| edges(lib, k, c).each { |x| queue << x unless seen[x] } }
      end
      stubs = ((FilePass.missing - lib[:IO].keys.map(&:last) - (lib[:BasicSocket] || {}).keys.map(&:last)) & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"IO##{m}\")" }
      texts = lib.map do |c, ds|
        own = ds.filter_map { |m, d| LibraryPass.one_line(d.slice) if seen[[c, m]] }
        own.insert(1, "include Enumerable") if c == :IO
        own.concat(stubs) if c == :IO
        own.concat((SocketForms.absent(c) & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"#{c.to_s.delete_suffix("__sr")}##{m}\")" }) if sockets?
        head = { Files__sr: "module Files__sr", File: "class File < IO" }.fetch(c) { sockets? ? socket_head(c) : "class #{c}" }
        "#{head}; #{own.join("; ")}; end; "
      end
      "require \"stringio\"; #{"class SocketError < StandardError; end; " if sockets?}$#{PREFIX}files = {}; $#{PREFIX}new_dirs = {}; $#{PREFIX}dirs = 0;#{" $#{PREFIX}ports = [];" if sockets?} $#{PREFIX}error_texts = #{error_texts?}; #{errors(texts.join)}"
    end

    # システムコールの例外の名前が出てこないファイルでは、起きたら対象外で止める（クラスの定義を足すと、読めなくなる書き方がある）
    def errors(text)
      return text if code.match?(/\b(?:Errno|SystemCallError)\b/n)

      text.gsub(/raise\(Errno::\w+(?:, (?:"\#\{__sr_failed\(.*?\)\}"|msg))?\)/, "#{PREFIX}out_of_model(\"a system call error\")")
    end

    # 例外の文を読みうるか。例外の値の使い方が、クラスを聞くものだけなら読まない
    def error_texts?
      names = @nodes.grep(Prism::RescueNode).filter_map(&:reference)
      return true if @nodes.any? { |n| n.is_a?(Prism::GlobalVariableReadNode) && n.name == :$! } || !names.all?(Prism::LocalVariableTargetNode)

      names = names.map(&:name)
      @nodes.any? do |n|
        next if !n.is_a?(Prism::LocalVariableReadNode) || !names.include?(n.name)

        up = @parent[n]
        !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[class is_a? kind_of? instance_of? errno nil?].include?(up.name))
      end
    end

    # 代わりのクラスの定義 k の中の呼び出し c が呼びうる定義
    def edges(lib, k, c)
      own = c.receiver.is_a?(Prism::ConstantReadNode) ? c.receiver.name : (k[0] if (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)) && k[1][0])
      return lib[own]&.key?([true, c.name]) ? [[own, [true, c.name]]] : own == :File && c.name == :new ? [] : [] if own

      lib.keys.select { |x| lib[x].key?([false, c.name]) && handle?(x, c) }.map { |x| [x, [false, c.name]] }
    end

    # 定義の中で、代わりのクラスのオブジェクトの入る変数
    HANDLES = %i[a b f o d r w @peer @data].freeze

    def handle?(x, c)
      c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode) || c.name.start_with?(PREFIX) || (c.receiver.respond_to?(:name) && (HANDLES.include?(c.receiver.name) || (sockets? && SocketForms::HANDLES.include?(c.receiver.name)) || c.receiver.name == :writer)) || (x == :FileData__sr && c.name == :io)
    end

    def wanted?(k, m) = @nodes.any? { |n| (model_call?(n) && (class_owner(n) || model_of(n)) == k && (n.name == m || (n.name == :new && m == :open))) || (k == :File && m == :open && n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :open) }
  end
end
