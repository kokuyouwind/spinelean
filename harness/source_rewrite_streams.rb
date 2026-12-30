# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_libraries"

module SourceRewrite
  # 標準出力・標準エラー出力を値として使う形（docs/decisions/2026-12-24-standard-streams.md）。
  #
  #   io = $stdout; io.puts(1)        io = $__sr_stdout; io.puts(1)   （$__sr_stdout は代わりのクラス IO のオブジェクト）
  #   $stdout = StringIO.new; puts 1  $__sr_out = StringIO.new; Port__sr.puts_to($__sr_out, [1])
  #   warn("x")・putc(65)・5.display  Port__sr.caution($__sr_err, ["x"]) など
  #
  # 代わりのクラスは harness/library_sources/stdio.rb。`$stdout.puts(x)` のように直接呼ぶだけのファイルは、HelperPass が `puts(x)` にする。
  # 端末かどうかや、ファイルとして開き直すことは写さない（呼べば対象外で止める）
  class StreamPass < Pass
    include Prelude

    OUT = "$#{PREFIX}stdout"
    ERR = "$#{PREFIX}stderr"
    NAMES = { :$stdout => "out", :$> => "out", :$stderr => "err" }.freeze
    CONSTANTS = { STDOUT: OUT, STDERR: ERR }.freeze
    # `$stdout` を差し替えたとき、このファイルのクラスが自分で定義していれば呼ばれるもの
    PORT = %i[write puts print putc].freeze
    MODELED = File.read(File.join(__dir__, "library_sources", "stdio.rb"), encoding: "UTF-8")[/^class IO$.*?^end$/m].scan(/^  def ([^\s(;]+)/).flatten.map(&:to_sym).freeze
    # クラスに定義できない名前。`def` と呼び出しの両方を `__sr_puts` などに変える
    RENAMED = %i[puts print].freeze
    # 代わりのクラスに定義できず、IO のオブジェクトに呼ぶと結果が変わるもの
    COPIES = %i[freeze dup clone to_io].freeze
    MISSING = ((IO.instance_methods(false) | Enumerable.instance_methods(false)) - MODELED - RENAMED - COPIES - %i[printf]).freeze
    HIDDEN = /\b(?:ObjectSpace|instance_eval|instance_exec|Ractor|Thread|binding|instance_variables|instance_variable_get|instance_variable_set|Marshal|singleton_class|define_singleton_method|define_method|method_missing|ancestors|instance_methods|instance_method|public_methods|methods|undef_method|remove_method|const_get|class_eval|refine|\$PROGRAM_NAME|Delegator|SimpleDelegator|to_str|global_variables|trace_var|Warning)\b/n
    ASKS = %i[is_a? kind_of? instance_of? ===].freeze

    # stdio.rb の定義: [クラスかモジュールの見出し, メソッド名 => 1行にした def] の並び
    def self.library
      @library ||= Prism.parse(File.read(File.join(__dir__, "library_sources", "stdio.rb"), encoding: "UTF-8")).value.statements.body.map do |n|
        ["#{n.is_a?(Prism::ModuleNode) ? "module" : "class"} #{n.constant_path.slice}", n.body.body.to_h { |d| [d.name, d] }]
      end
    end

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| kernel?(n) }
      streams = @nodes.select { |n| stream(n) }
      @own = @nodes.grep(Prism::DefNode).select { |n| (RENAMED + %i[display]).include?(n.name) }
      return if calls.empty? && @own.empty? && streams.all? { |n| simple?(n) }

      @writes = @nodes.of(Prism::GlobalVariableWriteNode, Prism::GlobalVariableTargetNode).select { |n| (n.is_a?(Prism::GlobalVariableWriteNode) || n.is_a?(Prism::GlobalVariableTargetNode)) && NAMES.key?(n.name) }
      raise GiveUp if streams.any? { |n| listed?(n) }

      check(streams)
      @swapped = @writes.map { NAMES[_1.name] }.uniq
      check_ports if @swapped.any?
      calls.each { |n| kernel(n) }
      streams.each { |n| place(n) }
      @own.each { |d| rename(d) }
      @nodes.grep(Prism::CallNode).each { |n| output(n) if RENAMED.include?(n.name) && !@edits[n] }
      @nodes.grep(Prism::CallNode).each { |n| printf(n) if n.name == :printf }
      @writes.each { |n| write(n) }
      prepend_definitions { definitions }
    end

    # 標準出力・標準エラー出力を表すノードなら、書き換えた後の文面
    def stream(n)
      return CONSTANTS[n.name] if n.is_a?(Prism::ConstantReadNode)
      return unless n.is_a?(Prism::GlobalVariableReadNode) && NAMES.key?(n.name)

      swapped = @writes.nil? || @writes.any? { NAMES[_1.name] == NAMES[n.name] }
      swapped ? "$#{PREFIX}#{NAMES[n.name]}" : (NAMES[n.name] == "out" ? OUT : ERR)
    end

    # `[*$stdout]`・`Array($stdout)` は、読めないストリームの to_a を呼んで IOError になる
    def listed?(n)
      up = @parent[n]
      up.is_a?(Prism::SplatNode) || up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && c.name == :Array
    end

    # HelperPass が、オブジェクトを作らずに書き換えられる使い方か
    def simple?(n)
      c = @parent[n]
      return false unless %i[$stdout STDOUT].include?(n.name) && c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && c.block.nil?

      case c.name
      when :puts, :printf then !named?(c.name)
      when :print then !c.arguments.nil? && !named?(:print)
      when :sync= then true
      when :flush, :fsync, :fdatasync then c.arguments.nil? && statement?(c)
      end
    end

    # 値を使わない文か
    def statement?(n)
      up = @parent[n]
      up.is_a?(Prism::StatementsNode) && (!up.body.last.equal?(n) || @parent[up].is_a?(Prism::ProgramNode))
    end

    def named?(name) = @nodes.grep(Prism::DefNode).any? { |n| n.name == name }

    # いつも書き換える呼び出し
    def kernel?(n)
      return false unless n.is_a?(Prism::CallNode)
      return n.receiver.nil? && !n.variable_call? && !named?(n.name) if %i[warn putc].include?(n.name)

      n.name == :display && n.block.nil? && !n.safe_navigation?
    end

    # FilePass が代わりの IO を置いたファイルか。標準出力のオブジェクトも、その IO から作る
    def files? = @files.nil? ? @files = @nodes.of(Prism::ClassNode).any? { |n| n.is_a?(Prism::ClassNode) && n.name == :FileData__sr } && @nodes.of(Prism::DefNode).any? { |n| n.is_a?(Prism::DefNode) && n.name == :"#{PREFIX}standard" } : @files

    # 代わりの IO を置いた後の、はじめの文
    def first_statement
      return super unless files?

      all = @root.statements.body
      # 開き直しにも FilePass が印を付けるので、FilePass が置いた中で最後の、名前に `__sr` の付くクラスの後にする
      last = all.rindex { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name.end_with?("__sr") && placed?(c) }
      all[last + 1] || raise(GiveUp)
    end

    # 前の段が置いた代わりのクラスの中か
    def placed?(n)
      @placed ||= @root.statements.body.select { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && (c.name.end_with?("__sr") || c.body&.body&.first.then { |d| d.is_a?(Prism::DefNode) && d.name == :"#{PREFIX}library" }) }
                          .flat_map { |c| [c, *descendants(c)] }.to_h { [_1, true] }.compare_by_identity
      @placed.key?(n)
    end

    def check(streams)
      raise GiveUp if code.match?(HIDDEN)
      raise GiveUp if @nodes.any? do |n|
        next if files? && (placed?(n) || (n.is_a?(Prism::ConstantReadNode) && n.name == :IO))

        case n
        when Prism::ClassNode, Prism::ModuleNode then %w[IO Kernel Object File].include?(n.constant_path.slice) || (n.is_a?(Prism::ClassNode) && %w[IO File BasicObject].include?(n.superclass&.slice))
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode then CONSTANTS.key?(n.name) || n.name == :IO
        when Prism::ConstantPathNode then n.slice.match?(/\A(?:IO::|(?:Object)?::(?:STD|IO))/)
        when Prism::ConstantReadNode then n.name == :IO && !asked?(n)
        when Prism::AliasGlobalVariableNode then true
        when Prism::GlobalVariableOperatorWriteNode, Prism::GlobalVariableOrWriteNode, Prism::GlobalVariableAndWriteNode then NAMES.key?(n.name)
        when Prism::CallNode then (streams.any? && COPIES.include?(n.name) && !literal?(n.receiver)) || process?(n)
        when Prism::SymbolNode then (streams.any? || @own.any?) && (RENAMED + COPIES + @own.map(&:name)).include?(n.unescaped.to_sym) && !kernel_method?(n)
        when Prism::StringNode then @own.map { _1.name.to_s }.include?(n.unescaped) && code.match?(/\b(?:__send__|send|public_send|method|to_sym|intern)\b/n)
        when Prism::XStringNode, Prism::InterpolatedXStringNode then true
        when Prism::DefinedNode then descendants(n).any? { |x| stream(x) }
        end
      end
    end

    # 代わりのクラスのオブジェクトを知らない、別のプロセスやライブラリを使うか
    def process?(n)
      return %w[socket io/console pty open3].include?(n.arguments&.arguments&.first.then { |a| a.is_a?(Prism::StringNode) && a.unescaped }) if n.name == :require

      %i[fork spawn system exec popen].include?(n.name) && !named?(n.name)
    end

    def literal?(r) = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::HashNode, Prism::IntegerNode, Prism::SymbolNode, Prism::NilNode].any? { r.is_a?(_1) }

    # `method(:puts)`
    def kernel_method?(n)
      c = @parent[@parent[n]]
      c.is_a?(Prism::CallNode) && c.receiver.nil? && c.name == :method && @own.empty? && @nodes.grep(Prism::GlobalVariableWriteNode).none? { |w| NAMES.key?(w.name) }
    end

    # `IO` を、クラスを調べる相手として書いているか
    def asked?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::WhenNode)
      return true if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[=== == name].include?(up.name)

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && (ASKS + %i[==]).include?(c.name)
    end

    # `$stdout` などを差し替えるファイルで、どのクラスが `write` などを持つか
    def check_ports
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.receiver.nil? && (n.name == :pp || (n.name == :abort && @swapped.include?("err"))) }
      raise GiveUp if @nodes.grep(Prism::SymbolNode).any? { |n| PORT.include?(n.unescaped.to_sym) && attribute?(n) }

      defs = @nodes.grep(Prism::DefNode).select { |n| PORT.include?(n.name) }
      raise GiveUp if defs.any? && code.match?(/\b(?:private|protected)\b/n)

      writers = @nodes.grep(Prism::DefNode).select { |n| n.name == :write }
      @narrow, wide = writers.partition { |d| one_parameter?(d) }
      # 印は `write` と同じところに置く。クラスの名前で見分けると、そのクラスを書いた行より前の出力で NameError になる
      raise GiveUp unless @narrow.all? { |d| @parent[d].is_a?(Prism::StatementsNode) }

      @narrow.each { |d| @edits[d] = -> { "def #{PREFIX}narrow = nil; #{render(d.location.start_offset, d.location.end_offset, d.compact_child_nodes)}" } }
      # CRuby は、`-w` のように警告を全部出すときだけ、引数を1つしか受け取らない `write` について `$stderr` に警告を出す
      raise GiveUp if @narrow.any? && (@swapped.include?("err") && code.match?(/\$VERBOSE|\$-[wWv]|\bWarning\b/n) || (wide.any? && writers.any? { |d| owner(d).is_a?(Prism::ClassNode) && owner(d).superclass }))
    end

    def attribute?(n)
      c = @parent[@parent[n]]
      c.is_a?(Prism::CallNode) && %i[attr_reader attr_accessor alias_method def_delegator def_delegators new].include?(c.name)
    end

    # CRuby は、`write` の arity が 1 のときだけ、本文と改行を別々の呼び出しで渡す
    def one_parameter?(d)
      ps = d.parameters
      return false if ps.nil?
      raise GiveUp if ps.keywords.any? || ps.keyword_rest

      ps.requireds.size == 1 && ps.optionals.empty? && ps.posts.empty? && ps.rest.nil?
    end

    # d をメソッドに持つクラス・モジュール・Struct のクラスのノード
    def owner(d)
      raise GiveUp if d.receiver

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::DefNode, Prism::SingletonClassNode)
      c = @parent[@parent[c]] if c.is_a?(Prism::BlockNode)
      raise GiveUp unless c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode) || c.is_a?(Prism::ConstantWriteNode)

      c
    end

    def owner_name(c) = c.is_a?(Prism::ConstantWriteNode) ? c.name.to_s : c.constant_path.slice

    def owners(name)
      @nodes.grep(Prism::DefNode).select { |n| n.name == name }.map { |d| owner_name(owner(d)) }.uniq
    end

    def is_any(var, names) = names.map { |c| "#{var}.is_a?(#{c})" }.join(" || ")

    # --- 書き換え ---

    def target(which) = @swapped.include?(which) ? "$#{PREFIX}#{which}" : (which == "out" ? OUT : ERR)

    # 引数を配列にした文面
    def list(n)
      as = n.arguments&.arguments.to_a
      raise GiveUp if n.block || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || as.any? { |a| descendants(a).any? { heredoc?(_1) } }

      "[#{as.map { |a| text(a) }.join(", ")}]"
    end

    def kernel(n)
      case n.name
      when :warn then warning(n)
      when :putc
        raise GiveUp unless n.arguments&.arguments&.size == 1 && !n.arguments.arguments[0].is_a?(Prism::SplatNode)

        @edits[n] = -> { "Port__sr.putc_to(#{target("out")}, #{text(n.arguments.arguments[0])})" }
      when :display then display(n)
      end
    end

    # --- `def puts` と `x.puts` ---

    def rename(d)
      raise GiveUp if d.receiver || descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }

      owner(d)
      @edits[d] = -> { "def #{PREFIX}#{d.name}#{render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes)}" }
    end

    def output(n)
      # 代わりの IO は、差し替える前の標準出力に書く
      return if n.receiver.nil? && files? && placed?(n)

      own = @own.any? { _1.name == n.name }
      if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
        if own && self_owns?(n) then @edits[n] = -> { "#{PREFIX}#{n.name}#{render(n.message_loc.end_offset, n.location.end_offset, n.compact_child_nodes - [n.receiver].compact)}" }
        elsif n.receiver then raise GiveUp
        elsif @swapped.include?("out")
          @edits[n] = -> { "Port__sr.#{n.name}_to($#{PREFIX}out, #{list(n)})" }
        end
      elsif n.safe_navigation? || (n.receiver.is_a?(Prism::ConstantReadNode) && !stream(n.receiver)) then raise GiveUp
      else @edits[n] = -> { "Port__sr.#{n.name}_on(#{text(n.receiver)}, #{list(n)})" }
      end
    end

    # `io.printf(f, x)` は、`format(f, x)` を `print` する
    def printf(n)
      return if n.receiver.nil? && !@swapped.include?("out")
      raise GiveUp if named?(:printf) || n.arguments.nil? || n.safe_navigation? || (n.receiver.is_a?(Prism::ConstantReadNode) && !stream(n.receiver)) || n.receiver.is_a?(Prism::SelfNode)
      raise GiveUp if n.receiver.nil? && !n.arguments.arguments.first.is_a?(Prism::StringNode)

      @edits[n] = -> { "Port__sr.#{n.receiver ? "printf_on(#{text(n.receiver)}" : "print_to($#{PREFIX}out"}, [format(#{list(n)[1..-2]})])" }
    end

    # レシーバなしの呼び出しの self が、同じ名前のメソッドを自分で持つか。決まらなければ書き換えない
    def self_owns?(n)
      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode)
      return false unless d.is_a?(Prism::DefNode)
      return false if d.receiver.is_a?(Prism::SelfNode)
      raise GiveUp if d.receiver

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::SingletonClassNode)
      raise GiveUp if c.nil? && called_from?(d.name) { |x| enclosing(x, Prism::ClassNode, Prism::ModuleNode) }
      return false if c.nil?
      return true if @own.any? { |o| o.name == n.name && owner_name(owner(o)) == owner_name(owner(d)) }

      name = owner_name(owner(d))
      raise GiveUp if !c.is_a?(Prism::ClassNode) || c.superclass || descendants(c).any? { |x| x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[include prepend].include?(x.name) }
      raise GiveUp if @nodes.grep(Prism::ClassNode).any? { |k| k.superclass&.slice == name }

      false
    end

    # `warn` のキーワード引数は、標準エラー出力の文面だけを変えるもの。はじめから出さない種類なら、引数を文字列にもしない
    def warning(n)
      last = n.arguments&.arguments&.last
      unless last.is_a?(Prism::KeywordHashNode)
        @edits[n] = -> { "Port__sr.caution(#{target("err")}, #{list(n)})" }
        return
      end
      raise GiveUp if @swapped.include?("err")

      quiet = last.elements.map do |e|
        k, v = e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) ? [e.key.unescaped, e.value] : raise(GiveUp)
        next false if k == "uplevel" && v.is_a?(Prism::IntegerNode) && !v.value.negative?
        raise GiveUp unless k == "category" && v.is_a?(Prism::SymbolNode) && %w[deprecated performance experimental].include?(v.unescaped)

        v.unescaped != "experimental"
      end
      as = n.arguments.arguments[0...-1]
      raise GiveUp if as.any? { |a| descendants(a).any? { heredoc?(_1) } }

      values = -> { "[#{as.map { |a| text(a) }.join(", ")}]" }
      @edits[n] = quiet.any? ? -> { "(#{values.call}; nil)" } : -> { "Port__sr.caution(#{ERR}, #{values.call})" }
    end

    # `x.display`。このファイルのクラスが自分で定義していれば、それを呼ぶ
    def display(n)
      as = n.arguments&.arguments.to_a
      raise GiveUp if as.size > 1 || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
      # `attr_reader :display` は `def __sr_display = @display`
      readers = @nodes.of(Prism::SymbolNode, Prism::StringNode).select { |x| (x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode)) && x.unescaped == "display" }.map { |x| reader(x) || raise(GiveUp) }
      readers.each { |r| @edits[r] = -> { "def #{PREFIX}display = @display" } }

      port = -> { as.empty? ? target("out") : text(as[0]) }
      own = readers.any? || @own.any? { _1.name == :display }
      mine = -> { "#{PREFIX}display#{"(#{text(as[0])})" if as.any?}" }
      if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
        raise GiveUp if readers.any?

        @edits[n] = own && self_owns?(n) ? mine : -> { "Port__sr.show(self, #{port.call})" }
      elsif own
        @edits[n] = lambda {
          t = temp
          "(#{t} = (#{text(n.receiver)}); #{t}.respond_to?(:#{PREFIX}display) ? #{t}.#{mine.call} : Port__sr.show(#{t}, #{port.call}))"
        }
      else @edits[n] = -> { "Port__sr.show(#{text(n.receiver)}, #{port.call})" }
      end
    end

    # `attr_reader :display` の呼び出し
    def reader(x)
      c = @parent[@parent[x]]
      c.is_a?(Prism::CallNode) && c.name == :attr_reader && c.receiver.nil? && c.arguments.arguments.size == 1 ? c : nil
    end

    def place(n)
      c = @parent[n]
      # 差し替えないファイルの `$stdout.puts(x)` は、オブジェクトを通さずに `puts(x)` にする
      if stream(n) == OUT && c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && %i[puts print].include?(c.name) && simple?(n) && !@own.any? { _1.name == c.name } && c.arguments&.arguments.to_a.none?(Prism::SplatNode)
        @edits[c] = -> { "#{c.name}#{render(c.message_loc.end_offset, c.location.end_offset, c.compact_child_nodes - [n])}" }
      else
        @edits[n] = -> { stream(n) }
      end
    end

    def write(n)
      name = "$#{PREFIX}#{NAMES[n.name]}"
      if n.is_a?(Prism::GlobalVariableTargetNode)
        m = @parent[n]
        v = m.is_a?(Prism::MultiWriteNode) && m.rest.nil? && m.value.is_a?(Prism::ArrayNode) && m.value.elements.none?(Prism::SplatNode) ? m.value.elements[m.lefts.index { _1.equal?(n) } || -1] : nil
        raise GiveUp if v.nil?

        if writable?(v) then @edits[n] = -> { name }
        else
          raise GiveUp unless m.value.elements.all? { |x| variable?(x) || stream(x) } && m.lefts.all? { |x| x.is_a?(Prism::GlobalVariableTargetNode) || x.is_a?(Prism::LocalVariableTargetNode) || x.is_a?(Prism::InstanceVariableTargetNode) }

          @checked = true
          @edits[m] = -> { in_turn(m) }
        end
      elsif writable?(n.value) then @edits[n] = -> { "#{name} = #{text(n.value)}" }
      else @edits[n] = -> { "#{name} = Port__sr.check((#{text(n.value)}), \"#{n.name == :$stderr ? "$stderr" : "$stdout"}\")" }
      end
    end

    # 複数代入を1つずつの代入にする。`write` を持たない値で止まるとき、左にあるものはもう代入されている
    def in_turn(m)
      t = temp
      sets = m.lefts.each_with_index.map do |x, i|
        next "#{x.slice} = #{t}[#{i}]" unless x.is_a?(Prism::GlobalVariableTargetNode) && NAMES.key?(x.name)

        "$#{PREFIX}#{NAMES[x.name]} = Port__sr.check(#{t}[#{i}], \"#{x.name == :$stderr ? "$stderr" : "$stdout"}\")"
      end
      "(#{t} = #{inner(m.value)}; #{sets.join("; ")}; #{t})"
    end

    def variable?(n) = n.is_a?(Prism::LocalVariableReadNode) || n.is_a?(Prism::InstanceVariableReadNode)

    # 文面から、`write` を持つとわかる値か
    def writable?(v)
      return true if stream(v)

      v.is_a?(Prism::CallNode) && v.name == :new && v.block.nil? && v.receiver.is_a?(Prism::ConstantReadNode) && v.receiver.name == :StringIO
    end

    # `$stdout` を差し替えるファイルの、レシーバなしの `p`
    def redirect
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :p && !n.variable_call? && !(files? && placed?(n))
        raise GiveUp if named?(:p)

        @edits[n] = -> { "Port__sr.p_to($#{PREFIX}out, #{list(n)})" }
      end
    end

    def prepend_definitions(&)
      redirect if @swapped.include?("out")
      super
    end

    # --- 定義 ---

    # 文面に出てくる、呼び出しうる名前
    def mentioned
      @mentioned ||= @nodes.flat_map { |n|
        case n
        when Prism::CallNode then n.receiver ? [n.name] : []
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then [n.read_name, n.write_name]
        when Prism::CallTargetNode then [n.name]
        when Prism::SymbolNode, Prism::StringNode then n.unescaped.valid_encoding? && n.unescaped.match?(/\A[a-zA-Z_]\w*[?!=]?\z/) ? [n.unescaped.to_sym, :"#{n.unescaped}="] : []
        else []
        end
      }.uniq
    end

    def definitions
      io, port, collector = StreamPass.library
      asked = port[1].keys.select { |m| used_helper?(m) }
      kept = closure(port[1], asked)
      mine = closure(io[1], mentioned - [:==] + %i[__sr_library initialize inspect write] + (compares? ? [:==] : []) + kept.flat_map { |m| calls(port[1][m]) }.reject { _1 == :== })
      kept = closure(port[1], kept + mine.flat_map { |m| calls(io[1][m]) })
      stubs = (MISSING & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"IO##{m}\")" }
      out = files? ? [] : [["#{io[0]}; ", mine.map { |m| LibraryPass.one_line(io[1][m].slice) } + stubs]]
      out << ["#{collector[0]}; ", collector[1].values.map { |d| LibraryPass.one_line(d.slice) }] if kept.include?(:caution)
      out << ["#{port[0]}; ", kept.map { |m| LibraryPass.one_line(fill(port[1][m].slice)) }] if kept.any?
      make = files? ? "#{PREFIX}standard" : "new"
      vars = "#{OUT} = IO.#{make}(true); #{ERR} = IO.#{make}(false); #{@swapped.map { |w| "$#{PREFIX}#{w} = #{w == "out" ? OUT : ERR}; " }.join}"
      "#{out.map { |h, ds| "#{h}#{ds.join("; ")}; end; " }.join}#{vars}"
    end

    def used_helper?(m)
      case m
      when /\A(\w+)_on\z/ then @edits.keys.any? { |n| n.is_a?(Prism::CallNode) && n.receiver && n.name == $1.to_sym }
      when :check then @checked || @writes.any? { |w| w.is_a?(Prism::GlobalVariableWriteNode) && !writable?(w.value) }
      when :caution then @edits.keys.any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :warn }
      when :show then @edits.keys.any? { |n| n.is_a?(Prism::CallNode) && n.name == :display }
      when /\A(\w+)_to\z/ then @edits.keys.any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && (n.name == $1.to_sym || (n.name == :printf && $1 == "print")) }
      end
    end

    # このファイルが、値どうしを `==` で比べうるか
    def compares? = !(mentioned & (%i[== != include? member? index find_index rindex delete count uniq - & |] + ASKS)).empty? || @nodes.any?(Prism::WhenNode)

    def calls(d) = d.body ? descendants(d).grep(Prism::CallNode).map(&:name) : []

    # names と、そこから呼ぶもの。定義の順に並べる
    def closure(defs, names)
      keep = names & defs.keys
      keep.each { |m| keep.concat((calls(defs[m]) & defs.keys) - keep) }
      defs.keys & keep
    end

    def fill(text)
      io = code.include?("StringIO") ? %w[IO StringIO] : %w[IO]
      # 自分で定義するクラスがなければ、その行は要らない
      text = text.gsub(/^ *return .*__SR_(PUTS|PRINT)__\n/) { owners($1.downcase.to_sym).empty? ? "" : $& }
      text.gsub("__SR_ONE__") { @narrow.to_a.empty? ? "" : "return [o.write(s), o.write(t)] if o.respond_to?(:#{PREFIX}narrow)" }
          .gsub("__SR_STREAM__") { is_any("o", io) }
          .gsub("__SR_WRITER__") { "#{is_any("o", io)} || o.respond_to?(:write)" }
          .gsub(/__SR_(PUTS|PRINT)__/) { "#{"!o.is_a?(StringIO) && " if io.size > 1}o.respond_to?(:#{PREFIX}#{$1.downcase})" }
          .gsub("__SR_GIVEN__") { io.size > 1 ? 'o.is_a?(StringIO) ? "#{x}" : x' : "x" }
          .gsub("__SR_LAST_LINE__") { code.match?(/\b(?:gets|readline|readlines)\b|\$_\b|-[nlp]\b/n) ? "__sr_out_of_model(\"print without arguments\")" : "return nil" }
          .gsub("__SR_PUTC__") { is_any("o", io) + (named?(:putc) || code.include?(":putc") ? " || o.respond_to?(:putc)" : "") }
    end
  end

  # 差し替えていない `$/`・`$,`・`$;` は、いつも `"\n"`・nil・nil
  class SeparatorPass < Pass
    VALUES = { :$/ => '"\n"', :$, => "nil", :$; => "nil" }.freeze
    # 受け手にして呼んでも、リテラルの文字列と違いが出ないもの
    ASKS = %i[inspect == != === nil? size length bytesize is_a? to_s class].freeze

    private

    def plan
      reads = @nodes.grep(Prism::GlobalVariableReadNode).select { |n| VALUES.key?(n.name) }
      return if reads.empty? || code.match?(/\$-[0aFln]\b|English/n) || @src.match?(/\A#!.*\s-\w*[0aFln]/n)
      return if @nodes.any? { |n| n.is_a?(Prism::AliasGlobalVariableNode) || (n.class.name.match?(/GlobalVariable\w*(?:Write|Target)/) && VALUES.key?(n.name)) }

      reads.each do |n|
        up = @parent[n]
        next if up.is_a?(Prism::EmbeddedVariableNode) || (up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !ASKS.include?(up.name))

        @edits[n] = -> { VALUES.fetch(n.name) }
      end
    end
  end
end
