# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # システムコールの例外 `Errno::ENOENT` などと、その親の SystemCallError（docs/decisions/2026-12-25-program-files.md）。
  # 使っている名前だけを、空の例外クラスの定義にし、文と番号は使う所で補う。番号と文は Linux のもの。
  #
  #   raise Errno::ENOENT, "a"     raise Errno::ENOENT, __sr_errno_text("No such file or directory", "a")
  #   e.errno                      __sr_errno(e)
  class ErrnoPass < Pass
    include Prelude

    ERRORS = {
      EPERM: [1, "Operation not permitted"], ENOENT: [2, "No such file or directory"], EINTR: [4, "Interrupted system call"], EIO: [5, "Input/output error"],
      EBADF: [9, "Bad file descriptor"], ECHILD: [10, "No child processes"], EAGAIN: [11, "Resource temporarily unavailable"], ENOMEM: [12, "Cannot allocate memory"],
      EACCES: [13, "Permission denied"], EEXIST: [17, "File exists"], ENOTDIR: [20, "Not a directory"], EISDIR: [21, "Is a directory"], EINVAL: [22, "Invalid argument"],
      ENOSPC: [28, "No space left on device"], ESPIPE: [29, "Illegal seek"], EPIPE: [32, "Broken pipe"], EDOM: [33, "Numerical argument out of domain"],
      ERANGE: [34, "Numerical result out of range"], ENOTEMPTY: [39, "Directory not empty"], ECONNRESET: [104, "Connection reset by peer"],
      EDESTADDRREQ: [89, "Destination address required"], ENOPROTOOPT: [92, "Protocol not available"], EADDRINUSE: [98, "Address already in use"],
      EADDRNOTAVAIL: [99, "Cannot assign requested address"], EISCONN: [106, "Transport endpoint is already connected"], ENOTCONN: [107, "Transport endpoint is not connected"],
      ETIMEDOUT: [110, "Connection timed out"], ECONNREFUSED: [111, "Connection refused"]
    }.freeze
    # 例外の番号やクラスの一覧を見る形、クラスを作り変える形
    HIDDEN = /\b(?:const_get|constants|const_defined\?|ancestors|superclass|subclasses|ObjectSpace|Marshal|exception(?!:)|allocate|instance_methods?|singleton_class|define_method|class_eval|module_eval)\b/n
    # 本物の例外を起こしうるもの。ファイルとパイプは、FilePass が代わりのクラスにしたときだけ読む
    REAL = /\b(?:File|Dir|IO|\w*Socket|TCPServer|UNIXServer|Addrinfo|Process|spawn|system|exec|fork|popen|open|trap|Etc|Pathname|FileUtils|Tempfile)\b|`/n
    # ProcessPass が置いた Process と Signal の表。例外を起こさない
    PLACED = /\bmodule Process; def self\.#{PREFIX}library\b|\bProcess::Tms\b|"IO" => 29/n
    ASKS = %i[is_a? kind_of? instance_of? == !=].freeze

    private

    def plan
      reads = @nodes.grep(Prism::ConstantReadNode).select { |n| %i[Errno SystemCallError].include?(n.name) }
      own = own_constants
      reads = reads.reject { |n| own_module?(n) || own_constant?(n, own) }
      return if reads.empty?
      raise GiveUp if code.match?(HIDDEN) || @nodes.of(Prism::DefinedNode).any? { |n| n.slice.match?(/\b(?:Errno|SystemCallError|errno)\b/) }
      raise GiveUp if code.match?(/\brespond_to\?/n) && code.match?(/:errno\b/n)
      raise GiveUp if !code.include?("class FileData__sr") && (code.gsub(PLACED, "").scan(REAL).uniq.any? { |w| !only_scope?(w) } || code.match?(/\.reopen\b/n))

      @carried = reads.any? { |n| n.name == :Errno && @parent[n].is_a?(Prism::ConstantPathNode) && carried?(@parent[n]) }
      reads.each { |n| n.name == :Errno ? number(n) : parent_class(n) }
      used = ERRORS.keys & reads.filter_map { |n| @parent[n].name if n.name == :Errno }
      asked = @nodes.grep(Prism::CallNode).select { |n| n.name == :errno && n.receiver }
      raise GiveUp if asked.any? { |n| n.safe_navigation? || n.arguments || n.block }

      asked.each { |n| @edits[n] = -> { "#{PREFIX}errno(#{text(n.receiver)})" } }
      prepend_definitions { definitions(used, asked.any?) }
    end

    # REAL の語 w を、モジュールの名前と `w::X` の w にだけ使っているか。定数を読むだけなら、システムコールの例外は起きない
    # （`Process::CLOCK_…` は数なので、メソッドを呼んでも起きない）
    def only_scope?(w)
      return false unless w.match?(/\A[A-Z]/)

      name = w.to_sym
      @nodes.all? do |n|
        next n.unescaped != w if n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)
        next true unless n.respond_to?(:name) && n.name == name && !n.is_a?(Prism::ModuleNode) && !n.is_a?(Prism::ClassNode)
        next false unless n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)

        up = @parent[n]
        next n.equal?(up.constant_path) if up.is_a?(Prism::ModuleNode) || up.is_a?(Prism::ClassNode)

        up.is_a?(Prism::ConstantPathNode) && n.equal?(up.parent) && (up.name.start_with?("CLOCK_") || !(@parent[up].is_a?(Prism::CallNode) && up.equal?(@parent[up].receiver)))
      end
    end

    # トップレベルで開いた `module Errno` に、このファイルが足した定数の名前
    def own_constants
      @root.statements.body.select { |m| m.is_a?(Prism::ModuleNode) && m.constant_path.is_a?(Prism::ConstantReadNode) && m.name == :Errno }.flat_map do |m|
        next [] if m.body.nil?
        raise GiveUp unless m.body.is_a?(Prism::StatementsNode) && m.body.body.all? { |s| s.is_a?(Prism::ConstantWriteNode) && constant?(s.value) && !Errno.const_defined?(s.name) }

        m.body.body.map(&:name)
      end
    end

    # 足した定数だけを、別の名前のモジュールに移す
    def own_constant?(n, own)
      up = @parent[n]
      return false unless up.is_a?(Prism::ModuleNode) && @parent[@parent[up]].is_a?(Prism::ProgramNode) || (up.is_a?(Prism::ConstantPathNode) && up.parent.equal?(n) && own.include?(up.name))

      @edits[n] = -> { "Errno#{PREFIX}own" }
      true
    end

    # ほかのモジュールの中に書いた、自分の `module Errno` の名前。その中からは組み込みの Errno が見えないので、`Errno` を読まないこと
    def own_module?(n)
      m = @parent[n]
      return false unless m.is_a?(Prism::ModuleNode) && m.constant_path.equal?(n) && (host = enclosing(m, Prism::ClassNode, Prism::ModuleNode))

      descendants(host).none? { |x| x.is_a?(Prism::ConstantReadNode) && x.name == :Errno && !x.equal?(n) } && @nodes.grep(Prism::ClassNode).none? { |c| descendants(c).any? { |x| x.is_a?(Prism::ConstantReadNode) && x.name == :Errno && !x.equal?(n) } } or raise GiveUp
    end

    # 値として持ち回る `Errno::X` か（`k = Errno::ENOENT`・`mk(Errno::ENOENT, "f")`・`{ Errno::ENOENT => 1 }`）。どこで new や raise をするかが文面からは
    # わからないので、1つでもあれば、文を補うのは代わりのクラスの initialize にする
    def carried?(path)
      up = @parent[path]
      case up
      when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode, Prism::ArrayNode, Prism::AssocNode then true
      when Prism::ArgumentsNode then (c = @parent[up]).is_a?(Prism::CallNode) && !ASKS.include?(c.name) && !(c.receiver.nil? && %i[p puts raise].include?(c.name))
      else false
      end
    end

    # `Errno::X` は、rescue・比べる相手・raise・new と、値として持ち回るところだけに書いてあるもの
    def number(n)
      path = @parent[n]
      raise GiveUp unless path.is_a?(Prism::ConstantPathNode) && path.parent.equal?(n) && ERRORS.key?(path.name)

      up = @parent[path]
      # `Errno::ENOENT::Errno`
      return @edits[up] = -> { ERRORS[path.name][0].to_s } if up.is_a?(Prism::ConstantPathNode) && up.name == :Errno && path.equal?(up.parent)
      return if carried?(path)
      return if asked?(path)
      return made(up, path, up.arguments&.arguments.to_a) if up.is_a?(Prism::CallNode) && up.receiver.equal?(path) && up.name == :new
      raise GiveUp unless up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && c.receiver.nil?
      return if %i[p puts].include?(c.name)
      raise GiveUp unless c.name == :raise && up.arguments.first.equal?(path)

      made(c, path, up.arguments.drop(1), "#{path.slice}, ")
    end

    # 文を補った raise か new
    def made(call, path, rest, head = "")
      # FilePass の代わりのクラスが、文を自分で作ったもの
      if rest.size == 1 && rest[0].is_a?(Prism::InterpolatedStringNode) && rest[0].slice.match?(/\A"\#\{(?:Files__sr\.)?#{PREFIX}failed\(/)
        raise GiveUp if @carried && head.empty?

        @edits[call] = -> { "raise(#{path.slice}.new(#{text(rest[0])}, :#{PREFIX}made))" } if @carried
        return
      end
      return if @carried

      raise GiveUp if rest.size > 1 || rest.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } } || heredocs_in?(call) || call.block

      words = ERRORS[path.name][1].inspect
      name = head.empty? ? "#{path.slice}.new" : "raise"
      @edits[call] = -> { "#{name}(#{head}#{rest.empty? ? words : "\"\#{#{PREFIX}errno_text(#{words}, #{text(rest[0])})}\""})" }
    end

    def own_errno? = @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::DefNode) && n.name == :errno) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "errno") }

    def parent_class(n) = asked?(n) || raise(GiveUp)

    def asked?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::RescueNode) || up.is_a?(Prism::WhenNode)
      return true if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && (%i[=== == !=].include?(up.name) || (%i[to_s name inspect].include?(up.name) && up.arguments.nil? && up.block.nil?))

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && ASKS.include?(c.name)
    end

    # 2つ目の引数は、本物では関数の名前。FilePass の代わりのクラスが文を自分で作ったときの印にも使う
    def own_text(k)
      return "" unless @carried

      "def initialize(m = nil, at = nil); super(:#{PREFIX}made == at ? m : at.nil? ? #{PREFIX}errno_text(#{ERRORS[k][1].inspect}, m) : #{PREFIX}out_of_model(\"a system call error with the name of a function\")); end; "
    end

    def definitions(used, asked)
      "class SystemCallError < StandardError; end; " \
        "#{"module Errno; def self.#{PREFIX}library = nil; #{used.map { |k| "class #{k} < SystemCallError; #{own_text(k)}end; " }.join}end; " if used.any?}" \
        "def #{PREFIX}errno_text(t, m); return t if m.nil?; #{"#{PREFIX}out_of_model(\"the message of a system call error that is converted\") if !m.is_a?(String) && m.respond_to?(:to_str); " if code.include?("to_str")}" \
        "raise(TypeError, \"no implicit conversion of true into String\") if true == m; raise(TypeError, \"no implicit conversion of false into String\") if false == m; " \
        "raise(TypeError, \"no implicit conversion of \#{m.class} into String\") unless m.is_a?(String); \"\#{t} - \#{m}\"; end; " \
        "#{"def #{PREFIX}errno(e); #{used.map { |k| "return #{ERRORS[k][0]} if e.is_a?(Errno::#{k}); " }.join}#{own_errno? ? "e.errno" : "#{PREFIX}out_of_model(\"errno of this value\")"}; end; " if asked}"
    end
  end
end
