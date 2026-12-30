# frozen_string_literal: true

require_relative "source_rewrite_added_methods"
require_relative "source_rewrite_core_bases"
require_relative "source_rewrite_libraries"

module SourceRewrite
  # バイトの並びを読み書きする IO::Buffer（docs/decisions/2026-12-25-io-buffer.md）。
  #
  #   b = IO::Buffer.new(8)              class IO; …; class Buffer; …; end; end; b = IO::Buffer.new(8)
  #   b.set_value(:u32, 0, IO::Buffer::PAGE_SIZE)     b.set_value(:u32, 0, 4096)
  #
  # 代わりのクラスは harness/library_sources/io_buffer.rb。使うメソッドだけを入れ、名前は NamespacePass が元に戻して見せる
  class IoBufferPass < Pass
    include AddedMethods
    include Prelude
    include LibraryClass

    SOURCE = File.join(__dir__, "library_sources", "io_buffer.rb")
    CONSTANTS = { EXTERNAL: 1, INTERNAL: 2, MAPPED: 4, SHARED: 8, LOCKED: 32, PRIVATE: 64, READONLY: 128, LITTLE_ENDIAN: 4, BIG_ENDIAN: 8, HOST_ENDIAN: 4, NETWORK_ENDIAN: 8,
                  PAGE_SIZE: 4096, DEFAULT_SIZE: 65536 }.freeze
    ERRORS = %i[LockedError AllocationError AccessError InvalidatedError MaskError].freeze
    COPY = :"#{PREFIX}io_dup"
    MAP = :"#{PREFIX}io_map"
    # 本物にはあり、代わりのクラスにはないもの。呼んだら対象外で止める
    MISSING = %i[read write pread pwrite].freeze
    CLASS_METHODS = %i[new for size_of].freeze
    # クラスの値に、名前や持っているメソッドを聞くもの。代わりのクラスは、文面に名前の出てくるメソッドを全部持つ
    ASKS = %i[=== == != equal? method_defined? public_method_defined? private_method_defined? protected_method_defined? respond_to? name to_s inspect hash object_id is_a? class nil?].freeze
    HIDDEN = /\b(?:ObjectSpace|GC\.(?:stat|count)|instance_variables|instance_variable_get|instance_variable_set|instance_variable_defined\?|Marshal|ancestors|instance_methods?|public_instance_methods?|public_methods|methods|constants|superclass|allocate|const_get|refine|instance_eval|instance_exec|class_eval|class_exec|RUBY_IO_BUFFER_DEFAULT_SIZE)(?!\w)/n
    # String を書き換えるもの。`IO::Buffer.for(s) { … }` のブロックの間は、s に呼ぶと RuntimeError になる
    CHANGES = %i[<< concat append_as_bytes setbyte []= replace clear prepend insert force_encoding freeze encode! unicode_normalize! scrub! squeeze! succ! next! tr! tr_s! delete! sub! gsub! upcase! downcase!
                 capitalize! swapcase! reverse! strip! lstrip! rstrip! chomp! chop! slice! bytesplice delete_prefix! delete_suffix!].freeze

    # [メモリのクラス, ファイルを写したメモリのクラス, { [クラスのメソッドか, 名前] => 文面のノード }]
    def self.library
      @library ||= begin
        memory, file, buffer = Prism.parse(File.read(SOURCE, encoding: "UTF-8")).value.statements.body
        [memory, file, buffer.body.body.grep(Prism::DefNode).to_h { |d| [[!d.receiver.nil?, d.name], d] }]
      end
    end

    private

    def plan
      @paths = @nodes.grep(Prism::ConstantPathNode).select { |n| buffer?(n) }
      return if @paths.empty?
      # 本物の socket は、代わりの IO の中では動かない
      raise GiveUp if code.match?(/\brequire[ (]+["']socket["']/n)

      check
      @paths.each { |n| constant(@parent[n]) if @parent[n].is_a?(Prism::ConstantPathNode) }
      @paths.each { |n| rename_map(@parent[n]) if map?(@parent[n]) }
      @nodes.grep(Prism::CallNode).each { |n| duplicate(n) if %i[dup clone].include?(n.name) }
      keep = kept
      # 代わりのクラスの中の呼び出しに割り込む定義。本物は、中から Ruby のメソッドを呼ばない
      raise GiveUp if (@added || []).any? { |name| calls_inside?(name, keep) }

      prepend_definitions { definitions(keep) }
    end

    # トップレベルに書いた `class IO::Buffer; def f = …; end`。足すか置き換えるのが、ふつうの名前のメソッドだけのもの
    def adds_to_buffer?(n)
      return false unless n.is_a?(Prism::ClassNode) && n.superclass.nil? && buffer?(n.constant_path) && whole_statement?(n)

      ds = body_defs(n)
      return false unless ds.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name.match?(/\A[a-z]\w*[?!]?\z/) && !d.name.match?(AddedMethods::CALLED) && !Object.method_defined?(d.name) && !Object.private_method_defined?(d.name) }
      return false if ds.any? { |d| descendants(d).drop(1).any? { |x| x.is_a?(Prism::DefNode) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || x.class.name.match?(/::(?:InstanceVariable|ClassVariable)/) } }

      (@added ||= []).concat(ds.map(&:name))
      true
    end

    # 代わりのクラスの定義の中で、バッファに呼ぶ名前か。library_sources/io_buffer.rb では、ほかのバッファを入れる変数の名前は b か c
    def calls_inside?(name, keep)
      IoBufferPass.library[2].any? { |k, d| keep[k] && k != [false, name] && descendants(d).any? { |x| x.is_a?(Prism::CallNode) && x.name == name && [nil, "self", "b", "c"].include?(x.receiver&.slice) } }
    end

    def buffer?(n) = n.is_a?(Prism::ConstantPathNode) && n.name == :Buffer && n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == :IO

    # Comparable のメソッドか、`<=>` を呼びうるもの
    def compared? = super || @nodes.grep(Prism::CallNode).any? { |n| ORDERS.include?(n.name) }
    ORDERS = %i[< <= > >= clamp between? sort sort! min max minmax].freeze

    # `x.dup`。x が IO::Buffer なら、中身を写した新しいもの
    def duplicate(n)
      return if literal?(n.receiver)
      raise GiveUp if n.receiver.nil? || n.safe_navigation? || n.arguments || n.block || heredocs_in?(n)

      @copies = true
      t = temp
      @edits[n] = -> { "((#{t} = #{text(n.receiver)}).is_a?(IO::Buffer) ? #{t}.#{COPY} : #{t}.#{n.name})" }
    end

    def map?(c) = c.is_a?(Prism::CallNode) && c.name == :map && buffer?(c.receiver)

    def rename_map(c)
      raise GiveUp if c.block || heredocs_in?(c)

      @edits[c] = -> { "#{text(c.receiver)}.#{MAP}(#{text(c.arguments) if c.arguments})" }
    end

    def constant(up)
      return if ERRORS.include?(up.name)

      v = CONSTANTS.fetch(up.name) { raise GiveUp }
      @edits[up] = -> { v.to_s }
    end

    def check
      raise GiveUp if code.match?(HIDDEN)

      @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::CallNode, Prism::SymbolNode).each do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode
          next if adds_to_buffer?(n)
          raise GiveUp if n.constant_path.slice.match?(/\A(?:::)?(?:(?:IO|Object|Kernel)\b|(?:BasicObject|String|Integer|Float|Array|Comparable|Symbol)\z)/)
          raise GiveUp if n.is_a?(Prism::ClassNode) && n.superclass&.slice&.match?(/\bBuffer\b/)
        when Prism::CallNode
          raise GiveUp if n.name == :freeze && !literal?(n.receiver)
        when Prism::SymbolNode then raise GiveUp if n.unescaped == "freeze"
        end
      end
      @paths.each do |n|
        c = @parent[n]
        next unless c.is_a?(Prism::CallNode) && c.receiver.equal?(n)
        if ASKS.include?(c.name)
          # 代わりのクラスでは、map は違う名前になる
          raise GiveUp if c.name.end_with?("defined?", "respond_to?") && !c.arguments&.arguments.to_a.all? { |a| (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped != "map" }
          next
        end
        raise GiveUp if c.safe_navigation? || !(CLASS_METHODS.include?(c.name) || c.name == :map) || (c.name == :new && c.block)

        shared(c) if c.name == :for && c.block
      end
    end

    def literal?(n)
      return n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 && literal?(n.body.body[0]) if n.is_a?(Prism::ParenthesesNode)
      # `("a" * 3).freeze`
      return %i[+ * %].include?(n.name) && literal?(n.receiver) if n.is_a?(Prism::CallNode)

      [Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::HashNode, Prism::SymbolNode].any? { n.is_a?(_1) }
    end

    # `IO::Buffer.for(s) { … }` の間に、s を書き換えうる呼び出しがないか。ブロックと、そこから呼びうる def・ブロックを見る
    def shared(c)
      raise GiveUp unless c.block.is_a?(Prism::BlockNode)

      inside = descendants(c.block)
      inside += @nodes.grep(Prism::DefNode).flat_map { |d| descendants(d) } if inside.any? { |n| n.is_a?(Prism::CallNode) && @nodes.grep(Prism::DefNode).any? { |d| (d.name == n.name || (n.name == :new && d.name == :initialize)) } }
      inside += @nodes.of(Prism::BlockNode, Prism::LambdaNode).select { |n| n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode) }.flat_map { |b| descendants(b) } if inside.any? { |n| n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && %i[call ()].include?(n.name)) }
      raise GiveUp if inside.any? { |n| (n.is_a?(Prism::CallNode) && %i[send __send__ public_send].include?(n.name)) || (n.is_a?(Prism::SymbolNode) && CHANGES.include?(n.unescaped.to_sym) && called_name?(n)) }
      raise GiveUp if inside.any? { |n| changes?(n) || (n.is_a?(Prism::CallNode) && n.name == :for && buffer?(n.receiver) && n.block) }
    end

    # `s[0] = x`・`$s <<= x`・`s[0], a = xs` のように、String を書き換えうるものか
    def changes?(n)
      case n
      when Prism::CallNode then CHANGES.include?(n.name) && !literal?(n.receiver)
      when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode then true
      else n.respond_to?(:binary_operator) && n.binary_operator == :<<
      end
    end

    # `map(&:upcase!)`・`inject(:<<)`・`m = :clear` のように、メソッドの名前になりうる Symbol か。`p :clear` は違う
    def called_name?(n)
      up = @parent[n]
      !(up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && c.receiver.nil? && %i[p puts print].include?(c.name))
    end

    def own_names = names_written | @nodes.grep(Prism::StringNode).map { |n| n.unescaped.b.to_sym } | %i[initialize __sr_library to_s inspect]

    # 代わりのクラスに入れるメソッド
    def kept
      _, _, defs = IoBufferPass.library
      own = own_names
      called = @paths.filter_map { |n| (c = @parent[n]).is_a?(Prism::CallNode) && c.receiver.equal?(n) ? c.name : nil } & CLASS_METHODS
      queue = defs.keys.select { |k| k[0] ? (called | (own & CLASS_METHODS)).include?(k[1]) : own.include?(k[1]) }
      queue << [true, MAP] if @paths.any? { |n| map?(@parent[n]) }
      queue << [false, COPY] if @copies
      queue << [false, :<=>] if compared?
      keep = queue.to_h { |k| [k, true] }
      while (k = queue.shift)
        descendants(defs[k]).grep(Prism::CallNode).each do |x|
          [[true, x.name], [false, x.name]].each do |t|
            next if keep[t] || !defs.key?(t) || (t[0] && x.receiver && !x.receiver.slice.match?(/\ABuffer\z/)) || (!t[0] && x.receiver&.slice == "Buffer")

            keep[t] = true
            queue << t
          end
        end
      end
      keep
    end

    def definitions(keep)
      memory, file, defs = IoBufferPass.library
      own = own_names
      body = defs.filter_map { |k, d| LibraryPass.one_line(d.slice) if keep[k] }
      body += (MISSING & own).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"IO::Buffer##{m}\")" }
      body.unshift("include Comparable") if compared?
      errors = ERRORS.map { |e| "class #{e} < #{e == :MaskError ? "ArgumentError" : "RuntimeError"}; end" }
      memories = [memory, *(file if keep[[true, MAP]])].map { |m| "#{LibraryPass.one_line(m.slice)}; " }.join
      text = "#{memories}class IO; def #{PREFIX}library = nil; class Buffer; #{[*errors, *body].join("; ")}; end; end; "
      # システムコールの例外の名前が出てこないファイルでは、起きたら対象外で止める（FilePass と同じ）
      text = text.gsub(/raise\(Errno::\w+, "[^"]*"\)/, "#{PREFIX}out_of_model(\"a failure of mmap\")") unless code.match?(/\b(?:Errno|SystemCallError)\b/n)
      text.gsub("$#{PREFIX}buffer_signs", code.match?(/<=>|\b(?:sort|sort_by|min|max|minmax|min_by|max_by)\b/n).to_s)
    end
  end
end
