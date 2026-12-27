# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # クラスの木を聞く `C.ancestors`・`C.subclasses`・`C.included_modules`・`C.include?(M)` を、文面から決まる答えにする
  # （docs/decisions/2026-12-27-core-calls.md）。
  #
  #   p C.ancestors.take(3)      p [C, M__sr_v, Object].take(3)
  #   C.ancestors.include?(M)    true
  #   Base.subclasses            [Kid, Other]
  #   k.subclasses               __sr_subclasses(k)
  #
  # 答えは、同じ形のクラスとモジュールを、この Ruby の上に作って調べる。クラスとモジュールの定義と include が、どれも必ず1度だけ
  # 上から順に動く場所にあるファイルだけを読む。
  class ClassTreePass < Pass
    include Prelude

    ASKS = %i[ancestors subclasses included_modules].freeze
    MODULES = %w[Comparable Enumerable Kernel BasicObject].freeze
    # ほかのファイルが Object や String に入れるモジュールのない `require`
    LIBRARIES = %w[set stringio strscan monitor ostruct].freeze
    # 木を変えるか、名前のないクラスを作るか、定数の指すものを変えるもの
    HIDDEN = /\b(?:append_features|prepend_features|refine|using|remove_const|const_set|autoload|instance_eval|class_exec|module_exec|eval|binding|ObjectSpace|BasicObject|inherited|const_missing|load|set_temporary_name|singleton_class)\b/n
    # 式の値が、並びのまま表示されるか、要素の種類によらず答えが決まるもの
    PLAIN = %i[size length count inspect to_s == != join empty? class].freeze
    # 1つの定義: 位置・名前の並び・この Ruby の上のクラスかモジュール
    Made = Struct.new(:path, :real)

    private

    def plan
      asks = @nodes.grep(Prism::CallNode).select { |n| asked?(n) }
      return if asks.empty? || code.match?(HIDDEN) || !requires_known?
      return unless read_tree

      @functions = {}
      asks.each { |n| answer(n) }
      return if @functions.empty?

      prepend_after_tree
    end

    def asked?(n)
      return false if method_names.include?(n.name) || made_by_name?(n.name) || n.block || n.receiver.nil? || n.safe_navigation?
      return n.arguments.nil? if ASKS.include?(n.name) || n.name == :superclass && class_name?(n.receiver)

      # Enumerable を extend したクラスの include? は、要素を探す
      n.name == :include? && class_name?(n.receiver) && !code.match?(/\bextend\b/n) && n.arguments&.arguments&.size == 1 && !n.arguments.arguments[0].is_a?(Prism::SplatNode) && !n.arguments.arguments[0].is_a?(Prism::KeywordHashNode)
    end

    # `define_singleton_method(:superclass) { … }` のように、名前を値で書いて定義しうるか
    def made_by_name?(name)
      @name_makers = code.match?(/\b(?:define_method|define_singleton_method|alias_method|alias|attr_\w+)\b/n) if @name_makers.nil?
      @name_makers && @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { _1.unescaped == name.to_s }
    end

    # 配列やモジュールの値が組み込みのクラスから受け継ぐ name を、このファイルが定義し直すか
    def core_redefined?(*names)
      @core_opened = @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| %w[Array Enumerable Module Class Object Kernel].include?(c.constant_path.slice.delete_prefix("::")) } if @core_opened.nil?
      names.any? { |n| (method_names.include?(n) || made_by_name?(n)) && (@core_opened || @nodes.grep(Prism::DefNode).any? { |d| d.name == n && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? }) }
    end

    def class_name?(r) = r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)

    def requires_known?
      @nodes.grep(Prism::CallNode).select { |n| %i[require require_relative].include?(n.name) }
            .all? { |n| n.name == :require && (a = n.arguments&.arguments&.first).is_a?(Prism::StringNode) && LIBRARIES.include?(a.unescaped) }
    end

    # --- 木を作る ---

    # 木を変える文を順に動かし、そのたびに名前と祖先の並びを写す。決められない形があれば false
    def read_tree
      @made = {}
      @steps = [] # [文の終わりの位置, 名前の並び => 祖先の並び]
      @seen = {}.compare_by_identity
      return false unless catch(:unknown) { body(@root.statements, [], nil) || true }

      changing = @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::CallNode).select { |n| changes?(n) }
      # 名前が2つあると、書いた場所によって違うものを指す
      changing.all? { |n| @seen.key?(n) } && @made.keys.map(&:last).tally.all? { |k, c| c == 1 && !CORE_NAMES.include?(k) && !assigned_elsewhere?(k) }
    end

    def changes?(n)
      return true if n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)
      return false unless n.is_a?(Prism::CallNode)
      return n.receiver.nil? || !method_names.include?(n.name) if %i[include prepend].include?(n.name)

      class_maker?(n) || %i[send __send__ public_send].include?(n.name) && n.arguments&.arguments&.first.then { |a| !(a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) || %w[include prepend].include?(a.unescaped) }
    end

    # `Class.new(…)`・`Struct.new(…)` など
    def class_maker?(n) = n.receiver.is_a?(Prism::ConstantReadNode) && (n.name == :new && %i[Class Module Struct].include?(n.receiver.name) || n.name == :define && n.receiver.name == :Data)

    def unknown = throw(:unknown, false)

    def body(statements, at, real)
      return if statements.nil?

      unknown unless statements.is_a?(Prism::StatementsNode)
      statements.body.each { |s| statement(s, at, real) }
    end

    def statement(s, at, real)
      case s
      when Prism::ClassNode, Prism::ModuleNode then space(s, at)
      when Prism::ConstantWriteNode
        return unless s.value.is_a?(Prism::CallNode) && class_maker?(s.value)

        @seen[s.value] = true
        x = make(s.value, at)
        add([*at, s.name], x, s.location.end_offset)
        s.value.block&.then { |b| b.is_a?(Prism::BlockNode) ? body(b.body, at, x) : unknown }
      when Prism::CallNode
        return unless %i[include prepend].include?(s.name) && changes?(s)

        target = s.receiver ? find(s.receiver, at) : real
        # トップレベルの `include M` は Object を変える
        unknown if target.nil? || @made.none? { |_, m| m.real.equal?(target) } || s.block
        ms = (s.arguments&.arguments || []).map { |a| find(a, at) }
        unknown if ms.empty? || ms.any? { |m| m.nil? || m.is_a?(Class) }
        @seen[s] = true
        target.send(s.name, *ms)
        snap(s.location.end_offset)
      end
    end

    def space(s, at)
      unknown unless s.constant_path.is_a?(Prism::ConstantReadNode)
      @seen[s] = true
      name = s.constant_path.name
      path = [*at, name]
      if @made.key?(path)
        x = @made[path].real
        unknown unless x.is_a?(Class) == s.is_a?(Prism::ClassNode)
      elsif at.empty? && CORE_NAMES.include?(name)
        # 組み込みのクラスを開き直す。中の include は読まない
        return body(s.body, at, nil)
      elsif s.is_a?(Prism::ModuleNode) then add(path, x = Module.new, s.constant_path.location.end_offset)
      else
        add(path, x = subclass(s.superclass, at), (s.superclass || s.constant_path).location.end_offset)
      end
      body(s.body, path, x)
    end

    def subclass(up, at)
      return Class.new if up.nil?
      if up.is_a?(Prism::CallNode) && class_maker?(up)
        # 名前のない Struct が間に入る
        unknown
      end

      k = find(up, at)
      unknown unless k.is_a?(Class) && k != Class
      Class.new(k)
    rescue TypeError
      unknown
    end

    def make(n, at)
      case n.receiver.name
      when :Struct then Struct.new(:a)
      when :Data then Data.define
      when :Module then Module.new
      else
        as = n.arguments&.arguments || []
        unknown if as.size > 1
        subclass(as[0], at)
      end
    end

    # 式の指すクラスかモジュール。決まらなければ nil
    def find(n, at)
      names = path_of(n) or return
      root = n.is_a?(Prism::ConstantPathNode) && n.location.slice.start_with?("::")
      (root ? 0 : at.size).downto(0) { |i| (m = @made[[*at[0, i], *names]]) && (return m.real) }
      return unless names.size == 1 && CORE_NAMES.include?(names[0]) && !assigned_elsewhere?(names[0]) && Object.const_defined?(names[0])

      Object.const_get(names[0]).then { |k| k if k.is_a?(Module) }
    end

    def path_of(n)
      case n
      when Prism::ConstantReadNode then [n.name]
      when Prism::ConstantPathNode then n.parent ? path_of(n.parent)&.push(n.name) : [n.name]
      end
    end

    # クラスを作る代入のほかで、値を入れる定数
    def assigned_elsewhere?(name)
      @assigned ||= @nodes.reject { |n| n.is_a?(Prism::ConstantWriteNode) && @seen.key?(n.value) }.filter_map do |n|
        case n
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantPathTargetNode then n.name
        when Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode then n.target.name
        end
      end
      @assigned.include?(name)
    end

    def add(path, x, pos)
      unknown if @made.key?(path)
      @made[path] = Made.new(path, x)
      snap(pos)
    end

    def snap(pos) = @steps << [pos, @made.to_h { |path, m| [path, lineage(m.real)] }]

    # この Ruby に読み込んだライブラリが入れたものは除く
    def lineage(k) = k.ancestors.reject { |a| a.name.to_s.match?(/\A(?:JSON|PP)::/) }

    # --- 答える ---

    # n が動くときの木。後で変わるかもしれなければ nil。x の並びだけを見る
    def tree_at(n)
      return if enclosing(n, Prism::PreExecutionNode)

      now = @steps.reverse.find { |pos, _| pos <= n.location.start_offset }&.last || {}
      deferred = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::PostExecutionNode)
      deferred && now != (@steps.last&.last || {}) ? nil : now
    end

    def answer(n)
      tree = tree_at(n) or return
      return include(n, tree) if n.name == :include?

      unless class_name?(n.receiver)
        # 値で決まる受け手。後で木が変わるなら読まない
        return if @steps.last && tree != @steps.last.last

        @functions[n.name] = true
        return @edits[n] = -> { "#{PREFIX}#{n.name}(#{text(n.receiver)})" }
      end
      x = find(n.receiver, scope_path(n)) or return
      return superclass(n, x, tree) if n.name == :superclass

      list = listed(n.name, x, tree) or return

      fold(n, list, tree)
    end

    def superclass(n, x, tree)
      return unless x.is_a?(Class) && @made.all? { |path, m| !m.real.equal?(x) || tree.key?(path) }

      write_one(n, x.superclass) if x.superclass
    end

    def scope_path(n)
      out = []
      out.unshift(n.constant_path.respond_to?(:name) ? n.constant_path.name : nil) while (n = enclosing(n, Prism::ClassNode, Prism::ModuleNode))
      out
    end

    def listed(name, x, tree)
      own = @made.find { |_, m| m.real.equal?(x) }
      return if own && !tree.key?(own[0])

      line = own ? tree[own[0]] : lineage(x)
      case name
      when :ancestors then line
      when :included_modules then line.reject { |a| a.is_a?(Class) || a.equal?(x) }
      when :subclasses
        # 組み込みのクラスには、見えない下のクラスがある
        return if own.nil? || !x.is_a?(Class) || anonymous?

        tree.keys.map { |p| @made[p].real }.select { |k| k.is_a?(Class) && k.superclass.equal?(x) }.reverse
      end
    end

    def anonymous? = code.match?(/\b(?:dup|clone)\b/n) || @nodes.grep(Prism::CallNode).any? { |c| class_maker?(c) && !@seen.key?(c) }

    # 値の文面。値にならないものがあれば nil。plain なら、モジュールだと見えない場所
    def texts(list, plain)
      ts = list.map do |k|
        path = @made.find { |_, m| m.real.equal?(k) }&.first
        name = path ? path.join("::") : k.name
        return if name.nil? || (path.nil? && name.include?("::"))

        module_text(k, path, name, plain) or return
      end
      "[#{ts.join(", ")}]"
    end

    def module_text(k, path, name, plain)
      return "BasicObject#{PREFIX}v" if k.equal?(BasicObject)
      return name if k.is_a?(Class)
      return if path.nil? && !MODULES.include?(name) || path && path.size > 1

      plain ? "#{name}#{PREFIX}v" : name
    end

    # 並びを、使う所に合わせて短くして書く
    def fold(n, list, _tree)
      up = @parent[n]
      if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && up.block.nil? && !up.safe_navigation? && !core_redefined?(up.name)
        as = up.arguments&.arguments || []
        if %i[first take].include?(up.name) && as.size == 1 && as[0].is_a?(Prism::IntegerNode) && as[0].value >= 0
          return write(up, list.first(as[0].value))
        elsif up.name == :first && as.empty? && list.any? then return write_one(up, list.first)
        elsif up.name == :include? && as.size == 1 && class_name?(as[0]) && (k = find(as[0], scope_path(up)))
          own = @made.find { |_, m| m.real.equal?(k) }
          return if own && !defined_before?(own[0], up)

          return @edits[up] = -> { list.any? { _1.equal?(k) }.to_s }
        elsif %i[size length count].include?(up.name) && as.empty? then return @edits[up] = -> { list.size.to_s }
        end
      end
      write(n, list)
    end

    def defined_before?(path, n) = (tree_at(n) || {}).key?(path)

    def write(n, list)
      out = texts(list, plain?(n)) or return
      @edits[n] = -> { out }
    end

    def write_one(n, k)
      out = texts([k], plain?(n)) or return
      @edits[n] = -> { "(#{out[1..-2]})" }
    end

    # その場で表示するか、要素を名前にするだけか
    def plain?(n)
      return false if core_redefined?(:name, :to_s, :inspect)

      up = @parent[n]
      if up.is_a?(Prism::CallNode) && up.receiver.equal?(n)
        return PLAIN.include?(up.name) || up.name == :map && up.block.is_a?(Prism::BlockArgumentNode) && up.block.expression.is_a?(Prism::SymbolNode) && %w[name to_s inspect].include?(up.block.expression.unescaped)
      end

      up = @parent[up] if up.is_a?(Prism::ArrayNode)
      c = @parent[up]
      up.is_a?(Prism::ArgumentsNode) && c.is_a?(Prism::CallNode) && c.receiver.nil? && %i[p puts print].include?(c.name) && !method_names.include?(c.name) && @parent[c].is_a?(Prism::StatementsNode)
    end

    # `C.include?(m)`。ast.rb は、このファイルのクラスとモジュールの名前どうしだけを読む
    def include(n, tree)
      x = find(n.receiver, scope_path(n)) or return
      line = listed(:included_modules, x, tree) or return
      a = n.arguments.arguments[0]
      if class_name?(a) && (m = find(a, scope_path(n)))
        own = @made.find { |_, v| v.real.equal?(m) }
        return if own && !tree.key?(own[0])

        return @edits[n] = -> { m.is_a?(Class) ? "raise(TypeError, \"wrong argument type Class (expected Module)\")" : line.any? { _1.equal?(m) }.to_s }
      end
      out = texts(line, false) or return
      @functions[:includes] = true
      @edits[n] = -> { "#{PREFIX}includes(#{out}, #{text(a)})" }
    end

    # 値を受け取る関数。クラスが全部できた後の、最初の文の前に置く
    def prepend_after_tree
      tree = @steps.last&.last || {}
      classes = tree.keys.map { |p| @made[p].real } + [Object, StandardError, Integer, String, Array, Hash, Symbol, Float]
      prepend_definitions do
        defs = (@functions.keys - [:includes]).map do |f|
          whens = classes.filter_map { |k| (l = listed(f, k, tree)) && (t = texts(l, false)) && "when #{(@made.find { |_, m| m.real.equal?(k) }&.first&.join("::") || k.name).inspect} then #{t}; " }
          "def #{PREFIX}#{f}(k); case #{PREFIX}tree_name(k); #{whens.join}else #{PREFIX}out_of_model(\"#{f} of this value\"); end; end;"
        end
        defs << "def #{PREFIX}tree_name(k); c = k.class.to_s; c == \"Class\" || c == \"Module\" ? k.to_s : \"\"; end;" if defs.any?
        if @functions[:includes]
          defs << "def #{PREFIX}includes(ms, m); c = m.class.to_s; return ms.include?(m) if c == \"Module\"; " \
                  "raise(TypeError, \"wrong argument type \#{m.nil? ? \"nil\" : m == true ? \"true\" : m == false ? \"false\" : c} (expected Module)\"); end;"
        end
        defs.join(" ")
      end
    end
  end
end
