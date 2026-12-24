# frozen_string_literal: true

require "prism"

# 名前を実行時に決めて、定数・インスタンス変数・メソッドの有無を調べる書き方（docs/decisions/2026-12-24-array-pack.md）。
module SourceRewrite
  # 名前の一覧にあるかを調べる式。後の段は、文面に `Set` や `binding` があるかを見て書き換えをやめるので、一覧の名前は逆さに書く
  module Listed
    def self.text(names, value) = "\" #{names.join(" ").reverse} \".include?(\" \#{#{value}.reverse} \")"
  end

  # `Object.const_get(name)`・`M.const_get(name)` を、このファイルの定数を名前で選ぶ関数にする。名前がリテラルなら定数を直接書く。
  # NamespacePass が定数の名前を直せるように、その前に置く
  class ConstGetPass < Pass
    include Prelude

    OTHERS = %w[ARGF ARGV DATA ENV NIL TRUE FALSE STDERR STDIN STDOUT TOPLEVEL_BINDING RUBYGEMS_ACTIVATION_MONITOR].freeze

    private

    def plan
      calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :const_get }
      return if calls.empty? || helpers_redefined? || code.match?(/\b(?:const_missing|const_set|remove_const|autoload|private_constant|constants|class_eval|instance_eval|BasicObject)\b|\bdef (?:self\.)?const_get\b|:const_get/n)

      @functions = {}
      calls.each { |n| const_get(n) }
      prepend_definitions { @functions.values.join } unless @functions.empty?
    end

    def const_get(n)
      as = n.arguments&.arguments || []
      return unless [1, 2].include?(as.size) && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n) && as.none? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) }
      return if as[1] && !as[1].is_a?(Prism::TrueNode)

      space = space_of(n)
      return if space.nil?

      own = space == :Object ? {} : members(space)
      # ほかの場所にも同じ名前の定数があれば、どちらが見えるかを決めない
      names = own.merge(members(nil).select { |k, _| written[k].size == 1 }) { |_, a, _| a }
      path = nil
      if as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)
        name = as[0].unescaped.to_sym
        path = names[name] || (name.to_s if !written.key?(name) && (CORE_NAMES.include?(name) || (space == :Object && OTHERS.include?(name.to_s))))
      end
      if path
        @edits[n] = -> { path }
      else
        key = "#{PREFIX}const_get_#{space}"
        @functions[key] ||= function(key, names.reject { |k, _| modules.include?(k) }, space)
        @edits[n] = -> { "#{key}(#{text(as[0])})" }
      end
    end

    # 受け手のクラス・モジュールの名前。書いていなければ、継承されていないクラスの関数の中だけ
    def space_of(n)
      if n.receiver.is_a?(Prism::ConstantReadNode)
        return :Object if n.receiver.name == :Object
        # 親や include したモジュールの定数は、並べない
        c = top_spaces.select { _1.name == n.receiver.name }
        return n.receiver.name if c.size == 1 && plain?(c[0])
      elsif n.receiver.nil? && (d = enclosing(n, Prism::DefNode)) && d.receiver.is_a?(Prism::SelfNode)
        c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
        return c.name if top_spaces.include?(c) && top_spaces.count { _1.name == c.name } == 1 && plain?(c) && !inherited?(c.name)
      end
      nil
    end

    # このファイルで値を入れるか開いた定数。名前 => それを書いた場所（いちばん近いクラス・モジュール）
    def written
      @written ||= @nodes.each_with_object({}) do |n, h|
        name = case n
               when Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantTargetNode then n.name
               when Prism::ConstantPathNode then n.name if [Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, Prism::MultiWriteNode].any? { @parent[n].is_a?(_1) }
               when Prism::ConstantPathTargetNode then n.name
               when Prism::ClassNode, Prism::ModuleNode then n.name
               end
        next if name.nil?

        at = n.is_a?(Prism::ConstantPathNode) ? n : enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode)
        (h[name] ||= []) << (at.is_a?(Prism::ClassNode) || at.is_a?(Prism::ModuleNode) ? at.name : at)
        h[name].uniq!
      end
    end

    def plain?(c) = !(c.is_a?(Prism::ClassNode) && c.superclass) && descendants(c).none? { |x| x.is_a?(Prism::CallNode) && %i[include prepend].include?(x.name) } && !CORE_NAMES.include?(c.name) && !code.match?(/\b#{c.name}\s*\.\s*(?:include|prepend)\b/n) && @nodes.count { |x| (x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode)) && x.name == c.name } == 1

    def top_spaces = @top_spaces ||= @root.statements.body.select { |s| (s.is_a?(Prism::ClassNode) || s.is_a?(Prism::ModuleNode)) && s.constant_path.is_a?(Prism::ConstantReadNode) }

    # このファイルのモジュール（意味論は、モジュールを値に持たない）
    def modules = @modules ||= @nodes.grep(Prism::ModuleNode).filter_map { |m| m.constant_path.name if m.constant_path.is_a?(Prism::ConstantReadNode) }

    # space（nil ならいちばん外側）の本体に書いた定数。名前 => 書き方
    def members(space)
      body = space ? top_spaces.find { _1.name == space }.body : @root.statements
      return {} unless body.is_a?(Prism::StatementsNode)

      body.body.filter_map { |s|
        name = case s
               when Prism::ConstantWriteNode then s.name
               when Prism::ClassNode, Prism::ModuleNode then s.constant_path.is_a?(Prism::ConstantReadNode) ? s.name : nil
               end
        [name, space ? "#{space}::#{name}" : name.to_s] if name && !CORE_NAMES.include?(name)
      }.to_h
    end

    def function(key, names, space)
      known = (CORE_NAMES.map(&:to_s) + OTHERS + modules.map(&:to_s)).reject { names.key?(_1.to_sym) }
      whens = names.map { |k, path| "when :#{k} then #{path}; " }.join
      "def #{key}(n); #{PREFIX}out_of_model(\"const_get with a value other than a Symbol or a String\") unless n.is_a?(Symbol) || n.is_a?(String); s = n.to_s; case n.to_sym; #{whens}else; " \
        "#{PREFIX}out_of_model(\"const_get of a constant that is not in this file\") if !s.match?(/\\A[A-Z][A-Za-z0-9_]*\\z/) || s.start_with?(\"RUBY\") || #{Listed.text(known | (written.keys.map(&:to_s) - names.keys.map(&:to_s)), "s")}; " \
        "raise(NameError, \"uninitialized constant #{"#{space}::" unless space == :Object}\#{s}\"); end; end; ".b
    end
  end

  # ブロックのない `xs.inject(op)`・`xs.reduce(first, op)` を、関数の呼び出しにする。そのままで読めるファイルにも使う（`SourceRewrite.fill`）
  class FoldPass < Pass
    include Prelude

    OPERATORS = %w[+ - * / % ** & | ^ << >>].freeze

    private

    def plan
      own = @nodes.grep(Prism::DefNode).map { _1.name.to_s }
      # このファイルが定義したメソッドの名前がリテラルなら、そのままで読める
      folds = @nodes.select { |n| fold?(n) && !((a = n.arguments.arguments.last).is_a?(Prism::SymbolNode) && own.include?(a.unescaped)) }
      return if folds.empty? || helpers_redefined? || code.match?(/\b(?:BasicObject|undef|undef_method|remove_method|to_str)\b/n) || @nodes.any? { |n| n.is_a?(Prism::DefNode) && %i[inject reduce each_entry].include?(n.name) }

      # リテラルで書いた、ほかのメソッドの名前
      names = folds.filter_map { |n| (a = n.arguments.arguments.last).is_a?(Prism::SymbolNode) && a.unescaped.match?(/\A[a-z_]\w*[?!]?\z/) ? a.unescaped : nil }
      @methods = code.match?(/\bprivate\b|\bprotected\b/n) ? [] : names.uniq.select { |m| BUILTIN.key?(m.to_sym) }
      folds.each { |n| @edits[n] = -> { fold(n) } }
      prepend_definitions { fold_text }
    end

    # `xs.inject(op)`・`xs.reduce(first, op)`
    def fold?(n)
      return false unless n.is_a?(Prism::CallNode) && (n.name == :inject || n.name == :reduce) && n.receiver && !n.safe_navigation? && n.block.nil? && !heredocs_in?(n)

      as = n.arguments&.arguments || []
      [1, 2].include?(as.size) && as.none? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) }
    end

    def fold(n)
      as = n.arguments.arguments.map { text(_1) }
      "#{PREFIX}fold#{as.size}(#{text(n.receiver)}, #{as.join(", ")})"
    end

    def fold_text
      # `a << b` があると、harness/fresh_strings.rb が計算した文字列を全部、書き換えできる String にする
      operators = code.match?(/:<<|["']<<["']/n) ? OPERATORS : OPERATORS - ["<<"]
      whens = operators.map { |o| "when :#{o} then a #{o} b; " }.join + @methods.map { |m| "when :#{m} then a.#{m}(b); " }.join
      "def #{PREFIX}operate(a, op, b); case op.to_sym; #{whens}else; #{PREFIX}out_of_model(\"inject with a method name other than an arithmetic operator\"); end; end; " \
        "def #{PREFIX}operator(xs, op); #{PREFIX}out_of_model(\"inject of these values\") unless xs.is_a?(Array) || xs.is_a?(Hash) || xs.is_a?(Range) || xs.is_a?(Set) || xs.is_a?(Enumerable); raise(TypeError, \"\#{op.inspect} is not a symbol nor a string\") if op.nil? || op.is_a?(Integer) || op.is_a?(Float) || op.is_a?(Array) || op.is_a?(Hash); #{PREFIX}out_of_model(\"inject of these values\") unless op.is_a?(Symbol) || op.is_a?(String); end; " \
        "def #{PREFIX}fold1(xs, op); #{PREFIX}operator(xs, op); first = true; a = nil; xs.each_entry { |x| if first; a = x; first = false; else; a = #{PREFIX}operate(a, op, x); end }; a; end; " \
        "def #{PREFIX}fold2(xs, a, op); #{PREFIX}operator(xs, op); xs.each_entry { |x| a = #{PREFIX}operate(a, op, x) }; a; end; ".b
    end
  end

  # `o.instance_variable_get(n)`・`instance_variable_set(n, v)`・`instance_variable_defined?(n)` を、いちばん上のクラスに足したメソッドの呼び出しに、
  # `o.respond_to?(m, all)` を関数の呼び出しにする
  class ReflectionPass < Pass
    include Prelude

    ACCESS = { instance_variable_get: 1, instance_variable_set: 2, instance_variable_defined?: 1 }.freeze
    IVAR = /\A@[A-Za-z_][A-Za-z0-9_]*\z/

    private

    def plan
      return if helpers_redefined? || code.match?(/\bBasicObject\b/n)

      responds = @nodes.select { |n| respond?(n) }
      # 見えなくしたメソッドは、書き換えの後では区別できない
      responds = [] if code.match?(/\b(?:private|protected|module_function|private_class_method|undef|undef_method|remove_method|define_method|alias|alias_method)\b|\bdef (?:self\.)?respond_to/n) || reopened?
      responds.each { |n| @edits[n] = -> { "#{PREFIX}responds(#{[n.receiver, *n.arguments.arguments].map { text(_1) }.join(", ")})" } }
      ivars
      asked = ivars
      prepend_definitions { "#{responds_text unless responds.empty?}#{holder_text(asked) if asked}" } if asked || !responds.empty?
    end

    # --- respond_to? ---

    def respond?(n)
      return false unless n.is_a?(Prism::CallNode) && n.name == :respond_to? && n.receiver && !n.safe_navigation? && n.block.nil? && !heredocs_in?(n)

      as = n.arguments&.arguments || []
      as.size == 2 && as.none? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) }
    end

    def reopened? = @nodes.any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && CORE_NAMES.include?(n.name) }

    # 組み込みのクラスのどれかが、見えないところに持つメソッド
    HIDDEN = Object.private_instance_methods.grep(/\A[A-Za-z_]\w*[?!]?\z/)
    SOMEWHERE = CORE_NAMES.filter_map { |c| Object.const_get(c) if Object.const_defined?(c) }.grep(Module)
      .flat_map { |c| c.private_instance_methods(false) + c.singleton_class.private_instance_methods(false) }.uniq.grep(/\A[A-Za-z_]\w*[?!]?\z/).sort - HIDDEN

    # all が真なら、private なメソッドも答えに入る
    def responds_text
      hidden = HIDDEN - %i[pp gem gem_original_require]
      own = @nodes.select { |n| n.is_a?(Prism::DefNode) && n.receiver.nil? && enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode).nil? }.map(&:name)
      unsure = %i[pp gem gem_original_require] | own
      "def #{PREFIX}responds(o, m, all); return o.respond_to?(m) unless all; #{PREFIX}out_of_model(\"respond_to? with a name that is not a Symbol or a String\") unless m.is_a?(Symbol) || m.is_a?(String); " \
        "#{PREFIX}out_of_model(\"respond_to?(m, true) of a method that this file defines on Object\") if #{Listed.text(unsure, "m.to_s")}; " \
        "#{Listed.text(hidden, "m.to_s")} || o.respond_to?(m) || (#{PREFIX}out_of_model(\"respond_to?(m, true) of a hidden method of a built-in class\") if #{Listed.text(SOMEWHERE, "m.to_s")}; false); end; ".b
    end

    # --- インスタンス変数 ---

    def holder_text(name)
      "def #{PREFIX}holder(o); #{PREFIX}out_of_model(\"#{name} of a value that is not an object of a class in this file\") unless o.respond_to?(:#{PREFIX}#{name}); o; end; "
    end

    def ivars
      calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && ACCESS.key?(n.name) }
      return if calls.empty? || @nodes.any? { |n| n.is_a?(Prism::DefNode) && ACCESS.key?(n.name) } || code.match?(/:instance_variable|\b(?:remove_instance_variable|instance_methods|public_methods|methods|define_method|class_eval|instance_eval|instance_exec|Marshal|method_added)\b/n)

      calls = calls.select { |n| access?(n) }
      roots = @nodes.grep(Prism::ClassNode).select { |c| root?(c) }.uniq(&:name)
      return if calls.empty? || roots.empty?

      @names = @nodes.filter_map { |n|
        case n
        when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableTargetNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableOperatorWriteNode then n.name.to_s
        when Prism::SymbolNode, Prism::StringNode
          s = n.unescaped
          s.valid_encoding? && s.match?(IVAR) && !s.start_with?("@#{PREFIX}") ? s : (accessor?(n) ? "@#{s}" : nil)
        end
      }.uniq
      # いちばん外側で値を入れた変数は main のもの
      calls.each { |n| @edits[n] = -> { access(n) } }
      used = calls.map(&:name).uniq
      roots.each { |c| add(c, used) }
      used[0] if calls.any? { |n| n.receiver && !n.receiver.is_a?(Prism::SelfNode) }
    end

    def accessor?(n)
      up = @parent[@parent[n]]
      up.is_a?(Prism::CallNode) && %i[attr_reader attr_writer attr_accessor].include?(up.name)
    end

    def access?(n)
      as = n.arguments&.arguments || []
      # 前の段（ErrorPass）が足した、例外に隠して持たせる変数は、意味論がそのまま読む
      return false if (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)) && as[0].unescaped.start_with?("@#{PREFIX}")
      return false unless as.size == ACCESS[n.name] && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n) && as.none? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) }
      return !n.receiver.is_a?(Prism::ConstantReadNode) && !n.receiver.is_a?(Prism::ConstantPathNode) if n.receiver && !n.receiver.is_a?(Prism::SelfNode)

      d = enclosing(n, Prism::DefNode)
      return false if d.nil? || !d.receiver.nil?

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode)
      # モジュールのメソッドは、クラスやモジュール自身に extend したときにも動く
      c.is_a?(Prism::ClassNode) ? !CORE_NAMES.include?(c.name) : c.is_a?(Prism::ModuleNode) && !reopened? && !code.match?(/\b(?:extend|extended|included|inherited|singleton_class)\b|class\s*<</n)
    end

    # 受け手が、このファイルのクラスのオブジェクトでなければ対象外にする（組み込みの値も、インスタンス変数を持てる）
    def access(n)
      args = n.arguments.arguments.each_with_index.map { |a, i| i.zero? && a.is_a?(Prism::SymbolNode) ? a.unescaped.inspect : text(a) }.join(", ")
      return "self.#{PREFIX}#{n.name}(#{args})" if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      "#{PREFIX}holder(#{text(n.receiver)}).#{PREFIX}#{n.name}(#{args})"
    end

    def root?(c)
      c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && @parent[@parent[c]].is_a?(Prism::ProgramNode) &&
        (c.superclass.nil? || c.superclass.is_a?(Prism::CallNode) || (c.superclass.is_a?(Prism::ConstantReadNode) && (CORE_ERRORS + [:Object]).include?(c.superclass.name)))
    end

    # このファイルに書いてある名前の変数を、名前で選ぶメソッド
    def add(c, used)
      at = (c.superclass || c.constant_path).location.end_offset
      # このファイルにない名前の変数は、値を入れられていない
      other = lambda do |value|
        "else; #{PREFIX}out_of_model(\"an instance variable name that is not a Symbol or a String\") unless n.is_a?(Symbol) || n.is_a?(String); " \
          "#{PREFIX}out_of_model(\"an instance variable name that is not ASCII\") unless n.to_s.ascii_only?; raise(NameError, \"'\#{n}' is not allowed as an instance variable name\") unless n.to_s.match?(/\\A@[A-Za-z_][A-Za-z0-9_]*\\z/); #{value}; end; end"
      end
      bodies = {
        instance_variable_get: ["(n)", ->(v) { v }, "nil"],
        instance_variable_set: ["(n, x)", ->(v) { "#{v} = x" }, "#{PREFIX}out_of_model(\"an instance variable name that is not in this file\")"],
        instance_variable_defined?: ["(n)", ->(v) { "!defined?(#{v}).nil?" }, "false"]
      }
      defs = used.map do |m|
        params, value, missing = bodies[m]
        "def #{PREFIX}#{m}#{params}; case n.is_a?(Symbol) || n.is_a?(String) ? n.to_sym : nil; #{@names.map { |v| "when :#{v} then #{value.(v)}; " }.join}#{other.(missing)}"
      end
      @edits[c] = lambda do
        render(c.location.start_offset, at, c.compact_child_nodes) + "; #{defs.join("; ")};".b + render(at, c.location.end_offset, c.compact_child_nodes)
      end
    end
  end
end
