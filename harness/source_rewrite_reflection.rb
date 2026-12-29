# frozen_string_literal: true

require "prism"

# 名前を実行時に決めて、定数・インスタンス変数・メソッドの有無を調べる書き方（docs/decisions/2026-12-24-array-pack.md）。
module SourceRewrite
  # 名前の一覧にあるかを調べる式。後の段は、文面に `Set` や `binding` があるかを見て書き換えをやめるので、一覧の名前は逆さに書く
  module Listed
    def self.text(names, value) = "\" #{names.join(" ").reverse} \".include?(\" \#{#{value}.reverse} \")"
  end

  # ブロックのない `xs.inject(op)`・`xs.reduce(first, op)` を、関数の呼び出しにする。そのままで読めるファイルにも使う（`SourceRewrite.fill`）
  class FoldPass < Pass
    include Prelude

    OPERATORS = %w[+ - * / % ** & | ^ << >>].freeze

    private

    def plan
      own = @nodes.grep(Prism::DefNode).map { _1.name.to_s }
      # このファイルが定義したメソッドの名前がリテラルなら、そのままで読める
      folds = @nodes.grep(Prism::CallNode).select { |n| fold?(n) && !((a = n.arguments.arguments.last).is_a?(Prism::SymbolNode) && own.include?(a.unescaped)) }
      return if folds.empty? || helpers_redefined? || code.match?(/\b(?:BasicObject|undef|undef_method|remove_method|to_str)\b/n) || @nodes.grep(Prism::DefNode).any? { |n| %i[inject reduce each_entry].include?(n.name) }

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
      # nil の NoMethodError は、名前がわかるところで起こす
      nothing = "raise(NoMethodError, \"undefined method '#{n.name}' for nil\")" if code.include?("NoMethodError")
      return "#{PREFIX}fold#{as.size}(#{text(n.receiver)}, #{as.join(", ")})" unless nothing

      ts = Array.new(as.size + 1) { temp }
      "(#{ts.zip([text(n.receiver), *as]).map { |t, a| "#{t} = #{a}" }.join("; ")}; #{ts[0]}.nil? ? #{nothing} : #{PREFIX}fold#{as.size}(#{ts.join(", ")}))"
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

  # `o.instance_variable_get(n)`・`instance_variable_set(n, v)`・`instance_variable_defined?(n)` を、いちばん上のクラスに足したメソッドの呼び出しにする
  class ReflectionPass < Pass
    include Prelude

    ACCESS = { instance_variable_get: 1, instance_variable_set: 2, instance_variable_defined?: 1 }.freeze
    IVAR = /\A@[A-Za-z_][A-Za-z0-9_]*\z/
    # 変数の名前にできる文字列。ASCII でない文字は、どれも使える
    NAME = '\A@[^\x00-@\[-^`{-\x7f][^\x00-\/:-@\[-^`{-\x7f]*\z'

    private

    def plan
      return if helpers_redefined? || code.match?(/\bBasicObject\b/n)

      asked = ivars
      prepend_definitions { name_text + (asked.any? && @spaces.any? ? holder_text(asked[0]) : "") + asked.map { |m| held_text(m) }.join } if asked
    end

    # --- インスタンス変数 ---

    # 受け手がクラスそのものか、このファイルのクラスのオブジェクトか
    def holder_text(name)
      own = "o.respond_to?(:#{PREFIX}#{name})"
      own = "(o.class == Class && [#{@classes.map { _1.to_s.inspect }.join(", ")}].include?(o.to_s)) || #{own}" if @classes.any?
      "def #{PREFIX}holder(o) = #{own}; "
    end

    # 変数の名前にできない値なら、CRuby と同じ例外を起こす。組み込みの値には、だれも変数を入れていない（入れるところで対象外になる）
    def name_text
      "def #{PREFIX}ivar_name(n); raise(TypeError, \"\#{n.inspect} is not a symbol nor a string\") if n.nil? || true == n || false == n || n.is_a?(Integer) || n.is_a?(Float) || n.is_a?(Array) || n.is_a?(Hash); " \
        "#{not_a_name} unless n.is_a?(Symbol) || n.is_a?(String); " \
        "raise(NameError, \"'\#{n}' is not allowed as an instance variable name\") unless n.to_s.match?(/#{NAME}/); end; "
    end

    # to_str は ConvertPass がもう呼んでいる。ConvertPass がやめたファイルには、名前が残る
    def not_a_name = code.match?(/\bdef (?:\w+\.)?to_str\b|:to_str\b|\balias to_str\b|\bmethod_missing\b/n) ? "#{PREFIX}out_of_model(\"an instance variable name that is not a Symbol or a String\")" : "raise(TypeError, \"\#{n.inspect} is not a symbol nor a string\")"

    # 変数を入れると FrozenError になる値と、入れられる値
    FROZEN = %w[Integer Float Symbol Range NilClass TrueClass FalseClass Rational Complex].freeze
    LOOSE = %w[String Array Hash].freeze

    # 受け手のクラスが文面からわからない呼び出しを受ける関数
    def held_text(m)
      stop = "#{PREFIX}out_of_model(\"#{m} of a value that is not an object of a class in this file\")"
      kinds = ->(ks) { ks.map { |k| "o.is_a?(#{k})" }.join(" || ") }
      set = m == :instance_variable_set
      table = ValueIvarPass.table?(code)
      rest = if extended_core? || (!set && ivars_on_values?) || (table && !bodies_known?) then "#{stop}; "
             elsif set
               shown = FROZEN.reverse.reduce("\"\"") { |out, k| "o.is_a?(#{k}) ? \"#{k}\" : #{out}" }
               data = "o.is_a?(Data) ? raise(FrozenError, \"can't modify frozen \#{o.class.name}: \#{o.inspect}\") : " if bodies_known?
               put = table ? "#{ValueIvarPass.kind("o")} ? (o.frozen? ? raise(FrozenError, \"can't modify frozen \#{o.class.name}: \#{o.inspect}\") : #{ValueIvarPass::SLOT}_put(o, n, x)) : #{stop}" : stop
               "#{PREFIX}ivar_name(n); k = #{shown}; k == \"\" ? (#{data}#{put}) : raise(FrozenError, \"can't modify frozen \#{k}: \#{o.inspect}\"); "
             elsif table
               "#{stop} unless #{ValueIvarPass.kind("o")} || #{kinds.(FROZEN + %w[Data])}; #{PREFIX}ivar_name(n); row = #{ValueIvarPass::SLOT}(o); #{m == :instance_variable_get ? "row.nil? ? nil : row[n.to_sym]" : "!row.nil? && row.key?(n.to_sym)"}; "
             else "#{stop} unless #{kinds.(FROZEN + (bodies_known? ? LOOSE + %w[Struct Data] : LOOSE))}; #{PREFIX}ivar_name(n); #{m == :instance_variable_get ? "nil" : "false"}; "
             end
      own = "return o.#{PREFIX}#{m}(n#{", x" if set}) if #{PREFIX}holder(o); " if @spaces.any?
      "def #{PREFIX}held_#{m}(o, n#{", x" if set}); #{own}#{rest}end; "
    end

    # Struct・Data で作ったクラスの中で、足した関数を通らずにインスタンス変数を読み書きするところがないか
    def bodies_known?
      !@nodes.grep(Prism::ClassNode).any? { |c| !top_root?(c) && descendants(c).any? { |n| n.class.name.include?("InstanceVariable") } } &&
        !@nodes.grep(Prism::CallNode).any? { |n| %i[new define].include?(n.name) && n.block && n.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data].include?(n.receiver.name) && descendants(n.block).any? { |x| x.class.name.include?("InstanceVariable") } }
    end

    def ivars
      calls = @nodes.grep(Prism::CallNode).select { |n| ACCESS.key?(n.name) }
      # 足す関数は、受け手に respond_to? を尋ねる
      return if calls.empty? || @nodes.grep(Prism::DefNode).any? { |n| ACCESS.key?(n.name) || n.name == :respond_to? } || code.match?(/:instance_variable|\b(?:remove_instance_variable|instance_methods|public_methods|methods|define_method|class_eval|Marshal|method_added)\b/n)

      # 足す関数が起こす NameError は、名前を持たない
      return if calls.any? && @nodes.grep(Prism::CallNode).any? { |n| %i[name receiver].include?(n.name) && n.arguments.nil? && (n.receiver.is_a?(Prism::GlobalVariableReadNode) || n.receiver.is_a?(Prism::LocalVariableReadNode) && @nodes.grep(Prism::RescueNode).any? { |r| r.reference.respond_to?(:name) && r.reference.name == n.receiver.name }) }

      of_class = calls.select { |n| class_access?(n) }
      calls = calls.select { |n| access?(n) }
      names = @nodes.grep(Prism::ClassNode).map(&:name)
      # 本体のある例外クラスのインスタンス変数は、中身のクラス（ErrorPass）が持つ
      roots = @nodes.grep(Prism::ClassNode).select { |c| root?(c) && !names.include?(:"#{c.name}#{PREFIX}error") }.uniq(&:name)
      return if calls.empty? && of_class.empty?

      @names = @nodes.filter_map { |n|
        case n
        when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableTargetNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableOperatorWriteNode then n.name.to_s
        when Prism::SymbolNode, Prism::StringNode
          s = n.unescaped
          s.valid_encoding? && s.match?(IVAR) && !s.start_with?("@#{PREFIX}") ? s : (accessor?(n) ? "@#{s}" : nil)
        end
      }.uniq.concat(computed_names).uniq
      # いちばん外側で値を入れた変数は main のもの
      calls.each { |n| @edits[n] = -> { access(n) } }
      of_class.each { |n| @edits[n] = -> { access(n, of_class: true) } }
      used = calls.map(&:name).uniq
      single = of_class.map(&:name).uniq
      @held = calls.reject { |n| own_self?(n) }.map(&:name).uniq
      held = @held.any?
      # クラスを値にしていれば、受け手がクラスそのもののこともある
      single |= used if held && (code.match?(/\.class\b|\b(?:inherited|included|extended)\b/n) || @nodes.grep(Prism::ConstantReadNode).any? { |n| passed?(n) && @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| own_space?(c) && c.name == n.name } })
      # クラスに足した関数は、`singleton_methods` の答えと、`M.method(:f)` の例外の文面に見える
      return @edits.clear && nil if single.any? && code.match?(/\bsingleton_methods\b|\.method\b/n)

      @spaces = spaces = single.empty? ? roots : (roots + @nodes.grep(Prism::ModuleNode).select { |m| own_space?(m) }).uniq(&:name)
      mark_writes if single.include?(:instance_variable_defined?)
      spaces.each { |c| add(c, c.is_a?(Prism::ClassNode) ? used : [], single) }
      @classes = single.empty? ? [] : spaces.grep(Prism::ClassNode).flat_map { |c| [c.name, *@nodes.grep(Prism::ClassNode).select { |x| own_space?(x) && top_root?(x) && above?(x, c) }.map(&:name)] }.uniq
      # 受け手のないもののクラスは、足したメソッドが答える
      @held.uniq
    end

    def reopened? = @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && CORE_NAMES.include?(n.name) }

    def mark(v) = "@#{PREFIX}has_#{v.delete_prefix("@")}"

    # クラス自身の変数に値を入れた後に、印を置く。右辺が例外で終われば、値は入らない。`||=` などの形や、文でないところの代入があれば、印を使わない
    def mark_writes
      writes = @nodes.select { |n| n.class.name.match?(/::InstanceVariable\w*(?:Write|Target)Node\z/) && class_level?(n) }
      attrs = @nodes.grep(Prism::CallNode).any? { |n| %i[attr_writer attr_accessor].include?(n.name) && enclosing(n, Prism::SingletonClassNode) }
      return if attrs || code.match?(/\binstance_(?:exec|eval)\b/n) || writes.any? { |n| !n.is_a?(Prism::InstanceVariableWriteNode) || heredocs_in?(n) }

      @marked = true
      writes.each do |n|
        plain = @parent[n].is_a?(Prism::StatementsNode) && [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { @parent[@parent[n]].is_a?(_1) }
        @edits[n] = -> { plain ? inner(n) + "; #{mark(n.name.to_s)} = true".b : "(".b + inner(n) + "; #{mark(n.name.to_s)} = true; #{n.name})".b }
      end
    end

    def class_level?(n)
      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      !d.is_a?(Prism::DefNode) || !d.receiver.nil? || @parent[@parent[d]].is_a?(Prism::SingletonClassNode) || enclosing(d, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ModuleNode)
    end

    # 定数を、値として渡すところか
    def passed?(n)
      up = @parent[n]
      up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      up.is_a?(Prism::CallNode) ? !up.receiver.equal?(n) && !%i[include extend is_a? kind_of? instance_of? raise].include?(up.name) : up.is_a?(Prism::ArrayNode) || up.is_a?(Prism::StatementsNode) || up.class.name.match?(/WriteNode\z/)
    end

    def above?(x, c)
      seen = []
      while x && !seen.include?(x.name)
        return true if x.name == c.name

        seen << x.name
        x = x.superclass.is_a?(Prism::ConstantReadNode) ? @nodes.grep(Prism::ClassNode).find { |y| y.name == x.superclass.name } : nil
      end
      false
    end

    def accessor?(n)
      up = @parent[@parent[n]]
      up.is_a?(Prism::CallNode) && %i[attr_reader attr_writer attr_accessor].include?(up.name)
    end

    def access?(n)
      as = n.arguments&.arguments || []
      # 前の段（ErrorPass）が足した、例外に隠して持たせる変数は、意味論がそのまま読む
      return false if (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)) && as[0].unescaped.start_with?("@#{PREFIX}")
      return false unless shape?(n)
      return !n.receiver.is_a?(Prism::ConstantReadNode) && !n.receiver.is_a?(Prism::ConstantPathNode) if n.receiver && !n.receiver.is_a?(Prism::SelfNode)

      # ブロックは、別のオブジェクトを self にして動くかもしれない
      return true if !own_self?(n)

      d = enclosing(n, Prism::DefNode)
      return false if d.nil? || !d.receiver.nil?

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode)
      # モジュールのメソッドは、クラスやモジュール自身に extend したときにも動く
      c.is_a?(Prism::ClassNode) ? !CORE_NAMES.include?(c.name) : c.is_a?(Prism::ModuleNode) && !reopened? && !code.match?(/\b(?:extend|extended|included|inherited|singleton_class)\b|class\s*<</n)
    end

    # `"@#{key}"` のような名前になりうる、このファイルに書いてある名前と1桁の数。ほかの名前になれば、対象外で止まる
    def computed_names
      heads = @nodes.of(Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode).filter_map { |n| n.parts[0].unescaped if (n.is_a?(Prism::InterpolatedStringNode) || n.is_a?(Prism::InterpolatedSymbolNode)) && n.parts.size == 2 && n.parts[0].is_a?(Prism::StringNode) && n.parts[0].unescaped.match?(/\A@\w*\z/) }.uniq
      return [] if heads.empty? || @nodes.grep(Prism::CallNode).none? { |n| n.name == :instance_variable_set }

      tails = @nodes.of(Prism::SymbolNode, Prism::StringNode).map(&:unescaped).select { |s| s.valid_encoding? && s.match?(/\A[a-z]\w*\z/) && s.size < 30 }.uniq
      return [] if tails.size > 60

      heads.flat_map { |h| [*tails, *(h == "@" ? [] : "0".."9")].map { |t| "#{h}#{t}" } }.reject { |s| s.start_with?("@#{PREFIX}") }
    end

    # 受け手が、足したメソッドを持つクラスのオブジェクトだと、文面からわかるか
    def own_self?(n)
      return false unless n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      !code.match?(/\binstance_(?:eval|exec)\b/n) || enclosing(n, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode).then { |x| x.nil? || x.is_a?(Prism::DefNode) }
    end

    def shape?(n)
      as = n.arguments&.arguments || []
      as.size == ACCESS[n.name] && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n) && as.none? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) }
    end

    # 受け手が、このファイルのクラスのオブジェクトでなければ対象外にする（組み込みの値も、インスタンス変数を持てる）
    def access(n, of_class: false)
      args = n.arguments.arguments.each_with_index.map { |a, i| i.zero? && a.is_a?(Prism::SymbolNode) ? a.unescaped.inspect : text(a) }.join(", ")
      return "#{n.receiver ? text(n.receiver) : "self"}.#{PREFIX}#{n.name}(#{args})" if of_class
      return "self.#{PREFIX}#{n.name}(#{args})" if own_self?(n)

      "#{PREFIX}held_#{n.name}(#{n.receiver ? text(n.receiver) : "self"}, #{args})"
    end

    # このファイルのクラスかモジュール自身のインスタンス変数を見るところ。受け手は、その定数か、クラスの関数の中の self
    def class_access?(n)
      return false unless shape?(n)
      return @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| own_space?(c) && c.name == n.receiver.name && (c.is_a?(Prism::ModuleNode) || top_root?(c)) } if n.receiver.is_a?(Prism::ConstantReadNode)
      return false unless n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      d = enclosing(n, Prism::DefNode)
      return false unless d && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).equal?(d)

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode)
      single = d.receiver.is_a?(Prism::SelfNode) || (d.receiver.nil? && (s = @parent[@parent[d]]).is_a?(Prism::SingletonClassNode) && s.expression.is_a?(Prism::SelfNode))
      single && own_space?(c) && (c.is_a?(Prism::ModuleNode) || top_root?(c))
    end

    def own_space?(c) = (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && @parent[@parent[c]].is_a?(Prism::ProgramNode)

    # いちばん上のクラスまで、このファイルのトップレベルにあるか
    def top_root?(c)
      seen = []
      until c.nil? || root?(c)
        return false if seen.include?(c.name) || !own_space?(c) || !c.superclass.is_a?(Prism::ConstantReadNode)

        seen << c.name
        c = @nodes.grep(Prism::ClassNode).find { |x| x.name == c.superclass.name }
      end
      !c.nil?
    end

    def root?(c)
      c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && @parent[@parent[c]].is_a?(Prism::ProgramNode) &&
        (c.superclass.nil? || c.superclass.is_a?(Prism::CallNode) || (c.superclass.is_a?(Prism::ConstantReadNode) && (CORE_ERRORS + [:Object]).include?(c.superclass.name)))
    end

    # このファイルに書いてある名前の変数を、名前で選ぶメソッド
    def add(c, used, single)
      at = ((c.superclass if c.is_a?(Prism::ClassNode)) || c.constant_path).location.end_offset
      # このファイルにない名前の変数は、値を入れられていない
      other = lambda do |value|
        "else; #{not_a_name} unless n.is_a?(Symbol) || n.is_a?(String); " \
          "#{PREFIX}out_of_model(\"an instance variable name that is not ASCII\") unless n.to_s.ascii_only?; raise(NameError, \"'\#{n}' is not allowed as an instance variable name\") unless n.to_s.match?(/\\A@[A-Za-z_][A-Za-z0-9_]*\\z/); #{value}; end; end"
      end
      # IvarListPass が、値を入れた順を控えるファイル
      put = descendants(c).any? { |n| n.is_a?(Prism::DefNode) && n.name == :"#{IvarListPass::PUT}" }
      bodies = {
        instance_variable_get: ["(n)", ->(v) { v }, "nil"],
        instance_variable_set: ["(n, x)", ->(v) { "#{v} = x" }, "#{PREFIX}out_of_model(\"an instance variable name that is not in this file\")"],
        instance_variable_defined?: ["(n)", ->(v) { "!defined?(#{v}).nil?" }, "false"]
      }
      # クラス自身の変数の `defined?` は、意味論にない。値を入れるところで、入れた印の変数も置く
      asked = ->(v) { @marked ? "!#{mark(v)}.nil?" : "#{v}.nil? ? #{PREFIX}out_of_model(\"defined? of an instance variable of a class\") : true" }
      stored = ->(v) { "#{mark(v)} = true; #{v} = x" }
      defs = [*used.map { [_1, ""] }, *single.map { [_1, "self."] }].map do |m, me|
        params, value, missing = bodies[m]
        value = ->(v) { "#{v} = #{IvarListPass::PUT}(:#{v}, x)" } if put && me.empty? && m == :instance_variable_set
        value = asked if !me.empty? && m == :instance_variable_defined?
        value = stored if !me.empty? && m == :instance_variable_set && @marked
        "def #{me}#{PREFIX}#{m}#{params}; case n.is_a?(Symbol) || n.is_a?(String) ? n.to_sym : nil; #{@names.map { |v| "when :#{v} then #{value.(v)}; " }.join}#{other.(missing)}"
      end
      @edits[c] = lambda do
        render(c.location.start_offset, at, c.compact_child_nodes) + "; #{defs.join("; ")};".b + render(at, c.location.end_offset, c.compact_child_nodes)
      end
    end
  end
end
