# frozen_string_literal: true

require_relative "source_rewrite_lacks"
require_relative "source_rewrite_main_ivars"

module SourceRewrite
  # クラスにも上のクラスにもないメソッドの、受け手のない呼び出し（docs/decisions/2026-12-25-bare-calls.md）。
  # harness/ast.rb は、受け手のない呼び出しの行き先を、書いてあるクラスと上のクラスから探す。
  #
  #   class Shape; def show = area; end             def show = self.area
  #   class Square < Shape; def area = 9; end
  #   zork                                          raise(NameError, "undefined local variable or method 'zork' for …")
  #
  # `self.area` は、`area` がないときの例外だけが違う（NameError ではなく NoMethodError）。rescue のあるファイルでは、ないクラスを先に調べる。
  class BareCallPass < LacksPass
    include SelfPlace

    OUTS = [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode].freeze

    private

    def plan
      return if @nodes.grep(Prism::DefNode).any? { |n| %i[class is_a? raise method_missing].include?(n.name) }

      calls = @nodes.grep(Prism::CallNode).select { |n| bare?(n) }
      return if calls.empty?

      calls.reverse_each do |n|
        begin
          bare_call(n)
        rescue GiveUp
          @edits.delete(n)
        end
      end
    end

    # 受け手も、同じ名前の def も組み込みのメソッドもない呼び出しか
    def bare?(n)
      n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name.match?(/\A[a-z_]\w*[?!]?\z/) && !n.name.start_with?(PREFIX) &&
        !Object.private_method_defined?(n.name) && !Object.method_defined?(n.name) && !top_level[n.name] && !enclosing(n, Prism::DefinedNode)
    end

    def top_level = @top_level ||= @nodes.grep(Prism::DefNode).select { |n| n.receiver.nil? && enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? }.to_h { [_1.name, true] }

    def bare_call(n)
      kind, c = context(n)
      return if kind.nil? || (c && known_above?(c, n.name, kind == :single))
      # 開き直した組み込みのクラスの self は、下の組み込みのクラスの値かもしれない（`class Object; def f = chars; end`）
      return if c && CORE_NAMES.include?(c.name) && BUILTIN[n.name]

      if unknown_name?(n) then nowhere(n, kind)
      elsif c && defined_below?(c, n.name, kind == :single) then below(n, kind, c)
      end
    end

    # 呼び出しの self の種類と、書いてあるクラス。`class_eval { }` などの中は nil
    def context(n)
      d = enclosing(n, *OUTS)
      return if blocks(n, d).any? { |b| block_place(b) }
      return [:main, nil] if d.nil?
      return [:single, d] if d.is_a?(Prism::ClassNode) && simple?(d)
      return unless d.is_a?(Prism::DefNode)

      c = enclosing(d, *OUTS)
      return if blocks(d, c).any?
      # トップレベルの def の self は、呼んだところの self
      return (at = place(n)) == :main || at.is_a?(Prism::DefNode) && !tainted[at.name] ? [:main, nil] : nil if c.nil?
      return unless c.is_a?(Prism::ClassNode) && simple?(c) && (d.receiver.nil? || d.receiver.is_a?(Prism::SelfNode))

      [d.receiver ? :single : :instance, c]
    end

    def simple?(c) = c.constant_path.is_a?(Prism::ConstantReadNode) && enclosing(c, *OUTS).nil?

    def blocks(n, out)
      found = []
      while (n = @parent[n]) && !n.equal?(out)
        found << n if n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode)
      end
      found
    end

    # クラス c か上のクラス、入れたモジュールが name を持つか。文面からわからなければ、持つとみなす
    def known_above?(c, name, single)
      seen = []
      k = c.name
      while k && !seen.include?(k)
        seen << k
        cs = @nodes.grep(Prism::ClassNode).select { |x| x.name == k && simple?(x) }
        # 組み込みのクラスは、開き直していても、もとのメソッドを持つ
        if CORE_NAMES.include?(k) || cs.empty?
          return true unless CORE_NAMES.include?(k) && Object.const_defined?(k) && (core = Object.const_get(k)).is_a?(Class)
          return true if single ? core.respond_to?(name, true) : core.method_defined?(name) || core.private_method_defined?(name)
          return cs.any? { |x| own_name?(x, name, single) }
        end
        return true if cs.any? { |x| own_name?(x, name, single) }

        up = cs.filter_map(&:superclass).first
        return single ? Class.method_defined?(name) || Class.private_method_defined?(name) : false if up.nil?
        return true unless up.is_a?(Prism::ConstantReadNode)

        k = up.name
      end
      false
    end

    # クラスの本体 x が name を定義しうるか。わからないものは、定義するとみなす
    def own_name?(x, name, single)
      descendants(x).any? do |n|
        case n
        when Prism::DefNode then n.name == name && (!n.receiver.nil? == single || enclosing(n, Prism::SingletonClassNode))
        when Prism::AliasMethodNode then true if n.new_name.respond_to?(:unescaped) && n.new_name.unescaped == name.to_s
        when Prism::CallNode
          next true if n.receiver.nil? && %i[include prepend extend].include?(n.name) && !(arguments(n).all? { |a| a.is_a?(Prism::ConstantReadNode) && module_lacks?(a.name, name) })

          arguments(n).any? { |a| (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped.delete_suffix("=") == name.to_s } && n.receiver.nil? && !%i[puts p send __send__ public_send respond_to? private public protected].include?(n.name)
        end
      end
    end

    # このファイルのモジュール m か、組み込みのモジュール m が、name を持たないか
    def module_lacks?(m, name)
      ms = @nodes.grep(Prism::ModuleNode).select { |x| x.name == m }
      core = Object.const_get(m) if %i[Comparable Enumerable Kernel].include?(m)
      return !core.nil? && !core.method_defined?(name) if ms.empty?
      # 開き直した組み込みのモジュールは、もとのメソッドも持つ
      return false if core&.method_defined?(name)

      ms.none? { |x| descendants(x).any? { |n| (n.is_a?(Prism::DefNode) && n.name == name) || (n.is_a?(Prism::CallNode) && n.receiver.nil? && (%i[include extend prepend define_method].include?(n.name) || (n.name.start_with?("attr") && arguments(n).any? { |a| a.respond_to?(:unescaped) && a.unescaped == name.to_s }))) } }
    end

    # c を継承するクラスが name を定義するか
    def defined_below?(c, name, single)
      @nodes.grep(Prism::ClassNode).any? { |x| simple?(x) && x.name != c.name && above(x.name).include?(c.name) && own_name?(x, name, single) }
    end

    def above(k)
      out = []
      while k && !out.include?(k)
        out << k
        k = @nodes.grep(Prism::ClassNode).find { |x| x.name == k && x.superclass.is_a?(Prism::ConstantReadNode) }&.superclass&.name
      end
      out
    end

    def rescued? = @rescued ||= code.match?(/\brescue\b|NoMethodError|NameError/n) ? :yes : :no

    # `f` を `self.f` にする。`f` だけの呼び出しは、メソッドがなければ NameError になる
    def below(n, kind, c)
      plain = -> { "self.".b + inner(n) }
      return @edits[n] = plain unless n.variable_call? && rescued? == :yes

      no_details
      read_spaces
      missing = @nodes.grep(Prism::ClassNode).select { |x| above(x.name).include?(c.name) }.map(&:name).uniq.reject { |k| table(k, kind == :single).then { |t| (t.open + t.hidden).include?(n.name.to_s) } }
      return @edits[n] = plain if missing.empty?

      own = kind == :single ? "self.to_s" : "self.class.to_s"
      raise GiveUp if kind == :single && renamed_kind?
      @edits[n] = -> { "([#{missing.map { |k| k.to_s.inspect }.join(", ")}].index(#{own}) ? #{raising(n, kind)} : self.#{n.name})".b }
    end

    def read_spaces
      read_file unless @spaces_read
      @spaces_read = true
    end

    # どこにも定義がない名前か
    def unknown_name?(n)
      return false if code.match?(LacksPass::DYNAMIC) || code.match?(LacksPass::ADDING)

      read_spaces
      name = n.name.to_s
      @file_names ||= (method_names + @nodes.grep(Prism::DefNode).map(&:name)).to_h { [_1.to_s, true] }.merge(@nodes.grep(Prism::SymbolNode).to_h { [_1.unescaped.delete_suffix("="), true] })
      !@file_names[name] && !code.match?(/\brequire\b/n) && !Module.private_method_defined?(name) && !Class.method_defined?(name)
    end

    # どこにもないメソッドの呼び出し。引数を読んでから例外を起こす
    def nowhere(n, kind)
      no_details
      as = arguments(n)
      raise GiveUp if heredocs_in?(n) || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || n.block.is_a?(Prism::BlockArgumentNode)
      raise GiveUp if renamed_kind?

      @counter.undefined&.push([n.location.start_line, n.name.to_s, missing_error(n)])
      @edits[n] = -> { "(#{as.map { |a| "#{text(a)}; " }.join}#{raising(n, kind)})".b }
    end

    def raising(n, kind)
      what = { main: "main", single: "class \#{self}", instance: "an instance of \#{self.class}" }.fetch(kind)
      words = n.variable_call? ? "undefined local variable or method" : "undefined method"
      "raise(#{missing_error(n)}, \"#{words} '#{n.name}' for #{what}\")"
    end

    def missing_error(n) = n.variable_call? ? "NameError" : "NoMethodError"

    # 足した raise の例外は、名前・受け手・引数を持たない
    def no_details
      @details = @nodes.grep(Prism::CallNode).any? { |x| detail?(x) } || CORE_ERRORS.any? { |k| @nodes.any? { |x| space?(x) && x.name == k } } if @details.nil?
      raise GiveUp if @details
    end
  end
end
