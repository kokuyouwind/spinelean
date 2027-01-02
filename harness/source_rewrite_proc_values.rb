# frozen_string_literal: true

require_relative "source_rewrite_block_delivery"

module SourceRewrite
  # Proc の値に、引数の形で決まることを尋ねる書き方（docs/decisions/2026-12-28-block-delivery.md）。
  #
  #   q = :f.to_proc; q.call(o, 1, k: 2)    o.f(1, k: 2)
  #   def f(&b) = b.lambda?                 def f(&b) = (b.nil? ? raise(NoMethodError, …) : b.lambda?)
  #   Hash.new(&->(x) { x })                raise(TypeError, "default_proc takes two arguments (2 for 1)")
  #   5.method(:+).to_proc.parameters       5.method(:+).parameters
  #
  # 後の段は、Proc を必須の引数だけの形に書き換え、尋ねるところを答えの文面にする。形が変わる前に、いつもはじめに使う。
  class ProcValuePass < Pass
    include Literals

    ASKS = %i[lambda? arity parameters].freeze
    SEEN = /\blambda\?|\barity\b|\bparameters\b|\bHash\s*\.\s*new\s*\(\s*&|\.\s*to_proc\b|:to_proc\b/n
    WHY = "a call of a Proc made from a Symbol with keywords"

    def self.seen?(source) = source.b.match?(SEEN)

    private

    def plan
      @nodes.grep(Prism::CallNode).each do |n|
        next if n.receiver.nil? || n.safe_navigation?

        if n.name == :new && core_hash?(n.receiver) then default_proc(n)
        elsif %i[call yield [] === ()].include?(n.name) then symbol_call(n)
        elsif ASKS.include?(n.name) && n.block.nil? && n.arguments.nil? then n.name == :parameters && method_parameters(n) || missing_block(n)
        end
      end
    end

    # --- Symbol から作った Proc に、キーワード引数を渡す呼び出し ---

    def symbol_call(n)
      as = n.arguments&.arguments.to_a
      return unless as.last.is_a?(Prism::KeywordHashNode) && symbol_procs? && !own_symbol_to_proc? && !changed?(n.name, :call, :to_proc)

      made = resolve(n.receiver)
      if symbol_proc?(made)
        return @edits[n] = -> { stop_text } unless direct?(n, as, made.receiver.unescaped)

        @edits[n] = -> { "(#{text(as[0])}).#{made.receiver.unescaped}(#{as.drop(1).map { text(_1) }.join(", ")})#{" #{text(n.block)}" if n.block}" }
      elsif !(r = bare(n.receiver)).is_a?(Prism::LocalVariableReadNode)
        return if lambda_literal(r) || proc_literal?(r) || r.is_a?(Prism::SelfNode) || class_constant?(r)

        k = temp
        @edits[n.receiver] = -> { k }
        @edits[n] = -> { "(#{k} = (#{inner(n.receiver)}); #{kind_tests("#{k}.is_a?(Proc) && #{k}.lambda? && #{k}.arity == -2")} ? #{stop_text} : #{inner(n)})" }
      else
        @edits[n] = -> { "(#{kind_tests("#{r.name}.is_a?(Proc) && #{r.name}.lambda? && #{r.name}.arity == -2")} ? #{stop_text} : #{inner(n)})" }
      end
    end

    # Symbol#to_proc を、ファイルが定義し直しうるか
    def own_symbol_to_proc? = @src.match?(/\bclass\s+(?:::)?Symbol\b|\bSymbol\s*\.\s*\w|\brefine\b/n)

    # Symbol から Proc を作りうるファイルか
    def symbol_procs?
      @symbol_procs ||= @nodes.grep(Prism::SymbolNode).any? { _1.unescaped == "to_proc" } || @nodes.grep(Prism::CallNode).any? { |c| c.name == :to_proc && !(c.receiver.is_a?(Prism::CallNode) && c.receiver.name == :method) } ? :yes : :no
      @symbol_procs == :yes
    end

    def symbol_proc?(e) = e.is_a?(Prism::CallNode) && e.name == :to_proc && e.receiver.is_a?(Prism::SymbolNode) && e.arguments.nil?

    # クラスか、Struct などの作るクラスを指す定数か（`Point[x: 1]`）
    def class_constant?(r)
      return r.is_a?(Prism::ConstantPathNode) unless r.is_a?(Prism::ConstantReadNode)

      @nodes.grep(Prism::ConstantWriteNode).none? { |w| w.name == r.name && !(w.value.is_a?(Prism::CallNode) && %i[new define].include?(w.value.name)) }
    end

    # Proc は、public なメソッドだけを呼ぶ
    def direct?(n, as, name)
      as.size > 1 && !as[0].is_a?(Prism::SplatNode) && name.match?(/\A[a-z_]\w*[?!]?\z/) && !n.block.is_a?(Prism::BlockArgumentNode) && !heredocs_in?(n) && !@src.match?(/\b(?:private|protected|refine)\b/n) &&
        !Object.private_method_defined?(name)
    end

    # --- nil かもしれない `&b` に尋ねる ---

    def missing_block(n)
      r = bare(n.receiver)
      return unless r.is_a?(Prism::LocalVariableReadNode) && (d = enclosing(n, Prism::DefNode)) && d.parameters&.block&.name == r.name && bindings(r).size == 1 && !always_given?(d)

      return @edits[n] = -> { stop_text } if changed?(:nil?) || own_raise?

      @edits[n] = -> { "(#{r.name}.nil? ? raise(NoMethodError, \"undefined method '#{n.name}' for nil\") : #{inner(n)})" }
    end

    # ファイルの中の d の名前の呼び出しが、どれもブロックを渡すか、nil かを先に調べているか
    def always_given?(d)
      name = d.parameters.block.name
      return true if descendants(d).any? { |x| (x.is_a?(Prism::IfNode) || x.is_a?(Prism::UnlessNode) || x.is_a?(Prism::AndNode) || x.is_a?(Prism::OrNode)) && [x.respond_to?(:predicate) ? x.predicate : x.left].any? { |t| descendants(t).any? { |y| y.is_a?(Prism::LocalVariableReadNode) && y.name == name || y.is_a?(Prism::CallNode) && y.name == :block_given? } } }

      calls = @nodes.grep(Prism::CallNode).select { |c| c.name == (d.name == :initialize ? :new : d.name) }
      calls.all? { |c| c.block.is_a?(Prism::BlockNode) || c.block.is_a?(Prism::BlockArgumentNode) && (lambda_literal(c.block.expression) || c.block.expression.is_a?(Prism::SymbolNode) || proc_literal?(c.block.expression)) }
    end

    def proc_literal?(e) = (e = bare(e)).is_a?(Prism::CallNode) && e.name == :proc && e.receiver.nil? && e.block.is_a?(Prism::BlockNode)

    # --- Hash.new(&f) ---

    def core_hash?(r) = r.is_a?(Prism::ConstantReadNode) && r.name == :Hash

    # ファイルが定義した new が、ここの Hash.new を置き換えうるか。ほかのクラスの new は、Hash という名前がほかのクラスを指しうるときだけ数える
    def own_hash_new?
      @nodes.grep(Prism::DefNode).any? { |d| d.name == :new && (!elsewhere?(d) || names_a_class?(:Hash) || @nodes.grep(Prism::ClassNode).any? { _1.name == :Hash }) }
    end

    def elsewhere?(d)
      own = d.receiver.is_a?(Prism::SelfNode)
      return false unless own || d.receiver.nil?

      body = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      if !own && body.is_a?(Prism::SingletonClassNode) && body.expression.is_a?(Prism::SelfNode)
        own = true
        body = enclosing(body, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      end
      # モジュールの new は、Hash に混ぜられる
      return own && body.is_a?(Prism::ModuleNode) unless body.is_a?(Prism::ClassNode) && (c = body.constant_path).is_a?(Prism::ConstantReadNode)

      !%i[Hash Object BasicObject Class Module].include?(c.name) && !names_a_class?(c.name)
    end

    def default_proc(n)
      return unless n.block.is_a?(Prism::BlockArgumentNode) && (e = n.block.expression) && n.arguments.nil? && !own_hash_new?

      if (l = lambda_literal(e))
        return unless (f = shape(l.parameters)) && l.parameters.then { |q| !q.is_a?(Prism::BlockParametersNode) || q.parameters.nil? || q.parameters.keywords.empty? }

        arity = f[1].positive? || f[2] ? -f[0] - 1 : f[0]
        return @edits[n] = -> { stop_text } if own_raise?

        @edits[n] = -> { "raise(TypeError, \"default_proc takes two arguments (2 for #{arity.negative? ? -arity - 1 : arity})\")" } if arity != 2 && (arity >= 0 || arity < -3)
      elsif (r = bare(e)).is_a?(Prism::LocalVariableReadNode) && @src.match?(/->|\blambda\b|\bmethod\b/n)
        k = r.name
        return @edits[n] = -> { stop_text } if own_raise? || changed?(:lambda?, :arity) || integers_changed? || unaskable?

        @edits[n] = -> { "(#{kind_tests("#{k}.is_a?(Proc)")} && #{k}.lambda? && #{k}.arity != 2 && (#{k}.arity >= 0 || #{k}.arity < -3) ? raise(TypeError, \"default_proc takes two arguments (2 for \#{#{k}.arity < 0 ? -#{k}.arity - 1 : #{k}.arity})\") : #{inner(n)})" }
      end
    end

    # --- Method から作った Proc の parameters ---

    def method_parameters(n)
      return false if n.arguments || changed?(:to_proc, :parameters) || @nodes.grep(Prism::DefNode).any? { _1.name == :method }

      made = resolve(n.receiver)
      return false unless made.is_a?(Prism::CallNode) && made.name == :to_proc && made.arguments.nil? && made.receiver && method_value?(resolve(made.receiver))

      r = bare(made.receiver)
      return false unless made.equal?(bare(n.receiver)) || r.is_a?(Prism::LocalVariableReadNode)

      @edits[n] = -> { "#{text(r)}.parameters" }
      true
    end

    # `x=` は、Struct のメンバーなら、Method の parameters だけに引数の名前がつく
    def method_value?(e)
      e.is_a?(Prism::CallNode) && e.name == :method && e.arguments&.arguments&.size == 1 && (a = e.arguments.arguments[0]).is_a?(Prism::SymbolNode) && !a.unescaped.match?(/\w=\z/)
    end

    # 足した `raise` が自作のものに届きうるか。受け手を書かずに呼ぶので、どのクラスの定義も見る
    def own_raise? = changed?(:raise) || @nodes.grep(Prism::DefNode).any? { _1.name == :raise }

    def stop_text = "#{PREFIX}out_of_model(\"#{WHY}\")"
  end
end
