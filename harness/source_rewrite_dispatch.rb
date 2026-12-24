# frozen_string_literal: true

require_relative "source_rewrite_namespaces"

# `Hash.new { |h, k| … }`、`public_send`、`method(:f)` の書き換え（docs/decisions/2026-12-24-helper-methods.md）
module SourceRewrite
  # 最初の文の前に定義を置く書き換えが使う手続き
  module Prelude
    private

    # `require` の並びの後の、最初の文
    def first_statement
      body = @root.statements.body
      body.find { |s| !(s.is_a?(Prism::CallNode) && s.receiver.nil? && s.name == :require) } || body.last
    end

    # block が返す文面を、最初の文の前に置く
    def prepend_definitions(&block)
      at = first_statement
      was = @edits[at]
      @edits[at] = -> { "#{block.call} ".b + (was ? instance_exec(&was) : inner(at)) }
    end
  end

  # `Hash.new { |h, k| … }`。意味論の Hash は、既定値は持つが、既定値を作るブロックは持たない。
  # ブロックを入れた目印のオブジェクトを既定値にし、`h[k]` を、目印が返ったらブロックを呼ぶ `__sr_at(h, k)` にする
  # （docs/decisions/2026-12-24-helper-methods.md）。
  class DefaultProcPass < Pass
    include Prelude
    include OneLine

    MARK = "Default#{PREFIX}proc"
    # 既定値を、`h[k]` のほかの書き方で読むもの
    HIDDEN = /\.\s*(?:dig|default|values_at|to_proc)\b|\bdefault_proc\b|\bMarshal\b|\bObjectSpace\b|%[<{]|:\[\]|"\[\]"|\.\s*\[\]|\bBasicObject\b|\bis_a\?\s*=/n
    INDEXES = [Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode].freeze

    private

    def plan
      news = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Hash && n.block.is_a?(Prism::BlockNode) && options_only?(n) }
      return if news.empty? || helpers_redefined? || code.match?(HIDDEN) || @nodes.any? { |n| hides_default?(n) }

      @closed = news.to_h { |n| [n, closed_text(n)] }.compact.compare_by_identity
      news.each { |n| @edits[n] = -> { "Hash.new(#{PREFIX}default(#{proc_text(n)}))" } }
      @nodes.each { |n| index(n) }
      prepend_definitions do
        "class #{MARK}; attr_accessor :f; end; def #{PREFIX}default(f); d = #{MARK}.new; d.f = f; d; end; " \
          "def #{PREFIX}at(h, k); v = h[k]; v.is_a?(#{MARK}) ? v.f.call(h, k) : v; end;#{@closed.values.map { |name, body| " def #{name}(); #{body}; end;" }.join}"
      end
    end

    def options_only?(n) = (n.arguments&.arguments || []).all? { |a| a.is_a?(Prism::KeywordHashNode) && a.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "capacity" && read_only?(e.value) } }

    def hides_default?(n)
      case n
      when Prism::DefNode then %i[[] is_a? call].include?(n.name) && ((o = owner_class(n)).nil? || CORE_NAMES.include?(o.name))
      # `&h`
      when Prism::BlockArgumentNode then !(n.expression.nil? || n.expression.is_a?(Prism::SymbolNode) || n.expression.is_a?(Prism::LambdaNode) || n.expression.is_a?(Prism::CallNode) || proc_name?(n.expression))
      # `s.gsub(/…/, h)`
      when Prism::CallNode then %i[sub sub! gsub gsub!].include?(n.name) && n.arguments&.arguments&.size == 2 && !string?(n.arguments.arguments[1])
      else false
      end
    end

    def string?(n) = n.is_a?(Prism::StringNode) || n.is_a?(Prism::InterpolatedStringNode)

    # ブロックの引数か、proc を入れた変数
    def proc_name?(n)
      return false unless n.is_a?(Prism::LocalVariableReadNode)

      @nodes.any? { |x| x.is_a?(Prism::BlockParameterNode) && x.name == n.name } &&
        @nodes.none? { |x| x.respond_to?(:name) && x.name == n.name && x.class.name.match?(/LocalVariable(?!Read)/) }
    end

    def proc_text(n) = @closed[n] ? "#{@closed[n][0]}()" : "proc #{text(n.block)}"

    # initialize の中のブロックで、まわりの変数も self も使わないものを、最初の文の前の def が作るようにした [名前, 本体]。
    # 意味論は、initialize の中で作る proc を扱わない
    def closed_text(n)
      return unless enclosing(n, Prism::DefNode)&.name == :initialize && closed?(n.block) && (line = one_line(n.block))

      [temp, "proc #{line}"]
    end

    def closed?(b)
      own = descendants(b).select { |x| x.respond_to?(:name) && x.class.name.match?(/Parameter|LocalVariable(?!Read)/) }.map(&:name)
      descendants(b).none? do |x|
        x.is_a?(Prism::SelfNode) || x.class.name.match?(/InstanceVariable|ClassVariable|Yield|Super|ReturnNode/) || (x.is_a?(Prism::CallNode) && x.receiver.nil?) ||
          (x.is_a?(Prism::LocalVariableReadNode) && !own.include?(x.name)) || index?(x)
      end
    end

    def index?(n) = (n.is_a?(Prism::CallNode) && n.name == :[] && n.opening_loc && !n.safe_navigation? || INDEXES.any? { |k| n.is_a?(k) }) && n.block.nil? && key(n) && maybe_hash?(n.receiver)

    def key(n)
      as = n.arguments&.arguments || []
      as[0] if as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode) && !as[0].is_a?(Prism::ForwardingArgumentsNode)
    end

    def maybe_hash?(r)
      case r
      when nil, Prism::SelfNode, Prism::ArrayNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::IntegerNode, Prism::SymbolNode, Prism::LambdaNode then false
      when Prism::ConstantReadNode then !CORE_NAMES.include?(r.name) && !%i[ENV ARGV].include?(r.name) && @nodes.none? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == r.name }
      else true
      end
    end

    def index(n)
      return unless index?(n)
      return if heredocs_in?(n)
      return @edits[n] = -> { "#{PREFIX}at(#{text(n.receiver)}, #{key_text(n)})" } if n.is_a?(Prism::CallNode)

      @edits[n] = lambda do
        h, k = temp, temp
        now = "#{PREFIX}at(#{h}, #{k})"
        write = "#{h}[#{k}] = "
        value = "(#{text(n.value)})"
        value = value[1..-2] if constant?(n.value)
        body = case n
               when Prism::IndexOperatorWriteNode then "#{write}#{now} #{n.binary_operator} #{value}"
               when Prism::IndexOrWriteNode then "#{now} || (#{write}#{value})"
               else "#{now} && (#{write}#{value})"
               end
        "(#{h} = (#{text(n.receiver)}); #{k} = #{key_text(n)}; #{body})"
      end
    end

    def key_text(n)
      k = key(n)
      constant?(k) || k.is_a?(Prism::LocalVariableReadNode) || k.is_a?(Prism::CallNode) ? text(k) : "(#{text(k)})"
    end
  end

  # 名前で呼ぶ `o.public_send(:f, …)` と `o.method(:f)`。
  class DispatchPass < Pass
    include Prelude

    # send では呼べて public_send では呼べない、どのオブジェクトも持つ private のメソッド
    PRIVATE = (Kernel.private_instance_methods(false) + BasicObject.private_instance_methods(false)).sort.freeze
    # Method の、呼ぶこと以外の使い方
    METHOD_FACTS = /\.\s*(?:arity|owner|receiver|unbind|bind|super_method|parameters|source_location|curry|original_name|lambda\?|hash|eql\?|inspect|frozen\?|class|dup|clone)(?!\w)|\b(?:Method|Proc|define_method|define_singleton_method|instance_method)\b/n
    NAME = /\A[a-z_]\w*[?!]?\z/

    private

    def plan
      defs = @nodes.grep(Prism::DefNode)
      return if defs.any? { |d| %i[public_send send method respond_to? method_missing respond_to_missing?].include?(d.name) } || code.match?(/\b(?:private|protected|undef|undef_method|remove_method|instance_eval|class_eval|instance_exec|BasicObject|alias|alias_method)\b/n)

      tops = defs.select { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? && d.receiver.nil? }.map(&:name)
      @nodes.grep(Prism::CallNode).each do |n|
        next if n.receiver.nil? || n.safe_navigation? || heredocs_in?(n)

        as = n.arguments&.arguments || []
        case n.name
        when :public_send then public_call(n, as)
        when :method then method_object(n, as[0]) if as.size == 1 && n.block.nil?
        end
      end
      return unless @guarded

      # トップレベルの def も Object の private のメソッドになる
      hidden = (PRIVATE + tops).uniq.join(" ")
      prepend_definitions { "def #{PREFIX}public(n); %w[#{hidden}].include?(n.to_s) ? #{PREFIX}out_of_model(\"public_send of a private method\") : n; end;" }
    end

    def literal_name(a) = a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) ? a.unescaped : nil

    def public_call(n, as)
      return if as.empty? || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::ForwardingArgumentsNode)

      name = literal_name(as[0])
      if name.nil?
        @guarded = true
        at, len = n.message_loc.start_offset, n.message_loc.length
        first, was = as[0], @edits[as[0]]
        @edits[first] = -> { "#{PREFIX}public(#{was ? instance_exec(&was) : inner(first)})" }
        @edits[n] = -> { render(n.location.start_offset, at, [n.receiver]) + "send".b + render(at + len, n.location.end_offset, [n.arguments, n.block].compact) }
      elsif name.match?(NAME)
        @edits[n] = lambda do
          args = as.drop(1).map { |a| text(a) }
          block = n.block.is_a?(Prism::BlockArgumentNode) ? (args << text(n.block)) && nil : n.block
          "#{text(n.receiver)}.#{name}(#{args.join(", ")})#{" #{text(block)}" if block}"
        end
      end
    end

    # `o.method(:f).call(…)` は `o.f(…)`。Method の値は、このファイルのクラスのメソッドで、呼ぶだけなら、同じ引数を渡す lambda にする
    def method_object(n, a)
      name = literal_name(a) or return
      return unless name.match?(NAME)

      up = @parent[n]
      return @edits[up] = -> { called_text(n, name, up) } if up.is_a?(Prism::CallNode) && up.name == :call && n.equal?(up.receiver) && !up.safe_navigation? && !heredocs_in?(up)

      ds = @nodes.select { |d| d.is_a?(Prism::DefNode) && d.name == name.to_sym }
      return unless ds.size == 1 && ds[0].receiver.nil? && (c = owner_class(ds[0])) && c.constant_path.is_a?(Prism::ConstantReadNode) && required_only?(ds[0].parameters)
      return if code.match?(METHOD_FACTS) || @nodes.any? { |x| x.is_a?(Prism::CallNode) && %i[p inspect puts].include?(x.name) && x.arguments&.arguments&.include?(n) }
      return if descendants(ds[0]).any? { |x| x.is_a?(Prism::YieldNode) } || code.match?(/\bblock_given\?/n)

      @edits[n] = lambda do
        r = temp
        xs = (ds[0].parameters&.requireds || []).map { temp }
        "(#{r} = (#{text(n.receiver)}); #{r}.is_a?(#{c.name}) || #{missing}; ->(#{xs.join(", ")}) { #{r}.#{name}(#{xs.join(", ")}) })"
      end
    end

    # メソッドがなければ、引数を読む前に NameError になる
    def called_text(n, name, call)
      r = temp
      rest = call.arguments || call.block ? render((call.message_loc || call.call_operator_loc).end_offset, call.location.end_offset, [call.arguments, call.block].compact) : ""
      "(#{r} = (#{text(n.receiver)}); #{r}.respond_to?(:#{name}) || #{missing}; #{r}.#{name}#{rest})"
    end

    def missing = "#{PREFIX}out_of_model(\"Object#method of a name that the object does not have\")"

    def required_only?(ps) = ps.nil? || (ps.optionals.empty? && ps.rest.nil? && ps.posts.empty? && ps.keywords.empty? && ps.keyword_rest.nil? && ps.block.nil? && ps.requireds.all?(Prism::RequiredParameterNode))
  end
end
