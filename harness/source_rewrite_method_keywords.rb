# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_procs"

# キーワード引数で呼ぶ Method の値（docs/decisions/2026-12-25-packed-procs.md）。
module SourceRewrite
  # `method(:f)` を、同じ引数を渡して f を呼ぶ lambda にする。
  #
  #   m = method(:f); m.call(1, k: 2)     m = ->(*a, **k, &b) { f(*a, **k, &b) }; m.call(1, k: 2)
  #
  # MethodPass が作る Method の値は、キーワード引数を受け取れない。この段は、f がこのファイルの1つの def に決まり、値を呼ぶか渡すだけで、
  # Method に固有のこと（owner・arity・== など）を聞かないファイルだけを書き換える。
  class MethodKeywordPass < Pass
    include Prelude
    include Scopes

    CALLS = %i[call () yield [] === to_proc curry >> <<].freeze
    # f がほかの def になるか、self が替わるもの
    HIDDEN = /\b(?:private|protected|undef|undef_method|remove_method|define_method|define_singleton_method|class_eval|module_eval|class_exec|refine|prepend|alias|alias_method|
                  method_missing|binding|eval)\b/nx
    # 値がどこへ行くかわからないときに、ファイルにあってはいけない、Method と Proc で答えの違うもの
    ASKED = /\.\s*(?:name|owner|receiver|unbind|arity|parameters|original_name|class|source_location|super_method|lambda\?|inspect|hash|eql\?|equal\?)(?!\w)|\b(?:is_a\?|kind_of\?|instance_of\?|respond_to\?|Method|Proc)(?!\w)/n

    private

    def plan
      made = @nodes.grep(Prism::CallNode).select { |n| n.name == :method && n.block.nil? && !n.safe_navigation? }
      return if made.empty? || code.match?(HIDDEN) || helpers_redefined?

      @defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      return if @defs.key?(:method)

      given = @nodes.of(Prism::YieldNode, Prism::CallNode).any? { |n| (n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && CALLS.include?(n.name))) && n.arguments&.arguments&.last.is_a?(Prism::KeywordHashNode) }
      found = made.to_h { |n| [n, target(n)] }.compare_by_identity.compact
      return unless given || found.each_value.any? { |d, _| keywords?(d) }

      # キーワードを `m.call(1, k: 2)` の形だけで渡すファイルは、MethodPass が読む
      return if @nodes.of(Prism::YieldNode, Prism::CallNode).none? { |n| (n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && CALLS.include?(n.name))) && (h = n.arguments&.arguments&.last).is_a?(Prism::KeywordHashNode) && !(n.is_a?(Prism::CallNode) && n.name == :call && n.block.nil? && !(n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :to_proc) && h.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) }) }

      found.each { |n, (d, call)| @edits[n] = -> { lambda_text(n, d, call) } if used_plainly?(n) }
      prepend_definitions { @used.values.join(" ") } if @edits.any? && (@used = found.each_value.filter_map { |d, call| [d, maker(d)] if call == :object }.to_h.compare_by_identity).any?
    end

    def keywords?(d) = !d.parameters.nil? && (!d.parameters.keywords.empty? || !d.parameters.keyword_rest.nil?)

    # n の method が返す def と、受け手の書き方（:self・:object）。1つに決まらなければ nil
    def target(n)
      as = n.arguments&.arguments || []
      return unless as.size == 1 && (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)) && as[0].unescaped.match?(/\A[a-z_]\w*[?!]?\z/)

      ds = @defs.fetch(as[0].unescaped.to_sym, [])
      homes = ds.group_by { |d| [home(d), !d.receiver.nil?] }
      return if ds.empty? || homes.any? { |(h, _), same| same.size > 1 || h.is_a?(Prism::SingletonClassNode) || h.is_a?(Prism::BlockNode) } || !ds.all? { |d| plain?(d) }

      r = n.receiver
      if r.nil? || r.is_a?(Prism::SelfNode)
        here = home(n)
        at = enclosing(n, Prism::DefNode)
        own = homes[[here, at ? !at.receiver.nil? : false]]&.first
        # クラスの def は、同じクラスの同じ側のメソッドの中だけ。ブロックの中の self は、替わることがある
        return at && !code.match?(/\binstance_(?:exec|eval)\b/n) ? [own, :self] : nil if here && own
        # トップレベルの def は private なので、どこからでも見える。ほかのクラスにもあれば、上のクラスのものかもしれない
        top = homes[[nil, false]]&.first
        return if top.nil? || BUILTIN[top.name] || (here && ds.size > 1) || (at.nil? && top.location.start_offset > n.location.start_offset)

        return [top, :self]
      end
      d = ds.find { |x| (h = home(x)).is_a?(Prism::ClassNode) && h.constant_path.is_a?(Prism::ConstantReadNode) && x.receiver.nil? && instance_of?(r, h.name) }
      [d, :object] if d && home(d).location.end_offset < n.location.start_offset
    end

    def plain?(d) = unconditional?(d) && !d.parameters&.keyword_rest.is_a?(Prism::ForwardingParameterNode) && (d.receiver.nil? || d.receiver.is_a?(Prism::SelfNode))

    def home(n)
      h = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode)
      h = home(h) if h.is_a?(Prism::BlockNode) && !n.is_a?(Prism::DefNode)
      h
    end

    # r が、いつも `C.new` で作った値か
    def instance_of?(r, name)
      r = unwrap(r)
      return r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && r.receiver.name == name && !@defs.key?(:new) if r.is_a?(Prism::CallNode)
      return false unless r.is_a?(Prism::LocalVariableReadNode)

      ws = variables[scope_of(r)][r.name].grep_v(Prism::LocalVariableReadNode)
      ws.size == 1 && ws[0].is_a?(Prism::LocalVariableWriteNode) && @parent[@parent[ws[0]]].equal?(scope_of(ws[0])) && ws[0].location.start_offset < r.location.start_offset &&
        !ws[0].value.is_a?(Prism::LocalVariableReadNode) && instance_of?(ws[0].value, name)
    end

    # 呼ぶか、組み込みのメソッドに `&` で渡すか、変数に入れてそうするだけか。ほかの行き先があれば、ファイルが Method に固有のことを
    # 聞いていないこと。引数のない curry は、もとの引数の数を使う
    def used_plainly?(n) = called?(n) || !(code.match?(ASKED) || code.match?(/\.\s*curry\b(?!\()/n) || compared?)

    # Method どうしかもしれない値を比べているか
    def compared?
      return @compared unless @compared.nil?

      @compared = @nodes.grep(Prism::CallNode).any? { |c| %i[== != include? index uniq delete eql? equal?].include?(c.name) && ![c.receiver, *c.arguments&.arguments].compact.any? { |e| constant?(e) && !e.is_a?(Prism::SelfNode) } }
    end

    def called?(n)
      up = @parent[n]
      case up
      when Prism::CallNode then up.receiver.equal?(n) && (%i[call () yield [] ===].include?(up.name) || (CALLS.include?(up.name) && (up.name != :curry || !up.arguments.nil?) && called?(up)))
      when Prism::BlockArgumentNode
        # 自作のメソッドが受け取るのは、どちらも Proc。引数の並びの答えだけが違う
        c = @parent[up]
        (c.is_a?(Prism::CallNode) && !@defs.key?(c.name) && !BUILTIN[c.name].nil?) || !code.match?(/\.\s*(?:arity|parameters|inspect|source_location|hash|eql\?|equal\?)(?!\w)/n)
      when Prism::LocalVariableWriteNode
        return false unless @parent[up].is_a?(Prism::StatementsNode) && !@parent[up].body.last.equal?(up) || @parent[@parent[up]].is_a?(Prism::ProgramNode)

        ns = variables[scope_of(up)][up.name]
        ns.count { |x| !x.is_a?(Prism::LocalVariableReadNode) } == 1 && ns.grep(Prism::LocalVariableReadNode).all? { |x| called?(x) }
      else false
      end
    end

    def lambda_text(n, d, call)
      call == :self ? proc_text("#{"self." if n.receiver}#{d.name}") : "#{maker_name(d)}(#{text(n.receiver)})"
    end

    # `f?` と `f_p` のように似た名前のメソッドがあっても、重ならない名前
    def maker_name(d)
      kind = { "?" => "asking_", "!" => "bang_" }.fetch(d.name[-1], "")
      "#{PREFIX}#{kind}method_#{d.name.to_s.delete("?!")}"
    end

    def proc_text(head)
      a, k, b = "#{PREFIX}a", "#{PREFIX}k", "#{PREFIX}b"
      "->(*#{a}, **#{k}, &#{b}) { #{head}(*#{a}, **#{k}, &#{b}) }"
    end

    def maker(d) = "def #{maker_name(d)}(o); #{proc_text("o.#{d.name}")}; end;"
  end
end
