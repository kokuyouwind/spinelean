# frozen_string_literal: true

module SourceRewrite
  # このファイルのメソッドに `&x` で渡す値（docs/decisions/2026-12-25-block-arguments.md）。
  #
  #   f(&x)            f(&__sr_block_of(x))   x が Symbol・Hash・Method なら to_proc した Proc、Proc にできない値なら TypeError
  #   def m = yield 1  def m(&__sr_blk) = yield 1
  #
  # 意味論が `&` で渡すのは Proc と nil だけで、受け取るのは `&blk` を書いたメソッドだけ。どちらも、呼び先が実行時に決まる呼び出しでは、
  # 動いてから対象外で止まる。`x.to_proc` は SendPass が読むので、その前に動かす。
  class BlockArgumentPass < Pass
    include Prelude

    VALUE = "#{PREFIX}block_of"
    CHECK = "#{PREFIX}block_check"
    PARAM = "#{PREFIX}blk"
    # `to_proc` を持つ組み込みのクラス。自分のクラスに to_proc を足したファイルは、この段では読まない（REFLECTIVE）
    CALLABLE = %w[Proc Symbol Hash Method].freeze
    REFLECTIVE = /\b(?:parameters|instance_method|binding|method_missing|refine|prepend|def\s+(?:self\s*\.\s*)?to_proc)\b/n

    # 名前を渡してメソッドを足すもの
    MAKERS = %i[attr attr_reader attr_accessor define_method define_singleton_method alias_method new define].freeze

    # そのまま読めても、`&` で渡す値かその受け手で止まりそうなファイルか（harness/ast.rb の read_first）
    def self.better?(source) = source.b.match?(/&[\s(]*[@$a-z0-9"\[]|&\s*\(|\.to_proc\b/n) && new(source, Prism.parse(source).value, nil).stops?

    def stops?
      @defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      return true if @nodes.any? { |n| SendPass.symbol_proc?(n, @parent) }
      return false if hidden?

      !blockless.all? { |d| fixed_yield(d) && !mixed_name?(d.name) } || (convertible? && symbolic.any? { |n| !plain_site?(n) }) || refused.any? || spelled.any?
    end

    private

    def hidden? = code.match?(REFLECTIVE) || makes_to_proc?

    # `attr_reader :to_proc` のように、def の外で自分のクラスに to_proc を足すか
    def makes_to_proc?
      named = ->(n) { (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == "to_proc" }
      @nodes.any? do |n|
        n.is_a?(Prism::AliasMethodNode) ? named.(n.new_name) : n.is_a?(Prism::CallNode) && MAKERS.include?(n.name) && n.arguments && n.arguments.arguments.any?(&named)
      end
    end

    def plan
      return if !stops? || hidden? || miscounted?

      blockless.each { |d| @edits[d] = -> { with_block(d) } }
      symbolic.each { |n| wrap(n, VALUE) }
      refused.each { |n| wrap(n, CHECK) }
      spelled.each { |n| @edits[n.block.expression] = -> { text(bare(n.block.expression)) } unless @edits.key?(n.block.expression) }
      # 自作の `nil?` は、ブロックを渡すときには呼ばれない
      blank = @nodes.grep(Prism::DefNode).any? { |d| d.name == :nil? } || code.match?(/:nil\?|:?["']nil\?["']/n) ? kind("NilClass") : "v.nil?"
      texts = [
        ("def #{CHECK}(v); raise(TypeError, \"no implicit conversion of \#{v.class} into Proc\") unless #{["NilClass", *CALLABLE].map { |c| kind(c) }.join(" || ")}; v; end;" if symbolic.any? || refused.any?),
        ("def #{VALUE}(v) = #{blank} || #{kind("Proc")} ? v : #{%w[Symbol Hash Method].map { |c| kind(c) }.join(" || ")} ? v.to_proc : #{CHECK}(v);" if symbolic.any?)
      ].compact
      prepend_definitions { texts.join(" ") } if texts.any?
    end

    # 値 v のクラスが c か。CRuby は、ブロックの値を調べるのに、このファイルの is_a? を呼ばない
    def kind(c)
      return "v.is_a?(#{c})" unless @defs.key?(:is_a?) || code.match?(/:is_a\?|["']is_a\?["']/n)
      # `===` も定義し直していれば、クラスを調べる手段がない
      raise GiveUp if @defs.key?(:===) || code.match?(/:===|["']===["']/n)

      "#{c} === v"
    end

    # キーワードだけの def に値を渡す呼び出しがあるか。CRuby 4.0.4 は引数の数を調べ忘れることがあり、引数 `&` の有無で答えが変わる
    def miscounted?
      @nodes.grep(Prism::CallNode).any? { |n| n.arguments && !n.arguments.arguments[0].is_a?(Prism::KeywordHashNode) && @defs.key?(n.name) && @defs[n.name].all? { |d| keywords_only?(d) } }
    end

    def keywords_only?(d) = d.parameters && d.parameters.keywords.any? && d.parameters.requireds.empty? && d.parameters.optionals.empty? && d.parameters.rest.nil?

    def wrap(n, by)
      e = n.block.expression
      @edits[e] = -> { "#{by}(#{inner(e)})" }
    end

    # `&(:to_s)` のように、Symbol をかっこに入れたもの
    def spelled = given.select { |n| n.block.expression.is_a?(Prism::ParenthesesNode) && bare(n.block.expression).is_a?(Prism::SymbolNode) }

    def bare(e) = e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1 ? bare(e.body.body[0]) : e

    # Proc にできない値を、組み込みのメソッドか、それと同じ名前の自作のメソッドに渡し、TypeError を受け取りうる呼び出し
    def refused
      @refused ||= code.match?(/\bTypeError\b|\brescue\b/n) ? given.select { |n| (targets(n).empty? || (!symbolic.include?(n) && value_receiver?(n))) && n.block.expression.then { |e| loose?(e) && !e.is_a?(Prism::SymbolNode) } } : []
    end

    # クラスの関数の呼び出しでないと文面からわかるもの
    def value_receiver?(n) = n.is_a?(Prism::CallNode) && !n.receiver.nil? && !n.receiver.is_a?(Prism::SelfNode) && (!n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.name == :ENV)

    # このファイルのメソッドに、中身が文面から決まらない値を渡す呼び出し
    def sites = @sites ||= given.select { |n| targets(n).any? }

    def given
      @given ||= @nodes.of(Prism::CallNode, Prism::SuperNode).select { |n| (n.is_a?(Prism::CallNode) || n.is_a?(Prism::SuperNode)) && n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression && !heredocs_in?(n) }
    end

    def targets(n)
      return @defs.fetch(enclosing(n, Prism::DefNode)&.name, []) if n.is_a?(Prism::SuperNode)

      n.name == :new ? @defs.fetch(:initialize, []) : @defs.fetch(n.name, [])
    end

    def blockless
      @blockless ||= (sites.flat_map { |n| targets(n) } + mixed).uniq.select do |d|
        d.parameters&.block.nil? && !d.parameters&.keyword_rest.is_a?(Prism::ForwardingParameterNode) && !heredocs_in?(d)
      end
    end

    # yield がいつも同じ数の値を渡す def。渡す Proc を `{ |x| k.call(x) }` にして、元の文面のまま読める（harness/ast_block_pass.rb の yield_pass）
    def fixed_yield(d)
      return if d.parameters&.block

      sizes = descendants(d).grep(Prism::YieldNode).map { |y| (as = y.arguments&.arguments.to_a).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } ? nil : as.size }
      sizes[0] if sizes.uniq.size == 1
    end

    # `&blk` を受け取る def と受け取らない def がある名前か。組み込みのクラスを継承したクラスの def なら、受け手がわからないので数えない
    def mixed_name?(name) = @defs[name].size > 1 && !code.match?(/\bclass\s+\w+\s*<\s*(?:Array|Hash|String)\b/n)

    # yield_pass が、元の文面のまま、渡した値の種類を調べて読む呼び出しか
    def plain_site?(n) = !code.match?(/\bmethod\b/n) && targets(n).all? { |d| fixed_yield(d) }

    # Proc に変えられる Symbol・Hash・Method の値がありうるか
    def convertible?
      code.match?(/\b(?:method|to_sym|intern|to_proc|to_h)\b/n) || @nodes.of(Prism::HashNode, Prism::SymbolNode, Prism::InterpolatedSymbolNode).any? { |n| n.is_a?(Prism::HashNode) || ((n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::InterpolatedSymbolNode)) && !@parent[n].is_a?(Prism::BlockArgumentNode)) }
    end

    # 書いたブロックを渡す名前のうち、`&blk` を受け取る def と受け取らない def があるもの
    def mixed
      called = @nodes.of(Prism::CallNode, Prism::SuperNode).select { |n| (n.is_a?(Prism::CallNode) || n.is_a?(Prism::SuperNode)) && n.block }.flat_map { |n| targets(n) }.uniq.group_by(&:name)
      called.values.select { |ds| ds.any? { |d| d.parameters&.block } }.flatten
    end

    # Symbol かもしれない値を渡すもの。組み込みのメソッドにもなりうる名前は、`&` の値で呼び方が変わるので、そのままにする
    def symbolic
      @symbolic ||= sites.select { |n| (n.is_a?(Prism::SuperNode) || n.name == :new || !CoreMethods::VALUE_CLASSES.values.any? { |ms| ms.include?(n.name.to_s) }) && (loose?(n.block.expression) || (n.block.expression.is_a?(Prism::SymbolNode) && several? && targets(n).any? { |d| fixed_yield(d) != 1 })) }
    end

    # `yield a, b`・`b.call(x, y)`・`h.select(&b)` があり、`&:sym` の Proc に値を2つ以上渡しうるか
    def several?
      return @several unless @several.nil?

      @several = @nodes.of(Prism::CallNode, Prism::YieldNode).any? { |n| handed_on?(n) || (n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && n.name == :call)) && (as = n.arguments&.arguments.to_a).any? && (as.size > 1 || as[0].is_a?(Prism::SplatNode)) }
    end

    # 受け取った `&b` を、値を1つ渡すと決まっていない組み込みのメソッドに渡す呼び出しか
    def handed_on?(n)
      n.is_a?(Prism::CallNode) && n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::LocalVariableReadNode) && !BlockPass::ONE.include?(n.name)
    end

    # Proc か nil だと文面からわからない式
    def loose?(e)
      case e
      when Prism::SymbolNode, Prism::LambdaNode, Prism::NilNode then false
      when Prism::ParenthesesNode then !e.body.is_a?(Prism::StatementsNode) || e.body.body.size != 1 || loose?(e.body.body[0])
      when Prism::CallNode then !(%i[proc lambda method to_proc >> << curry].include?(e.name) && (e.receiver.nil? || e.arguments || e.name == :to_proc || e.name == :curry))
      when Prism::LocalVariableReadNode then local?(e)
      when Prism::InstanceVariableReadNode then written?(e.name, Prism::InstanceVariableWriteNode)
      else true
      end
    end

    def local?(e)
      d = enclosing(e, Prism::DefNode)
      return false if d&.parameters&.block&.name == e.name && descendants(d).none? { |w| w.is_a?(Prism::LocalVariableWriteNode) && w.name == e.name }

      written?(e.name, Prism::LocalVariableWriteNode) || @nodes.of(Prism::RequiredParameterNode, Prism::OptionalParameterNode).any? { |p| (p.is_a?(Prism::RequiredParameterNode) || p.is_a?(Prism::OptionalParameterNode)) && p.name == e.name }
    end

    # どの代入も Proc を入れるとは言えないか
    def written?(name, kind)
      return false if (@asked ||= []).include?(name)

      @asked << name
      writes = @nodes.select { |w| w.is_a?(kind) && w.name == name }
      (writes.empty? && kind == Prism::InstanceVariableWriteNode) || writes.any? { |w| w.value.is_a?(Prism::SymbolNode) || (w.value.is_a?(Prism::CallNode) && w.value.name == :method) || loose?(w.value) }
    ensure
      @asked.delete(name)
    end

    def with_block(d)
      ps = d.parameters
      at = ps ? ps.location.end_offset : (d.lparen_loc || d.name_loc).end_offset
      own = ps ? ", &#{PARAM}" : d.lparen_loc ? "&#{PARAM}" : "(&#{PARAM})"
      before, after = d.compact_child_nodes.partition { |c| c.location.end_offset <= at }
      "#{render(d.location.start_offset, at, before)}#{own}#{render(at, d.location.end_offset, after)}".b
    end
  end

  # `...` や `*xs` の書き換えが `f(…, &b)` にした呼び出しの呼び先が、ブロックを使わず `&b` も受け取らないとき。
  # 受け手のない `f(…, &b)` は `f(…)` にし、受け手があれば def に引数 `&__sr_blk` を足す
  class BlockParameterPass < BlockArgumentPass
    def self.better?(_source) = false

    private

    def plan
      @defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      return if hidden? || miscounted?

      given.each { |n| @edits[n] = -> { without_block(n) } if n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name != :new && !CoreMethods::OBJECT.include?(n.name.to_s) && n.block.expression.is_a?(Prism::LocalVariableReadNode) && targets(n).any? && targets(n).none? { |d| uses_block?(d) } }
      blockless.each { |d| @edits[d] = -> { with_block(d) } unless d.receiver || enclosing(d, Prism::ModuleNode) || uses_block?(d) }
    end

    def uses_block?(d)
      d.parameters&.block || descendants(d).any? { |n| n.is_a?(Prism::YieldNode) || n.is_a?(Prism::ForwardingSuperNode) || n.is_a?(Prism::SuperNode) || (n.is_a?(Prism::CallNode) && %i[block_given? binding eval].include?(n.name)) }
    end

    def without_block(n)
      as = n.arguments
      "#{n.name}(#{render(as.location.start_offset, as.location.end_offset, [as]) if as})"
    end
  end
end
