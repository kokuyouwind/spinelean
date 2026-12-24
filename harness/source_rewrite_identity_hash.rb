# frozen_string_literal: true

module SourceRewrite
  # キーを同一性で比べる Hash（docs/decisions/2026-12-24-value-ops.md）。意味論の Hash はキーを `eql?` で比べるものだけなので、
  # キーと値の配列を持つクラスのオブジェクトにする。
  #
  #   {}.compare_by_identity                      Hash__sr_identity.new(nil, nil).compare_by_identity
  #   Hash.new(0).compare_by_identity             Hash__sr_identity.new(nil, 0).compare_by_identity
  #   Hash.new { |h, k| … }.compare_by_identity   Hash__sr_identity.new(proc { |h, k| … }, nil).compare_by_identity
  #
  # 下に定義していない Hash のメソッドの名前がファイルに出てくれば、呼ばれたときに意味論の対象外で止まる定義を足す。
  class IdentityHashPass < Pass
    include Prelude

    NAME = "Hash#{PREFIX}identity"
    MARK = "class #{NAME}"
    # 行の終わりの `;` は、1行にするときに足す
    DEFS = {
      initialize: "def initialize(f, d); @f = f; @d = d; @ks = []; @vs = []; end",
      compare_by_identity: "def compare_by_identity = self",
      compare_by_identity?: "def compare_by_identity? = true",
      __sr_at: "def #{PREFIX}at(k); i = 0; while i < @ks.size; return i if @ks[i].equal?(k); i += 1; end; nil; end",
      __sr_put: "def #{PREFIX}put(k, v); i = #{PREFIX}at(k); if i; @vs[i] = v; else @ks << k; @vs << v; end; v; end",
      "[]": "def [](k); i = #{PREFIX}at(k); if i; @vs[i]; elsif @f; @f.call(self, k); else @d; end; end",
      "[]=": "def []=(k, v); #{PREFIX}put(k, v); end",
      store: "def store(k, v) = #{PREFIX}put(k, v)",
      key?: "def key?(k) = !#{PREFIX}at(k).nil?",
      has_key?: "def has_key?(k) = !#{PREFIX}at(k).nil?",
      include?: "def include?(k) = !#{PREFIX}at(k).nil?",
      member?: "def member?(k) = !#{PREFIX}at(k).nil?",
      size: "def size = @ks.size",
      length: "def length = @ks.size",
      empty?: "def empty? = @ks.empty?",
      keys: "def keys = @ks.dup",
      values: "def values = @vs.dup",
      each: "def each; i = 0; while i < @ks.size; yield [@ks[i], @vs[i]]; i += 1; end; self; end",
      each_pair: "def each_pair; i = 0; while i < @ks.size; yield [@ks[i], @vs[i]]; i += 1; end; self; end",
      each_key: "def each_key; i = 0; while i < @ks.size; yield @ks[i]; i += 1; end; self; end",
      each_value: "def each_value; i = 0; while i < @ks.size; yield @vs[i]; i += 1; end; self; end",
      delete: "def delete(k); i = #{PREFIX}at(k); if i; v = @vs[i]; @ks.delete_at(i); @vs.delete_at(i); v; end; end",
      dig: "def dig(k, *r); v = self[k]; r.empty? || v.nil? ? v : v.dig(*r); end",
      slice: "def slice(*ks); h = #{NAME}.new(nil, nil); ks.each { |k| i = #{PREFIX}at(k); h.#{PREFIX}put(k, @vs[i]) if i }; h; end",
      compact: "def compact; h = #{NAME}.new(nil, nil); i = 0; while i < @ks.size; h.#{PREFIX}put(@ks[i], @vs[i]) unless @vs[i].nil?; i += 1; end; h; end",
      compact!: "def compact!; n = @ks.size; i = 0; while i < @ks.size; if @vs[i].nil?; @ks.delete_at(i); @vs.delete_at(i); else i += 1; end; end; n == @ks.size ? nil : self; end",
      clear: "def clear; @ks = []; @vs = []; self; end"
    }.freeze
    # 止める定義を足さないもの（どのクラスのオブジェクトも持つか、値の中身を見ないもの）
    COMMON = %i[nil? frozen? equal? is_a? kind_of? tap then itself object_id __id__ ! send public_send __send__ instance_variable_get p puts raise lambda proc loop require print].freeze
    # Hash であることや、オブジェクトの中身を見るもの。文字列や配列のリテラルに呼ぶものは数えない
    HIDDEN = %i[dup clone freeze class instance_of? respond_to? method methods instance_variables define_method method_missing to_json to_h to_hash hash eql?
                refine prepend dump load].freeze
    LITERALS = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::SymbolNode].freeze

    private

    def plan
      made = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :compare_by_identity && n.receiver }
      return if made.empty? || made.any? { |n| n.arguments || n.block || n.safe_navigation? || !source(n.receiver) }

      rest = @nodes.select { |n| n.is_a?(Prism::ConstantReadNode) && n.name == :Hash } - made.map { _1.receiver.is_a?(Prism::CallNode) ? _1.receiver.receiver : nil }
      return if rest.any? || @nodes.any? { |n| looks_inside?(n) || compares?(n) } || @root.statements.body.empty?

      made.each do |n|
        f, d = source(n.receiver)
        @edits[n] = -> { "#{NAME}.new(#{f ? "proc #{text(f)}" : "nil"}, #{d ? text(d) : "nil"}).compare_by_identity" }
      end
      prepend_definitions { "#{MARK}; #{members.join("; ")}; end;" }
    end

    # 作り方: [ブロック, 既定値]
    def source(r)
      return (r.elements.empty? ? [nil, nil] : nil) if r.is_a?(Prism::HashNode)
      return unless r.is_a?(Prism::CallNode) && r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && r.receiver.name == :Hash

      as = r.arguments&.arguments || []
      return if as.size > 1 || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } || r.block.is_a?(Prism::BlockArgumentNode)

      [r.block, as[0]]
    end

    def looks_inside?(n)
      return true if n.is_a?(Prism::AssocSplatNode)

      n.is_a?(Prism::CallNode) && HIDDEN.include?(n.name) && LITERALS.none? { n.receiver.is_a?(_1) }
    end

    # 中身を比べるかもしれない `==`・`!=` と、Hash のパターン
    def compares?(n)
      return true if n.is_a?(Prism::HashPatternNode) && n.constant.nil?
      return false unless n.is_a?(Prism::CallNode) && %i[== !=].include?(n.name)

      [n.receiver, *n.arguments&.arguments].none? { |x| [Prism::IntegerNode, Prism::StringNode, Prism::SymbolNode, Prism::NilNode].any? { x.is_a?(_1) } }
    end

    def members
      names = @nodes.filter_map { |n| n.name if n.is_a?(Prism::CallNode) }
      names += %i[[] []=] if @nodes.any? { |n| [Prism::IndexOrWriteNode, Prism::IndexOperatorWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode].any? { n.is_a?(_1) } }
      names += @nodes.grep(Prism::SymbolNode).filter_map { _1.unescaped.to_sym if _1.unescaped.match?(/\A[a-z_]\w*[?!]?\z/) }
      names.uniq!
      used = DEFS.keys & (names | %i[initialize compare_by_identity __sr_at __sr_put []])
      missing = names.select { |m| m.match?(/\A[a-z]/) && !DEFS.key?(m) && !COMMON.include?(m) && !HIDDEN.include?(m) && Hash.method_defined?(m) && !Object.private_method_defined?(m) }
      used.map { DEFS[_1] } + (missing | %i[inspect]).map { |m| "def #{m}(*a, &b) = #{PREFIX}out_of_model(\"Hash##{m} of a Hash compared by identity\")" }
    end
  end
end
