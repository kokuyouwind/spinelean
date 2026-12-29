# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_functions"

# 意味論の `Marshal` が扱わない値（ふつうのクラス・Struct・Data のオブジェクトなど）の `Marshal.dump`・`Marshal.load` を、
# spinelean の Ruby で書いた関数（library_sources/marshal.rb）の呼び出しにする（docs/decisions/2026-12-25-marshal-objects.md）。
#
#   Marshal.load(Marshal.dump(o))  →  __sr_marshal_load(__sr_marshal_dump(o, true))
#
# クラスごとに違うところ（名前・作り方・変数の読み書き）は、このファイルのクラスから関数を作る。知らないクラスの値が来たら、
# 動かしたときに意味論の対象外で止まる。
module SourceRewrite
  class MarshalPass < Pass
    include LibraryFunctions

    SOURCE = File.join(__dir__, "library_sources", "marshal.rb")
    NAMES = %i[dump load restore].freeze
    # dump・load の動きを変えるもの、値やクラスの形が文面からわからなくなるもの
    HIDDEN = /\b(?:marshal_dump|marshal_load|_dump|_load|_dump_data|_load_data|compare_by_identity|refine|const_set|remove_const|Ractor|ObjectSpace|remove_instance_variable|set_temporary_name|BasicObject)\b/n
    # 意味論の Marshal が扱わない組み込みの値や、例外がありうるファイル（ないなら、前と同じに意味論の Marshal のまま読む）
    RICH = /\b(?:class|module|Struct|Data|Hash|Rational|Complex|Float|Class|Module|Object|rescue|proc|lambda|to_f|to_r|to_c|dup|equal\?)\b|\.\.|->|\d\.\d|\d[ri]\b|\\|\*\*|\d{10}|["']/n
    # クラスの数の上限（クラスごとに関数を足すので、多いと後の段が遅くなる）
    MOST = 100
    # クラスごとに作る関数
    MADE = %w[name kind members make set get ivars].map { :"#{PREFIX}marshal_#{_1}" }.freeze

    Shape = Struct.new(:path, :kind, :members)

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| marshal?(n) }
      return if calls.empty? || code.match?(HIDDEN)
      raise GiveUp if @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).any? { |n| named?(n) && calls.none? { |c| c.receiver.equal?(n) } } || calls.any? { |n| heredocs_in?(n) || !plain_call?(n) }

      used = closure(calls.map { |n| n.name == :dump ? :"#{PREFIX}marshal_dump" : :"#{PREFIX}marshal_load" })
      raise GiveUp if library_redefined?(used) || reverse_redefined? || @nodes.grep(Prism::DefNode).any? { |n| !n.receiver.nil? && %i[to_s name inspect].include?(n.name) }

      raise GiveUp if shapes.size > MOST
      # 組み込みの値だけなら、意味論の Marshal で足りる（ThreadPass は、足した関数のどれが切り替わるかを見分けられない）
      return if shapes.none? { _1.kind > 1 } && (!code.match?(RICH) || code.match?(/\b(?:Thread|Fiber|Ractor)\b/n))

      calls.each { |n| @edits[n] = -> { call(n) } }
      literals.each { |n| @edits[n] = -> { "+#{n.slice}" } } if calls.any? { |n| n.name == :dump }
      # 値を足す側なので、クラスの関数はクラスの名前を呼ぶときに見つければよい（どれも def の中）
      prepend_definitions { "#{class_functions} #{used.map { |k| "#{library[k][0]};" }.join(" ")} " }
    end

    def named?(n) = (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == :Marshal && !n.slice.match?(/\w::Marshal/)

    def marshal?(n) = n.is_a?(Prism::CallNode) && NAMES.include?(n.name) && named?(n.receiver)

    def plain_call?(n)
      as = n.arguments&.arguments || []
      as.size == 1 && n.block.nil? && !n.safe_navigation? && [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].none? { as[0].is_a?(_1) }
    end

    # 変数や配列にしまう文字列リテラル。同じオブジェクトを2回書いたかを見分けられるように、書き換えできる String と書く
    def literals
      return [] if @src.match?(/\A(?:#.*\n)*#.*frozen_string_literal/n)
      # リテラルの文字列を `+s` にすると別のオブジェクトになるが、`+"…"` にした後では同じものになる
      return [] if @nodes.grep(Prism::CallNode).any? { |n| n.name == :+@ && !literal_plus?(n.receiver) } || @src.match?(/:\+@|["']\+@["']/n)

      @nodes.grep(Prism::StringNode).select do |n|
        next false unless n.is_a?(Prism::StringNode) && n.opening == "\""

        up = @parent[n]
        case up
        when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode then true
        when Prism::AssocNode then up.value.equal?(n)
        when Prism::ArrayNode then !up.opening.to_s.start_with?("%")
        end
      end
    end

    def literal_plus?(x) = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::IntegerNode, Prism::FloatNode].any? { x.is_a?(_1) }

    def call(n)
      x = text(n.arguments.arguments[0])
      n.name == :dump ? "#{PREFIX}marshal_dump(#{x}, #{copied?(n)})" : "#{PREFIX}marshal_load(#{x})"
    end

    # 書いたバイトが、読み戻すことにしか使われないか
    def copied?(n)
      up = @parent[n]
      up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      marshal?(up) && up.name != :dump
    end

    # --- このファイルのクラス ---

    # 読み書きできるクラスと、名前だけ知っているクラスの名前
    def shapes
      @shapes ||= begin
        classes = @nodes.grep(Prism::ClassNode).group_by { |c| path(c) }
        records = @nodes.grep(Prism::ConstantWriteNode).to_h { |w| [path(w), w] }
        (classes.keys + records.keys).uniq.map { |k| shape(k, classes, records) || Shape.new(k, 1, []) }
      end
    end

    # 外側のクラスとモジュールの名前をつないだ、名前の全体
    def path(n)
      name = n.is_a?(Prism::ConstantWriteNode) ? n.name.to_s : n.constant_path.slice
      up = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
      up && !name.start_with?("::") ? "#{path(up)}::#{name}" : name.delete_prefix("::")
    end

    def shape(key, classes, records, seen = [])
      return nil if CORE_NAMES.include?(key.to_sym) || seen.include?(key)
      return record(key, records[key].value, classes[key]) if records[key]

      # 復元は `allocate` を呼ぶ
      return nil if classes[key].flat_map { descendants(_1) }.any? { |n| n.is_a?(Prism::DefNode) && n.name == :allocate }

      supers = classes[key].filter_map(&:superclass)
      return Shape.new(key, 2, []) if supers.empty? || supers.all? { _1.slice == "Object" }
      return record(key, supers[0], classes[key]) if supers[0].is_a?(Prism::CallNode)

      up = supers[0].slice.delete_prefix("::")
      # 名前を外側へ順に探す
      at = key.split("::")[0...-1]
      up = [*(0..at.size).map { |k| [*at.first(at.size - k), up].join("::") }].find { |k| classes[k] || records[k] }
      s = up && shape(up, classes, records, seen + [key])
      s && s.kind == 2 ? Shape.new(key, 2, []) : nil
    end

    # `Struct.new(:a, :b)`・`Data.define(:a)`。中で変数や、書き出しで使うメソッドを定義していないもの
    def record(key, value, opened)
      return nil unless value.is_a?(Prism::CallNode) && value.receiver.respond_to?(:name) && value.receiver.is_a?(Prism::ConstantReadNode)

      kind = { [:Struct, :new] => 3, [:Data, :define] => 4 }[[value.receiver.name, value.name]]
      as = (value.arguments&.arguments || []).reject { _1.is_a?(Prism::KeywordHashNode) }
      return nil if kind.nil? || as.any? { !_1.is_a?(Prism::SymbolNode) } || (value.block && !value.block.is_a?(Prism::BlockNode))

      inside = [value.block, *opened].compact.flat_map { descendants(_1) }
      return nil if inside.any? { |n| n.class.name.include?("InstanceVariable") || n.is_a?(Prism::DefNode) && %i[initialize to_h members \[\] \[\]= new allocate].include?(n.name) }

      Shape.new(key, kind, as.map { _1.unescaped.to_sym })
    end

    def class_functions
      own = shapes.select { _1.kind > 1 }
      # 組み込みの名前は逆さに書く（`Marshal` などの字があると、ほかの段が止まる）
      core = CORE_NAMES.map { _1.to_s.reverse }
      know = shapes.map { |s| "return #{s.kind} if k == #{s.path.inspect};" }
      cases = ->(v, xs, &f) { xs.map { |s| "return #{f.(s)} if #{v} == #{s.path.inspect};" }.join(" ") }
      records = own.select { _1.kind > 2 }
      objects = own.select { _1.kind == 2 }
      [
        # クラスの値は書かない（呼ぶときに、まだ定義していないクラスがありうる）
        "def #{MADE[0]}(x); k = x.class.name; #{own.map(&:path).inspect}.index(k).nil? ? nil : k; end;",
        "def #{MADE[1]}(k); #{know.join(" ")} #{core.inspect}.index(k.reverse).nil? && k.index(\"::\").nil? ? 0 : 1; end;",
        "def #{MADE[2]}(k); #{cases.("k", records) { _1.members.inspect }} []; end;",
        "def #{MADE[3]}(k, xs); #{cases.("k", own) { |s| s.kind == 2 ? "#{s.path}.allocate" : "#{s.path}.new(#{s.kind == 4 ? s.members.each_index.map { |i| "xs[#{i}]" }.join(", ") : ""})" }} nil; end;",
        "def #{MADE[4]}(x, n, v); #{objects.empty? ? "nil" : "x.instance_variable_set(n, v)"}; end;",
        "def #{MADE[5]}(x, n, record); #{"return x.to_h[n] if record;" if records.any?} #{objects.empty? ? "nil" : "x.instance_variable_get(n)"}; end;",
        "def #{MADE[6]}(st, x); #{objects.empty? ? "[]" : ordered? ? "x.instance_variables" : "st[3] ? x.instance_variables.sort : x.instance_variables"}; end;"
      ].join(" ")
    end

    # 読み戻した値の変数の順を、だれかが見るか
    def ordered? = code.match?(/\b(?:instance_variables|inspect)\b/n)
  end
end
