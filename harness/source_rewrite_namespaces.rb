# frozen_string_literal: true

# 入れ子のクラス・モジュールと、開き直しの書き換え（docs/decisions/2026-12-23-module-rewrite.md）
require_relative "source_rewrite_namespace_missing"

module SourceRewrite
  # 何行かの文を1行にする
  module OneLine
    private

    # 文の並び（か1つの文）を1行にした文面。文字列の中の改行など、1行にできないものがあれば nil。
    # singleton: true なら、def の名前の前に `self.` を足す
    def one_line(node, singleton: false)
      return "".b if node.nil?

      from, to = node.location.start_offset, node.location.end_offset
      out = @src.byteslice(from, to - from)
      lexed.each do |tok|
        at, len = tok.location.start_offset, tok.location.length
        next if at < from || at + len > to || !tok.value.include?("\n")

        case tok.type
        when :NEWLINE, :IGNORED_NEWLINE, :COMMENT, :EMBDOC_BEGIN, :EMBDOC_LINE, :EMBDOC_END
          fill = " " * len
          fill[-1] = ";" if tok.type == :NEWLINE
          out[at - from, len] = fill.b
        else return nil
        end
      end
      Prism.parse_comments(@src.dup.force_encoding(@enc)).each do |c|
        at = c.location.start_offset
        next if at < from || at >= to || out.byteslice(at - from, 1) != "#"

        out[at - from, c.location.length] = " " * c.location.length
      end
      return nil if out.include?("\n")

      # 1行にしたものが、元と同じ木になるか
      a, b = [@src.byteslice(from, to - from), out].map { Prism.parse(_1.dup.force_encoding(@enc)) }
      return nil unless a.success? == b.success? && shape(a.value.statements) == shape(b.value.statements)

      out.insert(node.name_loc.start_offset - from, "self.") if singleton
      wide = descendants(node).any? { |n| n.is_a?(Prism::StringNode) && n.unescaped.b.include?("  ") }
      wide ? out : out.gsub(/ {2,}/n, " ")
    end

    def lexed = @lexed ||= Prism.lex(@src.dup.force_encoding(@enc)).value.map(&:first)

    # 場所を除いた木の形
    def shape(n)
      own = %i[name unescaped value operator].filter_map { |k| (v = n.public_send(k)) && !v.is_a?(Prism::Node) ? v : nil if n.respond_to?(k) }
      [n.class, own, n.compact_child_nodes.map { shape(_1) }]
    end
  end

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

  # 書き換えで名前の変わったクラスの名前が見えるところ（`x.class`・`p x`・例外の message など）を、元の名前に戻す。
  # 使う側は、名前の変わったクラスの値か（class_value?）と、名前を戻す文面（back）を定める
  module ShownNames
    SHOWN = %i[message inspect to_s name].freeze
    TEXT_CALLS = %i[to_s name join].freeze
    # クラスを引数にとり、名前を見せない組み込みのメソッド
    CLASS_ARGS = %i[is_a? kind_of? instance_of? include extend raise fail == != equal? === < <= > >=].freeze

    private

    def space_node?(n) = n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)

    # クラス自身の name・to_s・inspect が、文字列でない値を返しうるか。名前を戻す文面（back）は文字列でしか動かない
    def odd_class_texts?
      @nodes.of(Prism::DefNode).any? do |d|
        next unless %i[name to_s inspect].include?(d.name) && singleton_def?(d) && !enclosing(d, Prism::ClassNode, Prism::ModuleNode)&.name.to_s.include?(PREFIX.delete_suffix("_"))

        !d.body.is_a?(Prism::StatementsNode) || !string?(d.body.body.last) || descendants(d).any?(Prism::ReturnNode)
      end
    end

    def string?(x)
      x.is_a?(Prism::StringNode) || x.is_a?(Prism::InterpolatedStringNode) || (x.is_a?(Prism::CallNode) && %i[+ * upcase downcase capitalize].include?(x.name) && string?(x.receiver))
    end

    def names
      own = @nodes.grep(Prism::DefNode).map(&:name) + @nodes.grep(Prism::SymbolNode).map { _1.unescaped.to_sym }
      own = own.to_set
      @nodes.each do |n|
        if n.is_a?(Prism::CallNode)
          show_call(n, own)
        elsif class_value?(n)
          class_value(n)
        elsif rescue_variable?(n)
          # 例外そのものを文字列にするところ
          raise GiveUp if texted?(n) && (own.include?(:to_s) || !built_in_text?(n))
          message(n, n, own) if texted?(n)
        end
      end
      hidden_names! if @flows
    end

    def shown(n, body = nil)
      old = @edits[n]
      @edits[n] = -> { "#{body || (old ? instance_exec(&old) : inner(n))}#{back}" }
    end

    # 同じ String か、凍結しているかだけを尋ねる。クラスの name は毎回同じ凍結した String なので、名前を戻さない
    IDENTITY = %i[equal? frozen? object_id __id__].freeze

    def identity_asked?(n)
      c = @parent[n]
      if c.is_a?(Prism::LocalVariableWriteNode)
        raise GiveUp if @nodes.of(Prism::LocalVariableReadNode).any? { |v| v.name == c.name && identity_use?(v) }

        return false
      end
      return true if identity_use?(n)
      # `m.name.equal?(f(C.name))` のように、ほかの呼び出しを通って届くかもしれない
      raise GiveUp if inside_identity?(n)

      false
    end

    # n が、同じオブジェクトかを尋ねる呼び出しの受け手か引数の中にあるか
    def inside_identity?(n)
      while (n = @parent[n])
        return true if n.is_a?(Prism::CallNode) && IDENTITY.include?(n.name)
        return false if n.is_a?(Prism::StatementsNode) && !@parent[n].is_a?(Prism::ParenthesesNode)
      end
      false
    end

    def identity_use?(n)
      c = @parent[n]
      c = @parent[c] if c.is_a?(Prism::ArgumentsNode) && @parent[c].is_a?(Prism::CallNode) && @parent[c].name == :equal?
      c.is_a?(Prism::CallNode) && IDENTITY.include?(c.name) or return false
      # 自作のメソッドを呼ぶのか、組み込みの問い合わせなのか、わからない
      raise GiveUp if @nodes.of(Prism::DefNode).any? { |d| d.name == c.name }

      true
    end

    # 文字列のときだけ、名前を戻す
    def shown_if_text(n)
      raise GiveUp if @nodes.of(Prism::DefNode).any? { |d| d.name == :is_a? }

      old = @edits[n]
      t = temp
      @edits[n] = -> { "((#{t} = ".b + (old ? instance_exec(&old) : inner(n)) + ").is_a?(String) ? #{t}#{back} : #{t})".b }
    end

    # オブジェクトの name が、文字列でない値を返すと文面からわかるか
    def odd_text?(name)
      @nodes.of(Prism::DefNode).any? { |d| d.name == name && !singleton_def?(d) && (d.body.nil? || (d.body.is_a?(Prism::StatementsNode) && ODD_TEXTS.any? { d.body.body.last.is_a?(_1) })) }
    end

    ODD_TEXTS = [Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::IntegerNode, Prism::FloatNode, Prism::SymbolNode, Prism::ArrayNode, Prism::HashNode].freeze

    def show_call(n, own)
      if %i[class superclass].include?(n.name) && n.receiver && n.arguments.nil?
        class_value(n)
      elsif %i[p pp].include?(n.name) && n.receiver.nil? && !method_names.include?(n.name)
        show_p(n)
      elsif SHOWN.include?(n.name) && n.receiver && n.arguments.nil? && n.block.nil?
        name_call(n, own)
      elsif @records && n.name != :puts && %i[print puts join].include?(n.name)
        nil
      elsif n.name == :format || n.name == :printf || (n.name == :% && !n.receiver.is_a?(Prism::IntegerNode))
        raise GiveUp if descendants(n).any? { |x| x.is_a?(Prism::StringNode) && x.unescaped.b.match?(/%[-\d.]*p/n) }
      end
    end

    def name_call(n, own)
      r = n.receiver
      of_class = class_value?(r) || (r.is_a?(Prism::CallNode) && %i[class superclass].include?(r.name) && r.arguments.nil?)
      return if constant?(r)
      raise GiveUp if n.safe_navigation? && n.name != :to_s

      case n.name
      when :message
        # 自作の message は、文字列を返すとは限らない
        own.include?(:message) ? shown_if_text(n) : shown(n)
      when :inspect then odd_text?(:inspect) ? shown_if_text(n) : shown(n)
      when :name, :to_s
        return if of_class && identity_asked?(n)
        return shown(n) if of_class
        return if n.name == :name
        return message(n, r, own) if rescue_variable?(r)
        raise GiveUp if @records && holding?(r)

        (odd_text?(:to_s) ? shown_if_text(n) : shown(n)) if holding?(r) && matched?(n)
      end
    end

    # `x.to_s.start_with?("#<M::C")` のように、文字列の中身を調べるところか
    def matched?(n)
      c = @parent[n]
      c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && %i[start_with? include? match match? =~ == != [] slice index sub gsub scan split partition].include?(c.name)
    end

    # n の値の文字列を、例外の message を直したものにする。r が例外でない値も入る変数なら、動かすときに分ける
    def message(n, r, own)
      # message を定義し直した例外は、to_s と message が違う
      text = "#{r.name}.#{own.include?(:message) ? "to_s" : "message"}"
      return shown(n, text) if only_rescued?(r)

      @edits[n] = -> { "(#{r.name}.is_a?(Exception) ? #{text}#{back} : #{inner(n)})" }
    end

    def holding?(n) = n.is_a?(Prism::LocalVariableReadNode) || n.is_a?(Prism::InstanceVariableReadNode) || (n.is_a?(Prism::CallNode) && n.name == :new)

    # `p a, b` は `puts a.inspect, b.inspect`
    def show_p(n)
      as = n.arguments&.arguments || []
      return if as.empty? || as.all? { plain?(_1) }

      # 書き換えた後は puts を呼ぶ
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == :puts }
      raise GiveUp if n.block || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode) || a.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(a) }

      return @edits[n] = -> { shown_value(as) } if as.any?(Prism::SplatNode) || value_used?(n) || (as.size > 1 && own_inspect?)

      @edits[n] = -> { "puts(#{as.map { |a| shown_text(a, text(a)) }.join(", ")})" }
    end

    # 自作の inspect は、出力したり例外を投げたりしうる
    def own_inspect? = @nodes.grep(Prism::DefNode).any? { |d| d.name == :inspect && d.receiver.nil? && !added?(d) }

    def shown_text(a, x) = "(#{x}).inspect#{back unless plain?(a)}"

    # `p` の値を使うところ。引数が1つならその値、2つ以上なら配列
    def shown_value(as)
      v = temp
      return "(#{v} = (#{text(as[0])}); puts(#{shown_text(as[0], v)}); #{v})" if as.size == 1 && !as[0].is_a?(Prism::SplatNode)
      if as.none?(Prism::SplatNode)
        shown = as.each_with_index.map { |a, i| shown_text(a, "#{v}[#{i}]") }
        # `p` は1つずつ、inspect を呼んでは出力する
        return "(#{v} = [#{as.map { text(_1) }.join(", ")}]; #{own_inspect? ? shown.map { "puts(#{_1})" }.join("; ") : "puts(#{shown.join(", ")})"}; #{v})"
      end

      x = temp
      "(#{v} = [#{as.map { text(_1) }.join(", ")}]; #{v}.each { |#{x}| puts(#{x}.inspect#{back}) }; #{v}.size < 2 ? #{v}[0] : #{v})"
    end

    # クラスの名前が出ないとわかる値
    def plain?(n)
      return true if constant?(n)

      case n
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && plain?(n.body.body.last)
      when Prism::ArrayNode then n.elements.all? { plain?(_1) }
      when Prism::DefinedNode, Prism::InterpolatedStringNode then true
      when Prism::AndNode, Prism::OrNode then plain?(n.left) && plain?(n.right)
      when Prism::CallNode
        # 組み込みのメソッドのうち、いつも数・真偽値・文字列を返すもの
        @own_names ||= @nodes.grep(Prism::DefNode).map(&:name)
        !@own_names.include?(n.name) && (%i[== != < <= > >= ! size length nil? is_a? kind_of? instance_of? respond_to? include? empty? key? frozen? to_i to_f to_s message name inspect join equal? object_id].include?(n.name) || (%i[+ - * / % **].include?(n.name) && plain?(n.receiver)))
      else false
      end
    end

    # 文字列にするところ（式展開・puts・print の引数）か
    def texted?(n)
      par = holder(n)
      return texted_call?(@parent[par]) if par.is_a?(Prism::ArgumentsNode)

      par.is_a?(Prism::StatementsNode) && par.body.size == 1 && @parent[par].is_a?(Prism::EmbeddedStatementsNode)
    end

    # n を囲むノード。`(n)` の括弧は飛ばす
    def holder(n)
      par = @parent[n]
      par = @parent[@parent[par]] while par.is_a?(Prism::StatementsNode) && par.body.size == 1 && @parent[par].is_a?(Prism::ParenthesesNode)
      par
    end

    # 文字列にするのが、式展開か、組み込みの puts・print か
    def built_in_text?(n)
      return true unless (par = holder(n)).is_a?(Prism::ArgumentsNode)

      @nodes.grep(Prism::DefNode).none? { |d| d.name == @parent[par].name }
    end

    def texted_call?(c) = c.is_a?(Prism::CallNode) && (c.receiver.nil? || standard_stream?(c.receiver)) && %i[puts print].include?(c.name)

    # `$stdout.puts k` の受け手
    def standard_stream?(r) = r.is_a?(Prism::GlobalVariableReadNode) ? %i[$stdout $stderr $>].include?(r.name) : r.is_a?(Prism::ConstantReadNode) && %i[STDOUT STDERR].include?(r.name)

    # `x.class` を直した `(Time__sr_v == (t = x.class) ? Time : t)`（HiddenClass#asked_class）の、`t = x.class` から見た全体。値の行き先は全体と同じ
    def asked_whole(w)
      return unless w.is_a?(Prism::LocalVariableWriteNode) && w.name.start_with?(PREFIX) && (args = holder(w)).is_a?(Prism::ArgumentsNode)

      test = @parent[args]
      whole = @parent[test]
      whole if test.is_a?(Prism::CallNode) && test.name == :== && whole.is_a?(Prism::IfNode) && whole.predicate.equal?(test)
    end

    # クラスの値が、名前を見せないところか、名前に戻せるところで使われているか
    def class_value(n)
      par = holder(n)
      return shown(n, "#{text_once(n)}.to_s") if texted?(n) && built_in_text?(n)

      whole = asked_whole(par)
      return class_value(whole) if whole

      case par
      when Prism::ClassNode, Prism::ModuleNode, Prism::RescueNode, Prism::WhenNode, Prism::ConstantPathNode, Prism::InNode, Prism::HashPatternNode, Prism::ArrayPatternNode,
           Prism::AlternationPatternNode, Prism::CapturePatternNode, Prism::FindPatternNode, Prism::CaseNode, Prism::DefinedNode
        return
      when Prism::CallNode
        return if par.receiver.equal?(n)
      when Prism::ArgumentsNode
        c = @parent[par]
        return if c.is_a?(Prism::CallNode) && (CLASS_ARGS.include?(c.name) || (%i[p pp].include?(c.name) && c.receiver.nil?))
      when Prism::StatementsNode
        # 使わない値
        return if space_node?(@parent[par]) || @parent[par].is_a?(Prism::ProgramNode)
      when Prism::ArrayNode
        # `p [x.class, 1]`
        up = @parent[par]
        return if up.is_a?(Prism::ArgumentsNode) && @parent[up].is_a?(Prism::CallNode) && %i[p pp].include?(@parent[up].name)
      end
      @flows = true
    end

    # クラスが変数や引数に入って行き先がわからないとき、何が入っているかわからない値を文字列にするところがあれば、名前が見えることがある
    def hidden_names!
      @nodes.each do |n|
        next if @edits[n] || guarded_text?(n) || @clean&.key?(n)
        next if n.is_a?(Prism::CallNode) && %i[name to_s].include?(n.name) && n.receiver && n.arguments.nil? && identity_asked?(n)
        next text_back(n) if n.is_a?(Prism::CallNode) && TEXT_CALLS.include?(n.name) && n.receiver && !plain?(n.receiver) && (n.name == :join || n.arguments.nil?) && n.block.nil?
        next each_text_back(n) if n.is_a?(Prism::CallNode) && n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode) && [*TEXT_CALLS, :inspect].include?(n.block.expression.unescaped.b.to_sym)
        next if plain?(n)
        # `x.to_s(8)`。クラスの to_s は引数を取らない
        next if n.is_a?(Prism::CallNode) && n.name == :to_s && n.arguments

        text = n.is_a?(Prism::CallNode) && n.receiver && %i[name to_s to_sym join full_message format % << + to_str].include?(n.name) && !plain?(n.receiver) && !@edits[n]
        # `io.puts k` の io は、標準出力かもしれない
        text ||= n.is_a?(Prism::CallNode) && n.receiver && %i[puts print write].include?(n.name) && !n.arguments&.arguments.to_a.all? { |a| plain?(a) }
        raise GiveUp if text || (n.is_a?(Prism::CallNode) && %i[format sprintf printf hash].include?(n.name))
        raise GiveUp if texted?(n) && !@edits[n] && !put_already?(n)
      end
    end

    # `puts` ごと直してあるか
    def put_already?(n) = (h = holder(n)).is_a?(Prism::ArgumentsNode) && @edits.key?(@parent[h])

    # 値のわからないものの to_s・name・join。文字列に出した先の名前が入っているときだけ戻し、ほかは同じ値のまま返す
    def text_back(n)
      raise GiveUp if n.safe_navigation?

      @edits[n] = -> { unhidden(inner(n)) }
    end

    def unhidden(text)
      t = temp
      "((#{t} = ".b + text + ").is_a?(String) && #{t}.include?(\"#{PREFIX}\") ? #{t}#{back} : #{t})".b
    end

    # `xs.map(&:to_s)`
    def each_text_back(n)
      raise GiveUp unless ShownFormPass::ONE_BY_ONE.include?(n.name) && n.receiver && n.arguments.nil? && !heredocs_in?(n) && @nodes.grep(Prism::DefNode).none? { |d| d.name == n.name }

      v = temp
      name = n.block.expression.unescaped
      @edits[n] = -> { "#{text(n.receiver)}#{n.call_operator}#{n.name} { |#{v}| ".b + unhidden("#{v}.#{name}") + " }".b }
    end

    # FilePass・ErrnoPass・IoBufferPass が足した定義の中か。値を文字列にする所（`Files__sr.string`）が、名前の変わったクラスを自分で断る
    def guarded_text?(n)
      if n.is_a?(Prism::CallNode)
        # File のクラスメソッドが受け取るのはパスだけ。リテラルの `<<` は、クラスを文字列にしない
        return true if n.receiver.is_a?(Prism::ConstantReadNode) && %i[File Files__sr Sockets__sr].include?(n.receiver.name)
        return true if %i[<< format sprintf printf].include?(n.name) && n.arguments&.arguments.to_a.all? { |a| plain?(a) }
      end
      return true if n.is_a?(Prism::CallNode) && %I[#{PREFIX}errno_text #{PREFIX}failed].include?(n.name)

      return true if looked_up?(n)

      d = enclosing(n, Prism::DefNode)
      return false if d.nil?
      # ConstLookupPass の関数が文字列にするのは、Symbol か String に絞った名前だけ
      return true if d.name.start_with?("#{PREFIX}lookup_")

      space = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
      return true if space && (space.name == :BufferMemory__sr || { Buffer: :IO, Stat: :File }[space.name]&.then { |up| enclosing(space, Prism::ClassNode)&.name == up })
      # RandomDrawPass の定義のうち、渡されたオブジェクトを文字列にしないもの
      return true if space && %i[Random__sr Random__sr_v].include?(space.name) && !descendants(d).any? { |x| x.is_a?(Prism::CallNode) && x.name == :inspect || x.is_a?(Prism::EmbeddedStatementsNode) && x.slice == "\#{x}" }
      # TimePass の定義が文字列にするのは、数と文字列と、組み込みのクラスの名前だけ（library_sources/time.rb の `x.class` は、どれもその前で x の種類を絞っている。`deconstruct_keys` は絞っていない）
      return true if space && %i[Time__sr Time__sr_v].include?(space.name) && d.name != :deconstruct_keys
      space ? (FilePass.library.key?(space.name) || SocketForms.library.key?(space.name)) && files_library? : d.name == :"#{PREFIX}errno_text"
    end

    # ConstLookupPass の関数に渡す名前の一部か。関数は、出した先の名前（`M__sr_C`）を渡されたら対象外で止まる
    def looked_up?(n)
      while (n = @parent[n])
        case n
        when Prism::EmbeddedStatementsNode, Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode, Prism::StatementsNode, Prism::ParenthesesNode, Prism::ArgumentsNode then next
        when Prism::CallNode
          return true if n.name.start_with?("#{PREFIX}lookup_")
          return false unless %i[+ to_s to_sym upcase downcase capitalize].include?(n.name)
        else return false
        end
      end
      false
    end

    def files_library? = defined?(@files_library) ? @files_library : @files_library = @nodes.grep(Prism::ModuleNode).any? { |m| m.name == :Files__sr }

    # 名前に戻す前の文面（@edits を差し替える前に取っておく）
    def text_once(n)
      e = @edits[n]
      e ? instance_exec(&e) : inner(n)
    end
  end

  # ShownNames の後に include する
  module ValuedPrint
    private

    # `p` の値を使うところでも読めるように、値を変数に入れてから表示する
    def show_p(n)
      as = n.arguments&.arguments || []
      return if as.empty? || as.all? { |a| plain?(a) }
      raise GiveUp if n.block || heredocs_in?(n) || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

      @edits[n] = lambda do
        ts = as.map { [temp, text(_1)] }
        "(#{ts.map { |t, x| "#{t} = (#{x})" }.join("; ")}; puts(#{ts.map { |t, _| "#{t}.inspect#{back}" }.join(", ")}); #{ts.size == 1 ? ts[0][0] : "[#{ts.map(&:first).join(", ")}]"})"
      end
    end
  end

  # クラス・モジュールの中に書いたクラス・モジュールを、トップレベルに出す（docs/decisions/2026-12-23-module-rewrite.md）。
  #
  #   module M; K = 1; class C; def f = K; end; def self.g = C.new; end
  #   M::C.new.f
  #
  #   module M; end; M__sr_K = 1; class M__sr_C; def f = M__sr_K; end; module M; def self.g = M__sr_C.new; end
  #   M__sr_C.new.f
  #
  # 定数の参照は、Ruby と同じ順（書いた場所の外側、祖先、トップレベル）で文面からたどり、出した先の名前に替える。たどれない書き方
  # （`const_get` など）があれば何も書き換えない。2つに分かれたモジュールは、次の ReopenPass が1つにまとめる。
  #
  # クラスの名前が値として見えるところ（`x.class`・`p x`・例外の message など）は、`__sr_` を `::` に戻してから使う。戻せないところに
  # クラスが値として渡るなら書き換えない。捕まえなかった例外の表示に出るクラスの名前だけは、出した先の名前のまま残る。
  class NamespacePass < Pass
    include Prelude
    include ShownNames
    include NamespaceMissing

    # 定数を名前で引く・一覧にする・定義の場所を見るもの
    REFLECTION = /\b(?:const_get|const_set|const_defined\?|constants|const_missing|const_source_location|remove_const|deprecate_constant|private_constant|public_constant|nesting|autoload|eval|binding|ObjectSpace|Marshal|subclasses|included_modules|Ractor|refine|set_temporary_name|backtrace|caller|full_message|detailed_message|YAML|require_relative)(?!\w)/n

    TEXT_EVALS = %w[class_eval module_eval instance_eval].freeze

    # 定数1つ。kind は :space（クラス・モジュール）・:record（Struct.new などの結果）・:value。node は最初の定義、body は本体のノード
    Entity = Struct.new(:path, :kind, :node, :parent, :hoisted, :superclass, :includes) do
      def leaf = path.last
      def space? = kind == :space
    end

    private

    # 文面を渡す `class_eval("…")` などがありうるか。ブロックの中の定数は、書いた場所からたどる
    def text_evals?
      @nodes.of(Prism::CallNode, Prism::SymbolNode).any? do |n|
        next TEXT_EVALS.include?(n.unescaped) if n.is_a?(Prism::SymbolNode)

        TEXT_EVALS.include?(n.name.to_s) && (n.arguments || !n.block.is_a?(Prism::BlockNode))
      end
    end

    def plan
      containers = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| space_node?(n) }
      return unless containers.any? { |n| nested?(n) || n.constant_path.is_a?(Prism::ConstantPathNode) } || @nodes.of(Prism::ConstantPathNode, Prism::ConstantPathWriteNode).any? { |n| rooted?(n) || n.is_a?(Prism::ConstantPathWriteNode) }
      return if code.match?(REFLECTION)
      # 標準ライブラリのクラスを開き直すもの。中のクラスは、このファイルのものとは限らない
      return if @src.b.match?(/\brequire\b[ (]*["']erb["']/n) && containers.any? { |n| n.name == :ERB }
      return if text_evals?
      # フックに渡るクラスは、名前がどこに出るかを追えない。出すのがモジュールだけなら、名前は変わらない
      @flows = hooked = @nodes.grep(Prism::DefNode).any? { |d| HOOKS.include?(d.name) } && containers.any? { |n| n.is_a?(Prism::ClassNode) && (nested?(n) || n.constant_path.is_a?(Prism::ConstantPathNode)) }

      # BasicObject を継承したクラスの中では、`::X` と `X` が違う
      return if @src.include?("BasicObject") && @nodes.grep(Prism::ConstantPathNode).any? { rooted?(_1) }

      @table = {}
      @scopes = {}.compare_by_identity
      @homes = {}.compare_by_identity
      @main = Entity.new([], :space, @root, nil, false, nil, [])
      define(@root, [])
      main_includes
      raise GiveUp unless containers.all? { @homes.key?(_1) }
      raise GiveUp if core_homes_open?

      link
      hoist
      references
      defined_answers
      containers.each { |n| @edits[n] = -> { container_text(n) } if split?(n) }
      @records = @table.any? { |_, e| e.hoisted && e.kind == :record }
      if @table.any? { |_, e| e.hoisted && e.kind != :value }
        raise GiveUp if odd_class_texts?

        # レシーバのない `name` などは、クラス自身の名前のことがある（モジュールだけを出したなら、名前の変わったクラスはない）
        own = @table.any? { |_, e| e.hoisted && e.kind != :value && !e.node.is_a?(Prism::ModuleNode) } ? @nodes.grep(Prism::CallNode).select { |n| (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && SHOWN.include?(n.name) && n.arguments.nil? && !own_name?(n) } : []
        selves = @nodes.grep(Prism::SelfNode).select { |n| hoisted_self?(n) }
        # `self` を値として使えば、行き先がわからない
        @flows = true if selves.any? { |n| !((c = @parent[n]).is_a?(Prism::CallNode) && c.receiver.equal?(n)) }
        names
        own.each { |n| name_back(n) unless @edits[n] }
        # 名前の変わったクラスの self を読んでよい印（harness/ast_class_body.rb の class_self が見る）
        defs = [("def #{NAMES_BACK} = nil;" if own.any? || selves.any? || hooked), (puts_definition if @puts)].compact
        prepend_definitions { defs.join(" ") } if defs.any?
      end
    rescue GiveUp
      @edits.clear
    end

    NAMES_BACK = "#{PREFIX}names_back"

    # 出したクラスを指しうる self か（クラスの本体と、出したクラスから呼べる関数の中）
    def hoisted_self?(n)
      # `def self.f` と `class << self` の self は、書いた形でしかない
      return false if (up = @parent[n]).is_a?(Prism::DefNode) && up.receiver.equal?(n) || up.is_a?(Prism::SingletonClassNode) || outer_self?(n)
      return false if hoisted_classes.empty?
      return true if enclosing(n, Prism::BlockNode, Prism::LambdaNode) && code.match?(SELF_BLOCKS)

      case d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode)
      when Prism::ClassNode then @homes[d].hoisted
      when Prism::DefNode then hoisted_receiver?(d)
      else false
      end
    end

    # self を替えて動くブロックを受け取るもの
    SELF_BLOCKS = /\b(?:instance_eval|instance_exec|class_eval|class_exec|module_eval|module_exec|define_method|define_singleton_method|Class\.new)\b/n
    # クラスそのものも、ここに足したメソッドを受け継ぐ
    ABOVE_CLASSES = %i[Class Module Object Kernel BasicObject].freeze

    def hoisted_classes = @hoisted_classes ||= @table.each_value.select { |e| e.hoisted && e.kind != :value && !e.node.is_a?(Prism::ModuleNode) }

    # 出したクラスが、関数 d を自分の関数として呼べるか
    def hoisted_receiver?(d)
      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
      return true if c.nil? || ABOVE_CLASSES.include?(c.name) || d.receiver && !d.receiver.is_a?(Prism::SelfNode)
      return code.match?(/\bextend\b|\bsingleton_class\b|\bclass\s*<</n) && !d.receiver if c.is_a?(Prism::ModuleNode)

      singleton_def?(d) && hoisted_classes.any? { |e| below?(e, @homes[c]) }
    end

    def below?(e, up, seen = [])
      return true if e.equal?(up)
      return false if e.nil? || seen.any? { _1.equal?(e) }
      # `class C < f(B)` の上は、文面からは決まらない
      return true if e.superclass.nil? && e.node.is_a?(Prism::ClassNode) && e.node.superclass.is_a?(Prism::CallNode)

      below?(e.superclass, up, [*seen, e])
    end

    def show_call(n, own)
      # クラスを並べた配列（答えは、後の ClassTreePass が出した先の名前で書く）と、owner や receiver でクラスが取れる値
      @flows = true if %i[ancestors method instance_method].include?(n.name)
      super
    end

    def texted_call?(c) = super || c.is_a?(Prism::CallNode) && c.receiver.nil? && c.name == :warn

    def plain?(n) = !(n.is_a?(Prism::SelfNode) && hoisted_self?(n)) && super

    def name_back(n)
      raise GiveUp if n.block || n.safe_navigation?

      @edits[n] = -> { unhidden(inner(n)) }
    end

    # 出力先のオブジェクトを使うファイルか。`io << k` は k を文字列にする。IoBufferPass が IO::Buffer のために足した `class IO` は、数えない
    STREAMS = /\$(?:std|>)|\bSTD(?:IN|OUT|ERR)\b|(?<!class )IO\b(?!::Buffer)|class IO\b(?!; def __sr_library = nil; class Buffer)|\b(?:File|Tempfile|Dir|Socket|TCP\w+|UNIX\w+|popen|pipe|open)\b/n
    # 幅のある `%-10s` は、名前を戻すと詰める数が変わる
    WIDE = /%(?:<\w+>)?[-+ 0#]*[\d*.][\d*.]*(?:<\w+>)?[sp]|%[-+ 0#.\d*]*\z/n

    # クラスが入っているかもしれない値を文字列にするところは、文字列にしてから名前を戻す
    def hidden_names!
      @nodes.each do |n|
        next if guarded_text?(n)

        if n.is_a?(Prism::CallNode) && !@edits[n]
          if %i[puts print].include?(n.name) && texted_call?(n)
            put_back(n)
          # 名前から作る Symbol は、名前を戻した後の文字列から作る。`x % 3` は、クラスを渡していない
          elsif n.name == :<< && !code.match?(STREAMS) || %i[+ to_sym].include?(n.name) || n.name == :% && (n.arguments&.arguments || []).all? { plain?(_1) }
            @clean ||= {}.compare_by_identity
            @clean[n] = true
          elsif n.receiver && n.name == :% && !n.receiver.is_a?(Prism::IntegerNode) && !n.receiver.is_a?(Prism::FloatNode) && !(n.arguments&.arguments || []).all? { plain?(_1) } || n.receiver.nil? && %i[format sprintf].include?(n.name)
            raise GiveUp if @nodes.of(Prism::StringNode).any? { |s| s.unescaped.b.gsub("%%", "").match?(WIDE) }

            @edits[n] = -> { unhidden(inner(n)) }
          end
        end
        piece_back(n) if n.is_a?(Prism::EmbeddedStatementsNode)
      end
      super
    end

    # `puts x`。配列は要素ごとに書くので、関数にする
    def put_back(n)
      as = n.arguments&.arguments || []
      return if as.all? { plain?(_1) }
      raise GiveUp if n.block || !built_in_text?(as[0]) || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(a) }
      raise GiveUp if n.receiver && !(n.receiver.is_a?(Prism::GlobalVariableReadNode) && n.receiver.name != :$stderr)
      # `puts x` は、x に to_ary を尋ねる
      raise GiveUp if n.name == :puts && code.match?(/\b(?:to_ary|method_missing)\b/n)

      (@puts ||= {})[n.name] ||= "#{PREFIX}#{n.name}_#{@counter.n += 1}"
      @edits[n] = -> { "#{@puts[n.name]}([".b + as.map { text(_1) }.join(", ".b) + "])".b }
    end

    def puts_definition
      x, s = temp, temp
      one = "(#{s} = \"\#{#{x}}\").include?(\"#{PREFIX}\") ? #{s}#{back} : #{s}"
      @puts.map do |name, f|
        next "def #{f}(xs) = xs.each { |#{x}| print(#{one}) }.then { nil };" if name == :print

        "def #{f}(xs); return puts if xs.empty?; xs.each { |#{x}| if #{x}.is_a?(Array); #{f}(#{x}) unless #{x}.empty?; else; puts(#{one}); end }; nil; end;"
      end.join(" ")
    end

    # `"#{x}"`
    def piece_back(n)
      return if n.statements.nil? || plain?(last = n.statements.body.last) || last.is_a?(Prism::CallNode) && @edits[last]
      return if n.statements.body.size == 1 && class_value?(last)
      raise GiveUp if n.statements.body.size > 1 || heredocs_in?(last)

      old = @edits[last]
      value = -> { old ? instance_exec(&old) : inner(last) }
      # クラスの関数の self は、文字列ではない
      return @edits[last] = -> { unhidden("\"\#{".b + instance_exec(&value) + "}\"".b) } if last.is_a?(Prism::SelfNode) && enclosing(last, Prism::DefNode)&.receiver.is_a?(Prism::SelfNode)

      # String は、もう1度式展開に入れると、バイト列の文字列が UTF-8 になる
      v = temp
      @edits[last] = -> { unhidden("((#{v} = ".b + instance_exec(&value) + ").is_a?(String) ? #{v} : \"\#{#{v}}\")".b) }
    end

    # インスタンスメソッドの中の `name` で、このファイルの def か attr_reader が定義するもの
    def own_name?(n)
      d = enclosing(n, Prism::DefNode)
      return false if d.nil? || singleton_def?(d)

      m = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
      extended = @nodes.grep(Prism::CallNode).any? { |c| c.name == :extend && (c.arguments&.arguments || []).any? { |a| (a.is_a?(Prism::SelfNode) && enclosing(c, Prism::ModuleNode).equal?(m)) || (a.respond_to?(:name) && a.name == m&.name) } }
      return false if m.nil? || (m.is_a?(Prism::ModuleNode) && extended)

      @nodes.of(Prism::DefNode, Prism::CallNode).any? do |x|
        (x.is_a?(Prism::DefNode) && x.receiver.nil? && x.name == n.name) ||
          (x.is_a?(Prism::CallNode) && %i[attr_reader attr_accessor].include?(x.name) && (x.arguments&.arguments || []).any? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped == n.name.to_s })
      end
    end

    def rooted?(n) = n.is_a?(Prism::ConstantPathNode) && n.parent.nil? && n.name != :ARGV

    def nested?(n) = !enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?

    def record?(v)
      v.is_a?(Prism::CallNode) && v.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[v.name] == v.receiver.name
    end

    # --- 定数の表 ---

    # node の下をたどり、定数の定義を表に入れ、ノードごとの書いた場所（内側から）を覚える
    def define(node, scopes)
      @scopes[node] = scopes
      case node
      when Prism::ClassNode, Prism::ModuleNode then define_space(node, scopes)
      when Prism::ConstantWriteNode
        # メソッドの外の文として書いた代入だけ
        raise GiveUp unless statement_of_space?(node) || scopes.empty?
        add(scopes.first || [], node.name, record?(node.value) ? :record : :value, node)
        define(node.value, scopes)
      when Prism::ConstantPathWriteNode
        path = static_path(node.target)
        raise GiveUp unless scopes.empty?
        raise GiveUp if path.nil? || path.size < 2
        # `A = 7` の後の `A::C = 1` は TypeError
        raise GiveUp if @table[path[0..-2]]&.kind == :value
        add(path[0..-2], path.last, record?(node.value) ? :record : :value, node)
        node.compact_child_nodes.each { define(_1, scopes) }
      when Prism::ConstantTargetNode, Prism::ConstantPathTargetNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode,
           Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode
        raise GiveUp
      else node.compact_child_nodes.each { define(_1, scopes) }
      end
    end

    def define_space(node, scopes)
      raise GiveUp unless statement_of_space?(node) && (node.body.nil? || node.body.is_a?(Prism::StatementsNode))

      cp = node.constant_path
      if cp.is_a?(Prism::ConstantReadNode)
        home = scopes.first || []
        path = home + [cp.name]
      else
        # `class A::B`・`class ::B`: A は書いた場所からたどる
        full = static_path(cp) or raise GiveUp
        path = cp.parent && scopes.any? && (outer = find_outer(full.first, scopes)) ? outer + full.drop(1) : full
        home = path[0..-2]
        raise GiveUp unless home.empty? || %i[space record].include?(@table[home]&.kind) || core_home?(home)
        # `A` が祖先の定数のことがある
        raise GiveUp if cp.parent && scopes.any? { |s| @table[s].superclass || @table[s].includes.any? }
      end
      # Object の中の定数はトップレベルの定数
      raise GiveUp if [%i[Object], %i[Kernel], %i[BasicObject]].include?(home)
      # `class Thread; class Mutex` は、組み込みの Thread::Mutex を開く。ほかの書き換えが置いた定義（placed?）ならよい
      raise GiveUp if core_const?(home, path.last) && !placed?(home) && !own_part_only?(node, path)
      e = add(home, path.last, :space, node)
      # 開き直しで違う superclass を書くと TypeError になる
      raise GiveUp if node.is_a?(Prism::ClassNode) && node.superclass && !e.node.equal?(node)
      @homes[node] = e
      @scopes[cp] = scopes
      cp.compact_child_nodes.each { define(_1, scopes) }
      if node.is_a?(Prism::ClassNode) && node.superclass
        # `class Child < self` の self は、書いた場所のクラス
        raise GiveUp if descendants(node.superclass).any?(Prism::SelfNode) && !(outer_self?(node.superclass) && scopes.any? && @table[scopes.first].node.is_a?(Prism::ClassNode))

        define(node.superclass, scopes)
        e.superclass ||= [node.superclass, scopes]
      end
      (node.body&.body || []).each do |s|
        define(s, [path] + scopes)
        next unless s.is_a?(Prism::CallNode) && %i[include prepend].include?(s.name) && s.receiver.nil?

        (s.arguments&.arguments || []).each { |a| e.includes << [a, [path] + scopes] }
      end
    end

    # 組み込みのクラス・モジュール `A::B` を開くもので、足した関数と定数のほかを、このファイルがどこでも使わないか。使わなければ、別の
    # クラスにしても同じに動く
    def own_part_only?(node, path)
      home, leaf = path[-2], path[-1]
      return false unless path.size == 2 && core_value(path).instance_of?(node.is_a?(Prism::ClassNode) ? Class : Module) && !(node.is_a?(Prism::ClassNode) && node.superclass)

      body = node.body&.body || []
      return false unless body.all? { |s| s.is_a?(Prism::ConstantWriteNode) ? constant?(s.value) : own_function?(s, body) }

      functions = body.grep(Prism::DefNode).map(&:name)
      written = body.grep(Prism::ConstantWriteNode).map(&:name)
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).all? do |n|
        up = @parent[n]
        next true if space_node?(up) && up.constant_path.equal?(n)

        under = up.is_a?(Prism::ConstantPathNode) && up.parent.equal?(n)
        case n.name
        when home then under
        when leaf then under ? written.include?(up.name) : n.is_a?(Prism::ConstantPathNode) && (named_other?(n, home) || seen_as_name?(n, up, functions))
        else !written.include?(n.name) || n.is_a?(Prism::ConstantPathNode) && static_path(n)&.at(-2) == leaf
        end
      end
    end

    # `T::B` のような、A の中でない B
    def named_other?(n, home) = n.parent && (up = static_path(n.parent)) && up.last != home

    # 名前を表示するか、同じものかを比べるか、足した関数を呼ぶだけの所か
    def seen_as_name?(n, up, functions)
      c = up.is_a?(Prism::ArgumentsNode) ? @parent[up] : up
      return false unless c.is_a?(Prism::CallNode)

      up.equal?(c) ? c.receiver.equal?(n) && [:==, *functions].include?(c.name) : c.name == :== || %i[p puts].include?(c.name) && c.receiver.nil?
    end

    # self・定数・super を使わず、ほかに呼ぶのも足した関数だけの `def self.f`
    def own_function?(d, body)
      return false unless d.is_a?(Prism::DefNode) && d.receiver.is_a?(Prism::SelfNode) && !HOOKS.include?(d.name)

      names = body.grep(Prism::DefNode).map(&:name)
      descendants(d).none? do |x|
        x.is_a?(Prism::SelfNode) && !x.equal?(d.receiver) || x.is_a?(Prism::ConstantReadNode) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) ||
          x.is_a?(Prism::CallNode) && x.receiver.nil? && !names.include?(x.name) && !%i[p puts].include?(x.name)
      end
    end

    # トップレベルの文に書いた `include M`
    def main_includes
      tops = @root.statements.body
      @nodes.of(Prism::CallNode).each do |c|
        next unless c.name == :include && (c.receiver.nil? && enclosing(c, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? || c.receiver && c.receiver.slice.delete_prefix("::") == "Object")

        # いつ入るかわからない
        raise GiveUp unless tops.any? { _1.equal?(c) }

        (c.arguments&.arguments || []).each { |a| @main.includes << [a, []] }
      end
    end

    # `class String::Helper` の String のような、このファイルが開いていない組み込みのクラスか
    def core_home?(home) = home.size == 1 && !@table.key?(home) && CORE_NAMES.include?(home[0]) && Object.const_defined?(home[0]) && Object.const_get(home[0]).is_a?(Module)

    # 組み込みのクラス home の中に `class IO::Buffer` と作る名前を、`IO::Buffer` と書くか、`class IO` の本体の中で読むだけか
    def spelled_out?(home)
      leaves = @table.each_value.select { |e| e.parent == home }.map(&:leaf)
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| leaves.include?(n.name) }.all? do |n|
        next n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == home[0] if n.is_a?(Prism::ConstantPathNode)

        k = @parent[n]
        k = @parent[k] while k && !((k.is_a?(Prism::ClassNode) || k.is_a?(Prism::ModuleNode)) && k.constant_path.slice == home[0].to_s)
        !k.nil?
      end
    end

    # 組み込みのクラスに足した定数が、書いた `String::Helper` のほか（String を継承したクラスの中の `Helper` など）からも見えうるか
    def core_homes_open?
      homes = @table.each_value.map(&:parent).uniq.select { |h| h.size == 1 && CORE_NAMES.include?(h[0]) && Object.const_defined?(h[0]) && @homes.each_key.any? { |c| c.constant_path.is_a?(Prism::ConstantPathNode) && @homes[c].parent == h } }
      homes = homes.reject { |h| spelled_out?(h) }
      return false if homes.empty?

      used = @table.keys.select { |path| path.size == 1 }.map(&:first)
      used |= @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| (up = @parent[n]).is_a?(Prism::ClassNode) && up.superclass.equal?(n) || up.is_a?(Prism::ArgumentsNode) && @parent[up].is_a?(Prism::CallNode) && %i[include extend prepend send new].include?(@parent[up].name) }.map(&:name)
      used.any? { |k| CORE_NAMES.include?(k) && Object.const_defined?(k) && (m = Object.const_get(k)).is_a?(Module) && homes.any? { |h| m.ancestors.include?(Object.const_get(h[0])) } }
    end

    def find_outer(name, scopes) = scopes.map { _1 + [name] }.find { @table[_1] }

    # クラス・モジュールの本体か、トップレベルに直接書いた文か
    def statement_of_space?(node)
      par = @parent[@parent[node]]
      @parent[node].is_a?(Prism::StatementsNode) && (par.is_a?(Prism::ProgramNode) || space_node?(par))
    end

    def add(home, name, kind, node)
      old = @table[home + [name]]
      raise GiveUp if old && !(old.kind == kind && kind == :space) && !(old.kind == :record && kind == :space)

      old || @table[home + [name]] = Entity.new(home + [name], kind, node, home, false, nil, [])
    end

    # `A::B::C` の名前の並び。定数だけでできていなければ nil
    def static_path(n)
      case n
      when Prism::ConstantReadNode then [n.name]
      when Prism::ConstantPathNode
        return [n.name] if n.parent.nil?
        (up = static_path(n.parent)) && up + [n.name]
      end
    end

    # 祖先をたどれるように、superclass と include を定義の行き先に替える。Ruby と同じく書いた順に決めるので、前に決まった祖先の定数も見える
    def link
      jobs = [@main, *@table.values].flat_map do |e|
        out = e.includes.map { |a, s| [a, s, e, :include] }
        out << [*e.superclass, e, :superclass] if e.superclass
        e.superclass = nil
        e.includes = []
        out
      end
      @linked = {}.compare_by_identity
      @mixins = Hash.new { |h, k| h[k] = [] }.compare_by_identity
      jobs.sort_by { |a, *| a.location.start_offset }.chunk_while { |a, b| @parent[a[0]].equal?(@parent[b[0]]) }.each do |group|
        # `include A, B` は B から入る
        found = group.map { |a, s, *| @linked[a] = target(a, s) }
        group.zip(found).reverse_each do |(a, _, e, kind), t|
          @mixins[e] << a if kind == :include
          next if t.nil?

          t = aliased(t) || t
          kind == :superclass ? e.superclass = t : e.includes.unshift(t)
        end
      end
    end

    # `class Child < self` の self か
    def outer_self?(n) = n.is_a?(Prism::SelfNode) && (up = @parent[n]).is_a?(Prism::ClassNode) && up.superclass.equal?(n)

    def target(node, scopes, inherit: true, at: node)
      return resolve(node, scopes, inherit:, at:) if node.is_a?(Prism::ConstantReadNode) || node.is_a?(Prism::ConstantPathNode)

      @table[scopes.first] if outer_self?(node)
    end

    # 定数の参照の行き先（表にないもの、組み込みの定数などは nil）。inherit: false なら祖先の定数は探さない（祖先を決めるときに使う）。
    # at は、参照を読むところ
    def resolve(node, scopes, inherit: true, at: node)
      if node.is_a?(Prism::ConstantReadNode)
        scopes.each_with_index do |s, i|
          e = made(s + [node.name], at) or next
          raise GiveUp if later?(e, at) && [*scopes.drop(i + 1), []].any? { |t| @table.key?(t + [node.name]) }

          return e
        end
        return (inherit && scopes.first && inherited_const(@table[scopes.first], node.name, at)) || top_const(node.name, at, inherit)
      end
      return top_const(node.name, at, inherit) if node.parent.nil?

      up = target(node.parent, scopes, inherit:, at:)
      return top_const(node.name, at, inherit) if up.nil? && object?(node.parent)
      return made(static_path(node), at) if up.nil? && (home = static_path(node.parent)) && core_home?(home)

      up = aliased(up) || up
      up && up.kind != :value ? made(up.path + [node.name], at) || (inherit ? inherited_const(up, node.name, at) : nil) : nil
    end

    # トップレベルの定数。`include M` をトップレベルに書けば、M の定数もどこからでも見える
    def top_const(name, at, inherit)
      made([name], at) || (inherit && !@main.includes.empty? ? inherited_const(@main, name, at) : nil)
    end

    # 組み込みの Object そのものの名前か
    def object?(n) = static_path(n) == [:Object] && @table.none? { |p, _| p.last == :Object }

    # 定数 path。at を読むときにまだないとわかれば nil
    def made(path, at)
      e = @table[path] or return
      e if !in_order?(at) || made_at(e) <= at.location.start_offset
    end

    # メソッドなどの中の at が、e のできる前にも動きうるか。外側に同じ名前があれば、それまではそちらを読む
    def later?(e, at) = !in_order?(at) && made_at(e) > at.location.start_offset

    # e ができる位置。代入は右辺を計算した後、クラスは superclass を読んだ後
    def made_at(e)
      n = e.node
      (n.is_a?(Prism::ClassNode) && n.superclass || (space_node?(n) ? n.constant_path : n)).location.end_offset
    end

    # ファイルを上から読むときに、書いた場所で1度だけ動くか
    def in_order?(n)
      (@in_order ||= {}.compare_by_identity).fetch(n) { @in_order[n] = !code.match?(/\bretry\b/n) && enclosing(n, *LATER).nil? }
    end

    LATER = [Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode].freeze

    # `Alias = M::C` の Alias の、このファイルのクラス・モジュール。別名でなければ nil
    def aliased(e, seen = [])
      return if e.nil? || e.kind != :value || seen.include?(e)

      v = e.node.value
      return unless v.is_a?(Prism::ConstantReadNode) || v.is_a?(Prism::ConstantPathNode)

      to = resolve(v, @scopes[v])
      to.nil? || to.kind != :value ? to : aliased(to, [*seen, e])
    end

    # n を読むときには、別名 e の代入が動いているか
    def alias_made?(e, n) = in_order?(n) || settled?(e.node, n)

    def inherited_const(e, name, at, seen = {})
      # 同じモジュールに何本もの道で着くので、調べたものは全体で覚える
      return nil if e.nil? || seen[e.path]

      seen[e.path] = true
      [*e.includes, e.superclass].compact.each do |u|
        found = made(u.path + [name], at) || inherited_const(u, name, at, seen)
        return found if found
      end
      nil
    end

    # --- 出すものを決める ---

    # 中にクラス・モジュールを持つところの定数は全部出す（定義の順を変えないため）。値だけの定数は `M::K` のまま読める
    def hoist
      inner = @table.values.select { |e| e.kind != :value && !e.parent.empty? }
      homes = inner.map(&:parent).uniq
      @table.each_value do |e|
        e.hoisted = !e.parent.empty? && (homes.include?(e.parent) || e.node.is_a?(Prism::ConstantPathWriteNode))
      end
      @table.each_value { |e| movable!(e) if e.hoisted && e.kind != :space }
      raise GiveUp if @nodes.grep(Prism::ConstantPathNode).any? { |n| n.parent && static_path(n).nil? && @table.any? { |p, e| e.hoisted && p.last == n.name } }
    end

    # 本体の外で計算しても同じ値になる定数か（self・クラスのメソッド・ローカル変数・クラス変数を使わず、クラスの別名でもない）
    def movable!(e)
      v = e.node.value
      return plain_constant!(e, v) if v.is_a?(Prism::ConstantReadNode) || v.is_a?(Prism::ConstantPathNode)

      descendants(v).each do |n|
        raise GiveUp if n.is_a?(Prism::SelfNode) && enclosing(n, Prism::DefNode).nil?
        raise GiveUp if n.class.name.match?(/ClassVariable|InstanceVariable/) && enclosing(n, Prism::DefNode).nil?
        raise GiveUp if n.is_a?(Prism::ClassVariableReadNode) || n.is_a?(Prism::YieldNode) || CVARS.any? { n.is_a?(_1) }
        raise GiveUp if n.is_a?(Prism::LocalVariableReadNode) && outer_local?(n, v)
        next unless n.is_a?(Prism::CallNode)

        raise GiveUp if n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && %i[Class Module].include?(n.receiver.name)
        # レシーバなしの呼び出しは、モジュールの関数のことがある
        raise GiveUp if n.receiver.nil? && enclosing(n, Prism::DefNode).nil? && (n.variable_call? || @nodes.grep(Prism::DefNode).any? { |d| d.name == n.name } || !Kernel.private_method_defined?(n.name))
      end
    end

    # `X = Float::INFINITY`・`X = Y` のように、値がわかる定数か。クラス・モジュールの別名は、このファイルのものか、組み込みのもの
    def plain_constant!(e, v)
      return if aliased(e)

      path = static_path(v) or raise GiveUp
      found = resolve(v, @scopes[v])
      return if found && found.kind == :value && !found.equal?(e) && (constant?(found.node.value) || core_alias(found))
      raise GiveUp if found || @table.key?(path.first(1)) || !CORE_NAMES.include?(path[0])

      value = core_value(path) or raise GiveUp
      raise GiveUp if value.is_a?(Module) && !core_alias(e)
    end

    # 組み込みの定数 path の値。なければ nil
    def core_value(path) = path.reduce(Object) { |m, k| m.is_a?(Module) && m.const_defined?(k, false) && !m.autoload?(k, false) ? m.const_get(k, false) : (return nil) }

    # `Error = ArgumentError` の Error の、組み込みのクラスの名前。このファイルに同じ名前の定数があれば nil
    def core_alias(e, seen = [])
      return if e.kind != :value || seen.include?(e) || !(v = e.node.value).is_a?(Prism::ConstantReadNode) && !v.is_a?(Prism::ConstantPathNode)

      found = resolve(v, @scopes[v])
      return core_alias(found, [*seen, e]) if found

      path = static_path(v)
      path.join("::") if path && CORE_NAMES.include?(path[0]) && @table.none? { |p, _| p.last == path[0] } && core_value(path).is_a?(Module)
    end

    CVARS = [Prism::ClassVariableReadNode, Prism::ClassVariableWriteNode, Prism::ClassVariableTargetNode, Prism::ClassVariableOperatorWriteNode,
             Prism::ClassVariableOrWriteNode, Prism::ClassVariableAndWriteNode].freeze

    # n が、式 v の外のローカル変数か（v の中のブロックより depth が大きい）
    def outer_local?(n, v)
      depth = 0
      x = n
      until x.equal?(v)
        x = @parent[x]
        depth += 1 if x.is_a?(Prism::BlockNode) || x.is_a?(Prism::LambdaNode)
      end
      n.depth >= depth
    end

    # 値が出したクラスの定数か、`x.class`・`x.superclass`
    def class_value?(n)
      case n
      when Prism::ConstantReadNode, Prism::ConstantPathNode
        return false if @parent[n].is_a?(Prism::ConstantPathNode)
        e = resolve(n, @scopes[n])
        e = aliased(e) || e
        !e.nil? && e.hoisted && e.kind != :value
      else false
      end
    end

    # 名前のない Struct などの仮の名前（`Class__sr_1`）と、代わりのクラス（`Time__sr_v`）は、前の段が付けた表示の直しが探すので、変えない
    def back
      raise GiveUp if code.include?("Class#{PREFIX}") && @table.any? { |path, e| e.hoisted && path[0..-2].any? { |x| x.end_with?("Class") } }

      kept = [("Class#{PREFIX}" if code.include?("Class#{PREFIX}")), *STAND_INS.select { code.include?(_1) }].compact
      hidden = kept.map { _1.sub("__", "_:") }
      [*kept.zip(hidden), [PREFIX, "::"], *hidden.zip(kept)].map { |from, to| ".gsub(\"#{from}\", \"#{to}\")" }.join
    end

    # 組み込みのクラスの代わりに入れるクラスの名前
    STAND_INS = %W[Time#{PREFIX}v Random#{PREFIX}v Range#{PREFIX}v].freeze

    def final(e) = e.hoisted ? e.path.join(PREFIX) : e.path.join("::")

    def references
      @nodes.of(Prism::ConstantWriteNode, Prism::ConstantPathWriteNode, Prism::ConstantReadNode, Prism::ConstantPathNode).each do |n|
        case n
        when Prism::ConstantWriteNode
          e = @table[(@scopes[n].first || []) + [n.name]]
          @edits[n] = -> { "#{final(e)} = #{text(n.value)}" } if e.hoisted
        when Prism::ConstantPathWriteNode
          @edits[n] = -> { "#{final(@table[static_path(n.target)])} = #{text(n.value)}" }
        when Prism::ConstantReadNode, Prism::ConstantPathNode then reference(n)
        end
      end
      @nodes.of(Prism::SelfNode).each { |n| (e = target(n, @scopes[n])) && @edits[n] = -> { final(e) } if outer_self?(n) }
    end

    def reference(n)
      par = @parent[n]
      # 大きい方の `A::B` で書き換える。定義の名前は container_text が書く
      return if par.is_a?(Prism::ConstantPathNode) || par.is_a?(Prism::ConstantPathWriteNode) || (space_node?(par) && par.constant_path.equal?(n))
      # `defined?(X)` は、値を読まない
      return if enclosing(n, Prism::DefinedNode)

      scopes = @scopes[n]
      # 組み込みのモジュールの中では、そのモジュールの定数（`module Math` の中の PI）が、外の同じ名前の定数より先に見つかる
      raise GiveUp if n.is_a?(Prism::ConstantReadNode) && scopes.any? { core_const?(_1, n.name) && !placed?(_1) }

      return if missing_reference(n, scopes)

      new = reference_text(n, scopes)
      @edits[n] = -> { new } unless new == n.slice
    end

    def reference_text(n, scopes)
      e = resolve(n, scopes)
      raise GiveUp if unsettled?(n, scopes, e)
      # `::X` は `X` と書くので、中や祖先に残る同じ名前の定数があれば、そちらになる
      raise GiveUp if rooted?(n) && scopes.any? && [@table[scopes.first + [n.name]], inherited_const(@table[scopes.first], n.name, n)].any? { |x| x && !x.hoisted }
      if e.nil?
        if n.is_a?(Prism::ConstantPathNode)
          return n.slice if static_path(n).nil? || library_const?(n)
          # 行き先のわからない定数（const_missing・条件つきの include など、NameError になるもの）
          raise GiveUp if n.parent && target(n.parent, scopes)
          raise GiveUp if n.parent.nil? && !CORE_NAMES.include?(n.name)
          # トップレベルの `::X`
          raise GiveUp if n.parent.nil? && scopes.any? { |s| (x = @table[s + [n.name]]) && !x.hoisted }
          return n.name.to_s if n.parent.nil?
          # 組み込みのクラスにこのファイルで足した定数は、どこで足したかを追わない
          raise GiveUp unless builtin_const?(static_path(n))
          return file_flag(n) if file_flag(n)

          return "#{reference_text(n.parent, scopes)}::#{n.name}"
        end
        # ARGV などは、このファイルが定義していなければ、どこに書いても組み込みのもの
        raise GiveUp unless CORE_NAMES.include?(n.name) || %i[ARGV ENV STDIN STDOUT STDERR].include?(n.name) || library_const?(n) || n.name.to_s.include?(PREFIX)

        return n.name.to_s
      end
      raise GiveUp if early?(n, e) || through_unmade_alias?(n, scopes)
      to = alias_text(n, scopes, e)
      return to if to
      # 自分の本体の定数は、書いたとおりの名前で読める
      return n.name.to_s if n.is_a?(Prism::ConstantReadNode) && !e.hoisted && (e.parent.empty? || e.parent == scopes.first)

      e.parent.empty? || e.hoisted ? final(e) : "#{final(@table[e.parent])}::#{e.leaf}"
    end

    # `Alias::X` の Alias が、n を読むときにまだないことがあるか
    def through_unmade_alias?(n, scopes)
      return false unless n.is_a?(Prism::ConstantPathNode) && n.parent && (up = target(n.parent, scopes, at: n))

      aliased(up) && !alias_made?(up, n) || through_unmade_alias?(n.parent, scopes)
    end

    # 別名 e の代わりに書く、クラスの名前。別名のままにするなら nil
    def alias_text(n, scopes, e)
      return unless e.kind == :value && alias_made?(e, n)

      to = aliased(e)
      return (core_alias(e) if e.hoisted) if to.nil?
      # 中や祖先に残る同じ名前の定数があれば、そちらになる
      return if to.parent.empty? && scopes.any? && (scopes.any? { |s| @table[s + [to.leaf]]&.then { |x| !x.hoisted } } || inherited_const(@table[scopes.first], to.leaf, n)&.then { |x| !x.hoisted })

      to.parent.empty? || to.hoisted ? final(to) : "#{final(@table[to.parent])}::#{to.leaf}"
    end

    # `IO::RDONLY`・`File::Constants::CREAT` の数。FilePass は、中のクラスに `File` という名前があるファイルを読まない
    def file_flag(n) = n.name.match?(/\A[A-Z_]+\z/) && %i[IO File].include?(static_path(n)[0]) && Object.const_get(static_path(n).join("::")).then { |v| v.to_s if v.is_a?(Integer) }

    # path が組み込みのクラス・モジュールで、Object の定数でない name を（祖先からでも）持つか
    # ErrnoPass の `Errno` と、IoBufferPass の `IO::Buffer` を入れる IO と、FilePass の `File::Stat` を入れる File と、ProcessPass の Process か。組み込みのものは残っていない
    def placed?(path) = %i[Errno IO File Process].include?(path.first) && @table[path.first(1)]&.node&.slice.to_s.match?(/def (?:self\.)?#{PREFIX}library/)

    def core_const?(path, name)
      return false unless CORE_NAMES.include?(path.first) && builtin_const?(path) && (m = path.reduce(Object) { _1.const_get(_2) }).is_a?(Module)

      (m.ancestors - Object.ancestors).any? { _1.const_defined?(name, false) }
    end

    def builtin_const?(path)
      # `IO::RDONLY` は、IO が include した File::Constants のもの。`IO::String` は Object の定数を見ない
      path.reduce(Object) do |m, k|
        return false unless m.is_a?(Module) && (m.equal?(Object) || (m.ancestors - Object.ancestors + [m]).any? { _1.const_defined?(k, false) }) && m.const_defined?(k)

        m.const_get(k)
      end
      true
    end

    # メソッドの外で、定義より前に読んでいるか（Ruby は外側の同じ名前の定数を探すか、NameError になる）。`class A < A` の親は A を定義する前に読む
    def early?(n, e)
      return false unless enclosing(n, Prism::DefNode).nil?

      e.node.location.start_offset > n.location.start_offset || (e.node.is_a?(Prism::ClassNode) && e.node.superclass && descendants(e.node.superclass).include?(n))
    end

    # 参照の行き先が、読むときと、ファイルを読み終わったあととで違いうるか
    def unsettled?(n, scopes, e)
      return true if @linked.key?(n) && !@linked[n].equal?(e)

      borrowed = !resolve(n, scopes, inherit: false).equal?(e)
      # 動くかどうかが決まらない include があれば、祖先から見える別の定数が先に見つかることがある
      return true if stray_mixins? && !(n.is_a?(Prism::ConstantReadNode) && e && scopes.include?(e.parent)) && @table.any? { |p, x| p.last == n.name && !x.equal?(e) && !x.parent.empty? }

      # 祖先の定数なら、あとの include で先に見つかるものが変わる
      mixins = borrowed ? ancestry([@main, *[scopes.first, static_path(n)&.slice(0..-2)].compact.filter_map { @table[_1] }]).flat_map { @mixins[_1] } : []
      if enclosing(n, Prism::DefNode).nil?
        mixins.any? { |a| a.location.start_offset > n.location.start_offset }
      else
        same = e && (CORE_NAMES.include?(e.leaf) || (own_member?(n, scopes, e) ? static_path(n)[0..-2] : [e.leaf]).any? { |k| @table.count { |path, _| path.last == k } > 1 })
        # まだないときの NameError の文面には、読んだところのクラスの名前が入る（書き換えが入れたクラスは、読む前に必ずある）
        same ||= e && scopes.first && !scopes.first.empty? && e.parent != scopes.first && !e.leaf.match?(MADE_NAME) && code.match?(/\brescue\b/n)
        (same && !settled?(e.node, n)) || mixins.any? { !settled?(_1, n) }
      end
    end

    # `V::RE` が、V の本体に書いた定数で、V の祖先に同じ名前がないか。ほかのクラスの RE が先に見つかることはない
    def own_member?(n, scopes, e)
      return false unless n.is_a?(Prism::ConstantPathNode) && n.parent && static_path(n)

      up = target(n.parent, scopes)
      up = aliased(up) || up
      !up.nil? && up.path == e.parent && inherited_const(up, e.leaf, n).nil?
    end

    # クラスの本体とトップレベルに直接書いた `include M` のほかに、include・prepend をするところがあるか
    def stray_mixins?
      return @stray_mixins unless @stray_mixins.nil?

      known = [*@mixins.each_value, []].flatten(1)
      @stray_mixins = code.match?(/:(?:include|prepend)\b|\b(?:append|prepend)_features\b/n) ||
                      @nodes.of(Prism::CallNode).any? { |c| %i[include prepend].include?(c.name) && !(c.arguments&.arguments || []).all? { |a| known.any? { _1.equal?(a) } || a.is_a?(Prism::StringNode) } }
    end

    def ancestry(from)
      seen = {}.compare_by_identity
      until from.empty?
        e = from.pop
        next if seen[e]

        seen[e] = true
        from.concat([*e.includes, e.superclass].compact)
      end
      seen.keys
    end

    # メソッドの中の reader が動くときには、もう n を通っているか。n が前にあるか、n を書いたトップレベルの文までにこのファイルのメソッドが動かない
    def settled?(n, reader)
      return true if n.location.start_offset < reader.location.start_offset

      n = @parent[n] until @parent[@parent[n]].is_a?(Prism::ProgramNode)
      (@settled ||= {}.compare_by_identity).fetch(n) { @settled[n] = defines_only?(n) }
    end

    # --- 文面 ---

    # 出すものを中に持つか、自分が出されるか
    def split?(n)
      e = @homes[n]
      return false unless e.hoisted || n.constant_path.is_a?(Prism::ConstantPathNode) || (n.body&.body || []).any? { moved?(_1) }
      # 文面を文ごとに作り直すので、文の外にはみ出すヒアドキュメントは扱わない。2つに分けた本体で、ローカル変数は続かない
      raise GiveUp if heredocs_in?(n) || (n.body && descendants(n.body).any? { |x| x.is_a?(Prism::LocalVariableWriteNode) && enclosing(x, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::ClassNode, Prism::ModuleNode).equal?(n) })

      true
    end

    # 中に書いた `class ::C` はトップレベルのクラスなので、これも出す（中に残すと `module M; class C` になり、別のクラスを作る）
    def moved?(s)
      (space_node?(s) && (@homes[s].hoisted || @homes[s].parent.empty?)) || (s.is_a?(Prism::ConstantWriteNode) && @table[@scopes[s].first + [s.name]].hoisted)
    end

    # 本体の初めの、出すものの並びが、n 自身の名前をまだ使わないか（後に、残す文があるときだけ）
    def late_open?(n, stmts)
      out = stmts.take_while { moved?(_1) }
      return false if out.empty? || out.size == stmts.size || !@homes[n].node.equal?(n)

      # 出すものの中で動く文が、前に書いたメソッドを通して n を読むことがある
      return false if @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).any? { |x| x.name == n.name && x.location.start_offset < n.location.start_offset }

      out.none? { |s| descendants(s).any? { |x| outer_self?(x) || (x.is_a?(Prism::ConstantReadNode) || x.is_a?(Prism::ConstantPathNode)) && @scopes[x] && @homes[n].equal?(resolve(x, @scopes[x])) } }
    end

    # 出すものの前で本体を閉じ、後にまだ文があれば開き直す
    def container_text(n)
      keyword = n.is_a?(Prism::ClassNode) ? "class" : "module"
      name = final(@homes[n])
      head = "#{keyword} #{name}".b
      sup = n.superclass if n.is_a?(Prism::ClassNode)
      head << " < " << text(sup) if sup
      pos = (sup || n.constant_path).location.end_offset
      stmts = n.body&.body || []
      # 出すものから始まる本体は、出した後で開く。空の `module M; end` を前に置くと、M を2度開くことになる
      open = !late_open?(n, stmts)
      out = open ? head.dup : +"".b
      opener = open ? "#{keyword} #{name}" : head
      state = nil
      stmts.each_with_index do |s, i|
        gap = render(pos, s.location.start_offset, [])
        gap = ";#{gap}" if i.zero? && open && !gap.include?("\n") && !gap.include?(";")
        out << gap
        if moved?(s)
          out << "end; " if open
          open = false
        elsif !open
          out << opener << "; #{state}"
          opener = "#{keyword} #{name}"
          open = true
        end
        out << text(s)
        state = "#{s.name}; " if s.is_a?(Prism::CallNode) && %i[private public protected module_function].include?(s.name) && s.receiver.nil? && s.arguments.nil?
        pos = s.location.end_offset
      end
      gap = @src.byteslice(pos, n.end_keyword_loc.start_offset - pos)
      gap = ";#{gap}" if stmts.empty? && !gap.include?("\n") && !gap.include?(";")
      out << gap
      open ? out << "end" : out
    end
  end

  # 同じファイルで開き直したクラス・モジュールの本体を、最初の定義に移して1つにする（docs/decisions/2026-12-23-module-rewrite.md）。
  #
  #   class C; def f = 1; end          class C; def f = 1; def g = 2; end
  #   class C; def g = 2; end
  #
  # 移すのは、間の文が定義だけか、移すメソッドの名前がそれまでに動く文面のどこにも出てこないときだけ。移した本体は1行にするので、行の数は変わらない。
  class ReopenPass < Pass
    # 定義されたメソッドの一覧や、ない名前の呼び出しを見せるもの
    REFLECTION = /\b(?:instance_methods|public_methods|singleton_methods|private_instance_methods|methods|method_defined\?|public_method_defined\?|private_method_defined\?|respond_to\?|method_missing|respond_to_missing\?|instance_method|public_instance_method|define_method|source_location|__LINE__|caller|caller_locations|backtrace|const_defined\?|const_missing|constants|defined\?|send|public_send|__send__|refine)(?!\w)/n
    ORDER = /\b(?:ancestors|included_modules|instance_methods|public_methods|singleton_methods|private_instance_methods|methods|method|constants|source_location|__LINE__|caller|caller_locations|backtrace|backtrace_locations|prepend|undef_method|remove_method|undef|refine)(?!\w)/n
    # 定数を名前で調べるか、あるものを数えるか、定数を作るときに動くもの
    BY_NAME = /\b(?:const_get|const_defined\?|constants|const_added|const_missing|const_source_location|remove_const|autoload|eval|binding|ObjectSpace)(?!\w)/n
    ATTRS = %i[attr_reader attr_writer attr_accessor].freeze
    VISIBILITY = %i[private public protected module_function].freeze

    # 1回に1組だけまとめるので、変わらなくなるまで繰り返す
    def run
      src = @src.dup.force_encoding(@enc)
      root = @root
      tree = @tree
      loop do
        out = Merge.new(src, root, @counter, tree).run
        return src if out == src

        src = out
        root = Prism.parse(src).value
        tree = Tree.of(root)
      end
    end

    class Merge < Pass
      include OneLine

      private

      def plan
        @stmts = @root.statements.body
        @hooks = @nodes.grep(Prism::DefNode).map(&:name) & HOOKS

        first = {}
        @stmts.each_with_index do |s, i|
          name = defined_name(s) or next
          j = first[name]
          next first[name] = i if j.nil?
          return @edits[s] = -> { "\n" * s.slice.count("\n") } if empty_again?(s, name)
          next if j == :blocked
          return if space?(s) && (unused_opening?(j, i) || merge(j, i))

          # 移せない定義を飛び越えて、その後のものを移さない
          first[name] = :blocked
        end
      end

      def space?(n) = n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)

      # もうある名前を開くだけの、空の本体か。開き直しはフックも呼ばないので、どこにあっても消せる
      def empty_again?(s, name)
        return false unless space?(s) && s.body.nil?

        up = @stmts.find { |x| defined_name(x) == name }
        up.class == s.class && (s.is_a?(Prism::ModuleNode) || s.superclass.nil?)
      end

      # 空の `module M; end` を、次に開くまで誰も読まないか。読まなければ、はじめの定義を消して次の定義をはじめにする
      def unused_opening?(j, i)
        to, from = @stmts[j], @stmts[i]
        return false unless to.is_a?(Prism::ModuleNode) && from.is_a?(Prism::ModuleNode) && to.body.nil? && !from.body.nil? && !code.match?(BY_NAME)

        inner = descendants(to).to_a
        return false if @stmts[0...i].any? { |s| descendants(s).any? { |n| (space?(n) || n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == to.name && !n.equal?(to) && inner.none? { _1.equal?(n) } } }

        @edits[to] = -> { "\n" * to.slice.count("\n") }
        true
      end

      def includes?(n) = n.is_a?(Prism::CallNode) && n.name == :include && n.receiver.nil?

      # 文が定義するクラス・モジュール・Struct の名前
      def defined_name(s)
        return s.constant_path.is_a?(Prism::ConstantReadNode) ? s.name : nil if space?(s)

        s.name if s.is_a?(Prism::ConstantWriteNode) && record(s.value)
      end

      def record(v)
        v if v.is_a?(Prism::CallNode) && v.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[v.name] == v.receiver.name && !v.block.is_a?(Prism::BlockArgumentNode)
      end

      # フックを動かさない定義か: 中で何も呼ばない定数の代入と、include・extend を書かず、method_added などを持つファイルでもない
      # モジュールの定義
      def hookless?(s)
        return descendants(s.value).none?(Prism::CallNode) if s.is_a?(Prism::ConstantWriteNode)

        s.is_a?(Prism::ModuleNode) && (@hooks & %i[method_added singleton_method_added const_missing]).empty? &&
          (s.body.nil? || (s.body.is_a?(Prism::StatementsNode) && s.body.body.all? { |x| x.is_a?(Prism::DefNode) || (x.is_a?(Prism::ConstantWriteNode) && constant?(x.value)) }))
      end

      # i 番目の文の本体を j 番目の文に移す。移せれば true
      def merge(j, i)
        to, from = @stmts[j], @stmts[i]
        # フックは定義の順に動く。間がフックを動かさないモジュールの定義だけのときに限る
        return false if @hooks.any? && !@stmts[j..i].all? { |s| hookless?(s) }

        target = space?(to) ? to : record(to.value)
        return false if space?(to) && to.class != from.class
        return false if from.is_a?(Prism::ClassNode) && from.superclass && !(to.is_a?(Prism::ClassNode) && to.superclass&.slice == from.superclass.slice)

        body = space?(to) ? to.body : to.value.block&.body
        return false unless [body, from.body].all? { _1.nil? || _1.is_a?(Prism::StatementsNode) }

        old, new = [body, from.body].map { _1&.body || [] }
        return false if CORE_NAMES.include?(from.name)
        return false unless new.all? { movable?(_1, space?(to)) }
        # 間の下のクラスが混ぜたモジュールは、上のクラスが先に混ぜていれば入らない
        return false if from.is_a?(Prism::ClassNode) && new.any? { includes?(_1) } && @stmts[j + 1...i].any? { |s| s.is_a?(Prism::ClassNode) && s.superclass && descendants(s).any? { includes?(_1) } }
        return false unless unseen?(old, new, @stmts[j...i], from, j)

        line = one_line(from.body)
        return false if line.nil?

        gone = replaced(old, new) or return false
        gone.each { |d| @edits[d] = -> { "\n" * d.slice.count("\n") } }
        at = old.find { |s| visibility?(s) }
        return false if at && new.any? { |s| s.is_a?(Prism::CallNode) && VISIBILITY.include?(s.name) && s.arguments }
        return false if at && new.none? { visibility?(_1) } && gone.any? { _1.location.start_offset > at.location.start_offset }

        @edits[from] = -> { "\n" * from.slice.count("\n") }
        insert(to, target, at, line) unless line.empty?
        true
      end

      def insert(to, target, at, line)
        if at
          @edits[at] = -> { "#{line}; #{inner(at)}" }
        elsif space?(to)
          @edits[to] = -> { closing(to, line) }
        elsif target.block
          @edits[target.block] = -> { b = inner(target.block); "#{b[0...-target.block.closing.bytesize]}; #{line}; #{target.block.closing}" }
        else
          @edits[to] = -> { "#{inner(to)} do #{line}; end" }
        end
      end

      def closing(to, line)
        t = inner(to)
        "#{t[0...-3]}; #{line}; end"
      end

      def visibility?(s) = s.is_a?(Prism::CallNode) && VISIBILITY.include?(s.name) && s.receiver.nil? && s.arguments.nil?

      # 別の場所に置いても同じものを定義する文か
      def movable?(s, space)
        case s
        when Prism::DefNode then s.receiver.nil? || s.receiver.is_a?(Prism::SelfNode)
        when Prism::ConstantWriteNode then space && constant?(s.value)
        when Prism::SingletonClassNode then s.expression.is_a?(Prism::SelfNode) && s.body.is_a?(Prism::StatementsNode) && s.body.body.all? { |d| d.is_a?(Prism::DefNode) || visibility?(d) || attr?(d) }
        when Prism::AliasMethodNode then true
        when Prism::CallNode then visibility?(s) || attr?(s) || (%i[include extend].include?(s.name) && s.receiver.nil? && s.arguments&.arguments&.all?(Prism::ConstantReadNode)) || (VISIBILITY.include?(s.name) && s.receiver.nil? && s.arguments.arguments.all? { _1.is_a?(Prism::SymbolNode) || _1.is_a?(Prism::DefNode) })
        else false
        end
      end

      def attr?(s) = s.is_a?(Prism::CallNode) && ATTRS.include?(s.name) && s.receiver.nil? && s.block.nil? && s.arguments&.arguments&.all?(Prism::SymbolNode)

      # 文が定義する [クラスのメソッドか, 名前]
      def names_of(s)
        case s
        when Prism::DefNode then [[!s.receiver.nil?, s.name]]
        when Prism::ConstantWriteNode then [[:const, s.name]]
        when Prism::AliasMethodNode then [[false, s.new_name.is_a?(Prism::SymbolNode) ? s.new_name.unescaped.to_sym : :"?"]]
        when Prism::SingletonClassNode then (s.body.is_a?(Prism::BeginNode) ? s.body.statements : s.body)&.body.to_a.flat_map { |d| names_of(d).map { |_, m| [true, m] } }
        when Prism::CallNode
          return (s.arguments&.arguments || []).grep(Prism::DefNode).flat_map { names_of(_1) } if VISIBILITY.include?(s.name)
          return [] unless ATTRS.include?(s.name)

          syms = s.arguments.arguments.map { _1.unescaped }
          (s.name == :attr_writer ? [] : syms.map { [false, _1.to_sym] }) + (s.name == :attr_reader ? [] : syms.map { [false, :"#{_1}="] })
        else []
        end
      end

      # 前の本体で定義し直されるもの（消す文）。消すと変わってしまうなら nil
      def replaced(old, new)
        added = new.flat_map { names_of(_1) }
        # module_function は、クラスのメソッドの写しも作る
        return nil if (old + new).any? { |s| s.is_a?(Prism::CallNode) && s.name == :module_function } && (old.flat_map { names_of(_1) }.map(&:last) & added.map(&:last)).any?

        gone = old.select { |s| (names_of(s) & added).any? }
        return gone if gone.empty?
        return nil unless gone.all?(Prism::DefNode) && (old + new).none? { |s| visibility?(s) && s.name == :module_function }
        # alias は、書いたときの定義を写す
        return nil if (old + new).any? { |s| s.is_a?(Prism::AliasMethodNode) || (s.is_a?(Prism::CallNode) && (s.name == :alias_method || s.arguments&.arguments&.any?(Prism::SymbolNode) && VISIBILITY.include?(s.name))) }

        gone
      end

      # 早く定義しても、間に動く文から見えないか
      def unseen?(old, new, between, from, first)
        # 祖先の並びを見せるものと、その時点の定義を写す alias があれば、順番が見える
        return false if code.match?(ORDER) || (old + between).any? { |s| descendants(s).any? { |n| n.is_a?(Prism::AliasMethodNode) || (n.is_a?(Prism::CallNode) && %i[alias_method instance_method].include?(n.name)) } }
        # 間でこのモジュールを include していれば、後から足した include の並びが変わる
        return false if from.is_a?(Prism::ModuleNode) && new.any? { |s| s.is_a?(Prism::CallNode) && %i[include extend].include?(s.name) } && between.drop(1).any? { |b| descendants(b).any? { |n| n.is_a?(Prism::ConstantReadNode) && n.name == from.name } }

        # include するモジュールは、移す先より前に定義してある
        used = new.grep(Prism::CallNode).flat_map { |c| (c.arguments&.arguments || []).grep(Prism::ConstantReadNode).map(&:name) }
        return false if between.any? { |s| used.include?(defined_name(s)) }
        # 間の本体の中の `class ::C` も、トップレベルの C を定義する
        return false if between.any? { |s| descendants(s).any? { |n| space?(n) && n.constant_path.is_a?(Prism::ConstantPathNode) && [from.name, *used].include?(n.name) } }
        return true if between.all? { quiet?(_1) } && between.none? { |s| s.is_a?(Prism::ConstantWriteNode) && !record(s.value) && !constant?(s.value) }
        return false if code.match?(REFLECTION)
        # 間に何か動く。移すのは新しいメソッドの def だけで、その名前が前の文面にもメソッドの本体にも出てこないときに限る
        return false unless new.all? { |s| s.is_a?(Prism::DefNode) || attr?(s) }

        names = new.flat_map { names_of(_1) }.map(&:last)
        return false if names.any? { |m| BUILTIN[m] || m == :initialize || Object.private_method_defined?(m) } || (old.flat_map { names_of(_1) }.map(&:last) & names).any?

        names = names.map(&:to_s)
        seen = @nodes.reject { |n| inside?(n, from) }.select { |n| between.any? { inside?(n, _1) } || enclosing(n, Prism::DefNode) || @stmts.index { |s| inside?(n, s) }.to_i <= first }
        seen.none? do |n|
          case n
          when Prism::CallNode, Prism::DefNode then names.include?(n.name.to_s)
          when Prism::SymbolNode, Prism::StringNode then names.include?(n.unescaped)
          when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then names.include?(n.read_name.to_s) || names.include?(n.write_name.to_s)
          when Prism::CallTargetNode then names.include?(n.name.to_s)
          else false
          end
        end
      end

      def inside?(n, s) = n.location.start_offset >= s.location.start_offset && n.location.end_offset <= s.location.end_offset
    end
  end
end
