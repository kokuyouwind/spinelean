# frozen_string_literal: true

require "digest"
require "prism"

# `require_relative` で分かれたプログラムを、1つの文面にする（docs/decisions/2026-12-25-required-files.md。信頼する基盤）。
#
#   RequiredFiles.read(path)      # File.read(path) の代わり。require_relative の行に、読み込むファイルの中身を入れた文面
#                                 # `if __FILE__ == $0` の条件も、最初に動かすファイルかどうかで true か false にする
#   RequiredFiles.places(path)    # 上の文面の行ごとの [ファイル, 行]
#
# Ruby は、ファイルを最初に読み込むときに1度だけ、その場所で、main を self にして中身を動かす。トップレベルの文と、トップレベルの
# `if`・`unless` の枝か `begin` の文として書いた require_relative なら、そこに中身を書いたのと同じになる。同じにならないものは
# 書き換えずに残す（読む側が、require_relative を読めない理由として知らせる）:
#
# - ファイルごとに別のもの（局所変数、private などの既定の可視性、refinement、`$~`、__FILE__・__dir__、frozen_string_literal の指定）が
#   見えるか、混ざるとき。frozen_string_literal の指定が違うだけなら、文字列のリテラルに `.freeze` か `+` をつける
# - 先に読み込んだかどうかが、枝の選び方で変わるとき
# - 途中の `return`、呼び出しの場所や読み込んだファイルの一覧を見るもの
module RequiredFiles
  class GiveUp < StandardError; end

  # 1つのファイル。text は中身、frozen は frozen_string_literal の指定、magic は指定のコメントの行、stop は `__END__` の始まり
  Unit = Struct.new(:path, :text, :root, :frozen, :magic, :stop, keyword_init: true)
  # 1つの文だけの `require_relative "a" if c` に入れるもの
  Wrapped = Struct.new(:word, :predicate, :unit)
  # 入れるファイルの数の上限。枝ごとに入れ直すので、枝が続くと倍々に増える
  LIMIT = 200

  # どのファイルにあっても、1つにつなげると結果が変わりうるもの
  SEEN = %i[caller caller_locations backtrace backtrace_locations set_backtrace source_location absolute_path uplevel TracePoint TOPLEVEL_BINDING
            SCRIPT_LINES__ $LOADED_FEATURES $LOAD_PATH $" $: $-I autoload using refine binding local_variables local_variable_get local_variable_set
            local_variable_defined? eval].freeze
  LOADERS = %i[require require_relative load].freeze
  DEFAULTS = %i[private public protected module_function].freeze
  FRAMES = [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].freeze
  LAST_MATCH = [Prism::BackReferenceReadNode, Prism::NumberedReferenceReadNode].freeze
  MAGIC = /-\*-|\b(?:frozen[_-]string[_-]literal|(?:en)?coding|warn[_-]indent)\s*[:=]/i

  module_function

  def read(path)
    text = File.read(path)
    found = expand(path, text)&.first or return text

    (@merged ||= {})[found.b.hash] = true if found != text
    found
  end

  # read が、いくつかのファイルを合わせて作った文面か。合わせた文面は、`File.read(__FILE__)` の値ではない
  def merged?(text) = @merged ? @merged.key?(text.b.hash) : false

  def places(path)
    text = File.read(path)
    expand(path, text)&.at(1) || (1..text.lines.size).map { [path, _1] }
  end

  # 読み込むファイルも含めた、プログラムのファイル。中身が変わったことを見分けるために使う
  def files(path)
    text = File.read(path)
    [path, *(expand(path, text)&.at(2) || [])]
  end

  # files と、そこに着くまでに通ったシンボリックリンク。リンクの行き先だけが変わったことも見分けられる
  def paths(path)
    found = expand(path, File.read(path))
    [path, File.realpath(path), *links(path), *(found ? found[2] + found[3].flat_map { links(_1) } : [])].uniq
  end

  # path をたどるときに通るシンボリックリンク
  def links(path)
    out = []
    at = "/"
    rest = File.expand_path(path).split("/").reject(&:empty?)
    while (name = rest.shift)
      at = File.join(at, name)
      next unless File.symlink?(at)

      out << at
      rest = File.expand_path(File.readlink(at), File.dirname(at)).split("/").reject(&:empty?) + rest
      at = "/"
    end
    out
  end

  # プログラムの中身（読み込むファイルも含む）のハッシュ。読んだときと動かしたときで、同じ版だったかを見分ける
  def stamp(path) = Digest::SHA256.hexdigest([read(path), *files(path).map { File.binread(_1) }].map(&:b).join("\0"))

  def expand(path, text)
    return unless text.b.match?(/\brequire(?:_relative)?\b|__FILE__ *== *\$|\$(?:0|PROGRAM_NAME) *== *__FILE__/n) && text.valid_encoding? && text.encoding == Encoding::UTF_8

    Program.new(path, text).expand
  rescue GiveUp
    nil
  end

  class Program
    def initialize(path, text)
      @main = unit(File.realpath(path), text)
      @name = path
    end

    # [文面, 行ごとの [ファイル, 行], 読み込んだファイル, 文面に書いてあった場所]。入れるものがなければ nil
    def expand
      loaded = visit(@main, @main.root.statements.body, { @main.path => :main })
      return if loaded.size == 1 && guards(@main).empty?

      loaded.size == 1 ? check_names([@main]) : check_units
      parts = render(@main)
      text = parts.map(&:first).join
      raise GiveUp unless Prism.parse(text).errors.empty?

      [text, parts.map(&:last), loaded.keys.drop(1), @written || []]
    end

    private

    def unit(path, text)
      raise GiveUp if (@count = @count.to_i + 1) > LIMIT
      raise GiveUp unless text.valid_encoding? && !text.include?("\r")

      result = Prism.parse(text)
      raise GiveUp unless result.errors.empty? && result.magic_comments.all? { |c| c.key.tr("-", "_").downcase != "shareable_constant_value" }
      raise GiveUp unless result.source.source.encoding == Encoding::UTF_8

      frozen = result.magic_comments.reverse.find { |c| c.key.tr("-", "_").downcase == "frozen_string_literal" }&.value&.downcase
      Unit.new(path:, text:, root: result.value, frozen: frozen == "true",
               magic: result.comments.select { |c| c.is_a?(Prism::InlineComment) && c.slice.match?(MAGIC) }.map { _1.location.start_line }, stop: result.data_loc&.start_offset)
    end

    # 文の並びを順に見て、入れるファイルを決める。loaded は、ここまでに読み込んだファイル（:yes か、枝によって違う :maybe）
    def visit(unit, body, loaded)
      body.each do |s|
        case s
        when Prism::CallNode
          next unless (file = target(unit, s))

          loaded = load(unit, s, file, loaded)
        when Prism::IfNode, Prism::UnlessNode
          loaded = branches(unit, s, loaded)
        when Prism::BeginNode
          # `retry` で本体をもう一度通っても、読み込みは1度だけ
          next if s.rescue_clause && nodes(s.rescue_clause).any?(Prism::RetryNode)

          after = visit(unit, s.statements&.body || [], loaded)
          # 途中で例外が起きて rescue に移ると、読み込んだことにならない
          loaded = after.to_h { |f, how| [f, s.rescue_clause && !loaded.key?(f) ? :maybe : how] }
        end
      end
      loaded
    end

    def load(unit, node, file, loaded)
      case loaded[file]
      when :yes then edits(unit)[node] = nil
      when nil
        return loaded unless whole_line?(unit, node)

        # 入れる場所によって、その中の require が変わりうるので、入れるたびに別の Unit にする
        lib = unit(file, File.read(file, encoding: "UTF-8"))
        edits(unit)[node] = lib
        # 読み込んでいる途中のファイルをもう一度読み込んでも、何も起きない
        loaded = visit(lib, lib.root.statements.body, loaded.merge(file => :yes))
      end
      loaded
    end

    # 枝ごとに読み込むファイルを合わせる。どの枝でも読み込むものだけが :yes になる
    def branches(unit, node, loaded)
      ways = [modifier(unit, node, loaded) || visit(unit, node.statements&.body || [], loaded)]
      rest = node.is_a?(Prism::IfNode) ? node.subsequent : node.else_clause
      ways << case rest
              when nil then loaded
              when Prism::IfNode then branches(unit, rest, loaded)
              else visit(unit, rest.statements&.body || [], loaded)
              end
      ways.flat_map(&:keys).uniq.to_h { |f| [f, ways.all? { _1[f] == ways[0][f] } ? ways[0][f] : :maybe] }
    end

    # `require_relative "a" if c` は、`if c`・中身・`end` にする
    def modifier(unit, node, loaded)
      return unless node.end_keyword_loc.nil? && node.statements&.body&.size == 1 && (s = node.statements.body[0]).is_a?(Prism::CallNode)
      return unless s.location.start_offset == node.location.start_offset && whole_line?(unit, node) && (file = target(unit, s)) && loaded[file].nil?

      lib = unit(file, File.read(file, encoding: "UTF-8"))
      (@inner ||= Set.new.compare_by_identity) << s
      edits(unit)[node] = Wrapped.new(node.is_a?(Prism::IfNode) ? "if" : "unless", node.predicate, lib)
      visit(lib, lib.root.statements.body, loaded.merge(file => :yes))
    end

    def edits(unit) = (@edits ||= {}.compare_by_identity)[unit] ||= {}.compare_by_identity

    # 読み込むファイル。場所が文面から決まらないもの・ないものは nil
    def target(unit, node)
      return unless node.receiver.nil? && node.block.nil? && (as = node.arguments&.arguments || []).size == 1

      dir = File.dirname(unit.path)
      name = case node.name
             when :require_relative then as[0].is_a?(Prism::StringNode) ? as[0].unescaped : beside(dir, as[0])
             when :require then beside(dir, as[0])
             end
      return if name.nil? || name.empty? || name.include?("\0") || name.start_with?("~")

      full = File.expand_path(name, dir)
      full += ".rb" unless full.end_with?(".rb")
      return unless File.file?(full) && File.readable?(full)

      (@written ||= []) << full
      File.realpath(full)
    end

    # `File.join(__dir__, "a")`・`"#{__dir__}/a"`・`File.expand_path("a", __dir__)` の表す場所
    def beside(dir, node)
      case node
      when Prism::InterpolatedStringNode
        first, second = node.parts
        return unless node.parts.size == 2 && first.is_a?(Prism::EmbeddedStatementsNode) && second.is_a?(Prism::StringNode)
        return unless first.statements&.body&.size == 1 && dir?(first.statements.body[0]) && second.unescaped.start_with?("/")

        dir + second.unescaped
      when Prism::CallNode
        return unless node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :File && node.block.nil?

        as = node.arguments&.arguments || []
        if node.name == :join && as.size > 1 && dir?(as[0]) && as.drop(1).all?(Prism::StringNode)
          File.join(dir, *as.drop(1).map(&:unescaped))
        elsif node.name == :expand_path && as.size == 2 && as[0].is_a?(Prism::StringNode) && dir?(as[1])
          File.expand_path(as[0].unescaped, dir)
        end
      end
    end

    # `__dir__` か `File.dirname(__FILE__)`
    def dir?(node)
      return false unless node.is_a?(Prism::CallNode) && node.block.nil?
      return node.name == :__dir__ && node.arguments.nil? if node.receiver.nil?

      node.name == :dirname && node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :File && node.arguments&.arguments&.map(&:class) == [Prism::SourceFileNode]
    end

    # その行に、ほかのコードがないか（中身の改行で、ほかの文が途中で切れないように）
    def whole_line?(unit, node)
      return false unless node.location.start_line == node.location.end_line

      line = unit.text.byteslice(line_start(unit, node)...unit.text.bytesize).lines.first.b
      at = node.location.start_offset - line_start(unit, node)
      line[0...at].match?(/\A\s*\z/n) && line[(at + node.location.length)..].match?(/\A\s*(?:#.*)?\Z/n)
    end

    def line_start(_unit, node) = node.location.start_offset - node.location.start_column

    # --- つなげても変わらないことの確かめ ---

    def check_units
      units = [@main, *@edits.values.flat_map(&:values).compact.map { |x| x.is_a?(Wrapped) ? x.unit : x }]
      check_names(units)
      raise GiveUp if units.any? { |u| nodes(u.root).any? { |n| seen?(n) || n.is_a?(Prism::DefNode) && %i[require require_relative].include?(n.name) } }

      units.each { |u| check_unit(u) }
      check_last_match(units)
      check_locals(units)
    end

    # プログラムの名前（`$0`）を書き換えていないか
    def check_names(units)
      names = %i[$0 $PROGRAM_NAME]
      raise GiveUp if units.any? do |u|
        nodes(u.root).any? { |n| (n.is_a?(Prism::GlobalVariableWriteNode) || n.is_a?(Prism::GlobalVariableTargetNode)) && names.include?(n.name) || n.is_a?(Prism::AliasGlobalVariableNode) }
      end
    end

    def seen?(node)
      case node
      when Prism::SymbolNode, Prism::StringNode then node.unescaped.valid_encoding? && (SEEN + LOADERS).include?(node.unescaped.to_sym)
      else node.respond_to?(:name) && SEEN.include?(node.name)
      end
    end

    def check_unit(unit)
      frame = own(unit.root)
      # 既定の可視性は、ファイルごとに最初に戻る
      raise GiveUp if frame.any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && DEFAULTS.include?(n.name) && n.arguments.nil? }
      return if unit.equal?(@main)

      raise GiveUp if frame.any? { |n| n.is_a?(Prism::ReturnNode) }
      # 残る読み込みは、入れた先のファイルの場所から探してしまう
      raise GiveUp if nodes(unit.root).any? { |n| n.is_a?(Prism::CallNode) && !edits(unit).key?(n) && !(@inner ||= Set.new.compare_by_identity).include?(n) && target(unit, n) }
      raise GiveUp if nodes(unit.root).any? do |n|
        case n
        when Prism::PreExecutionNode then true
        when Prism::ConstantReadNode then n.name == :DATA
        when Prism::SourceFileNode then !guard(n, unit) && !loaded_path?(unit, n)
        when Prism::CallNode then n.name == :__dir__ && !loaded_path?(unit, n)
        end
      end
    end

    # 正規表現の結果（`$~` など）は、ファイルのトップレベルごとに別
    def check_last_match(units)
      raise GiveUp if units.any? do |u|
        own(u.root).any? do |n|
          LAST_MATCH.include?(n.class) || (n.is_a?(Prism::GlobalVariableReadNode) && %i[$~ $_].include?(n.name)) || (n.is_a?(Prism::CallNode) && n.name == :last_match)
        end
      end
    end

    # トップレベルの局所変数は、ファイルごとに別。同じ名前を、ほかのファイルが変数か引数のない呼び出しに使っていなければ、混ざらない
    def check_locals(units)
      locals = units.map { |u| u.root.locals }
      used = units.map { |u| own(u.root).filter_map { |n| n.name if n.is_a?(Prism::CallNode) && n.receiver.nil? } + nodes(u.root).flat_map { |n| n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode) ? n.locals : [] } }
      units.each_index.to_a.permutation(2) { |a, b| raise GiveUp if locals[a].intersect?(locals[b] + used[b]) }
    end

    def nodes(root)
      out = []
      queue = [root]
      while (n = queue.pop)
        out << n
        queue.concat(n.compact_child_nodes)
      end
      out
    end

    # トップレベルと同じ局所変数・`$~` を使う部分（ブロックの中も。def・class の中は別）
    def own(root)
      out = []
      queue = [root]
      while (n = queue.pop)
        out << n
        queue.concat(n.compact_child_nodes) unless FRAMES.include?(n.class)
      end
      out
    end

    # `__FILE__ == $0`（最初に動かすファイルでは真、読み込まれたファイルでは偽）
    def guards(unit)
      @guards ||= {}.compare_by_identity
      @guards[unit] ||= nodes(unit.root).select do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :== && n.block.nil? && n.arguments&.arguments&.size == 1

        pair = [n.receiver, n.arguments.arguments[0]]
        pair.one?(Prism::SourceFileNode) && pair.one? { |x| x.is_a?(Prism::GlobalVariableReadNode) && %i[$0 $PROGRAM_NAME].include?(x.name) }
      end.tap do |found|
        # `defined?(__FILE__ == $0)` は、真偽の値に置き換えると答えが変わる
        raise GiveUp if nodes(unit.root).grep(Prism::DefinedNode).any? { |d| found.any? { |n| inside?(n, d) } }
      end
    end

    def guard(node, unit) = guards(unit).find { |g| g.receiver.equal?(node) || g.arguments.arguments[0].equal?(node) }

    # 入れて消える require の引数の中か
    def loaded_path?(unit, node) = edits(unit).any? { |r, lib| inside?(node, r) && !(lib.is_a?(Wrapped) && inside?(node, lib.predicate)) }

    def inside?(node, outer) = outer.location.start_offset <= node.location.start_offset && node.location.end_offset <= outer.location.end_offset

    # --- 文面 ---

    # [行の文面, [ファイル, 行]] の並び
    def render(unit)
      # `if` の条件は残るので、その中の書き換えもする
      changes = line_numbers(unit) + guards(unit).map { |n| [n.location.start_offset, n.location.end_offset, unit.equal?(@main).to_s] }
      changes += literals(unit) unless unit.equal?(@main)
      changes = changes.reject { |s, _, _| edits(unit).any? { |n, lib| lib.is_a?(Wrapped) && s >= n.location.start_offset && s < n.location.end_offset } } + wrapped(unit, changes)
      changes += edits(unit).reject { |_, lib| lib.is_a?(Wrapped) }.map { |n, lib| [n.location.start_offset, n.location.end_offset, lib || (unit.root.statements.body.include?(n) ? "" : "nil")] }
      name = unit.equal?(@main) ? @name : unit.path
      limit = unit.stop unless unit.equal?(@main)
      out = []
      at = 0
      unit.text.each_line.with_index(1) do |line, number|
        break if limit && at >= limit

        inside = changes.select { |s, _, _| s >= at && s < at + line.bytesize }.sort_by(&:first)
        out.concat(render_line(unit, line, at, inside, [name, number]))
        at += line.bytesize
      end
      out[-1][0] += "\n" if out.any? && !out[-1][0].end_with?("\n")
      out
    end

    def render_line(unit, line, at, changes, place)
      return [["\n", place]] if !unit.equal?(@main) && unit.magic.include?(place[1]) && line.lstrip.start_with?("#")

      text = +""
      from = 0
      lib = nil
      tail = []
      changes.each do |s, e, new|
        text << line.byteslice(from...(s - at))
        case new
        when Unit then lib = new
        when Array
          text << new[0]
          lib = new[1]
          tail = [["end\n", place]]
        else text << new
        end
        from = e - at
      end
      text << line.byteslice(from..).to_s
      return [[text, place]] unless lib

      # require の行は空の行（あればコメント）にして、次の行から中身を入れる
      text << "\n" unless text.end_with?("\n")
      [[text, place], *render(lib), *tail]
    end

    # `require_relative "a" if c` の代わりの [`if c`, 中身]。c の中も changes のとおりに直す
    def wrapped(unit, changes)
      edits(unit).filter_map do |n, lib|
        next unless lib.is_a?(Wrapped)

        at = lib.predicate.location.start_offset
        head = lib.predicate.slice.b
        changes.select { |s, _, _| s >= at && s < lib.predicate.location.end_offset }.sort_by { -_1[0] }.each { |s, e, new| head[(s - at)...(e - at)] = new.b }
        [n.location.start_offset, n.location.end_offset, ["#{lib.word} #{head.force_encoding(unit.text.encoding)}", lib.unit]]
      end
    end

    def line_numbers(unit) = nodes(unit.root).grep(Prism::SourceLineNode).map { |n| [n.location.start_offset, n.location.end_offset, n.location.start_line.to_s] }

    # frozen_string_literal の指定が main と違うファイルの、文字列のリテラル
    def literals(unit)
      return [] if unit.frozen == @main.frozen

      parent = {}.compare_by_identity
      all = nodes(unit.root)
      all.each { |n| n.compact_child_nodes.each { |c| parent[c] = n } }
      all.grep(Prism::StringNode).filter_map do |n|
        up = parent[n]
        next if (parent[up].is_a?(Prism::CallNode) && %i[require require_relative].include?(parent[up].name)) || loaded_path?(unit, n) || (up.is_a?(Prism::AssocNode) && up.key.equal?(n)) || up.is_a?(Prism::InterpolatedStringNode) && quoted?(up)
        raise GiveUp unless quoted?(n) && [Prism::StatementsNode, Prism::ArgumentsNode, Prism::ArrayNode, Prism::AssocNode, Prism::ReturnNode, Prism::CallNode, Prism::OptionalParameterNode, Prism::OptionalKeywordParameterNode,
                                           Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode, Prism::ConstantWriteNode, Prism::GlobalVariableWriteNode, Prism::ParenthesesNode, Prism::IfNode, Prism::UnlessNode, Prism::WhenNode].include?(up.class)

        [n.location.start_offset, n.location.end_offset, unit.frozen ? "#{n.slice}.freeze" : "(+#{n.slice})"]
      end
    end

    def quoted?(node) = node.opening && !node.opening.start_with?("<<") && !node.opening.start_with?("?") && !node.slice.include?("\n")
  end
end
