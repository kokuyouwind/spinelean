# frozen_string_literal: true

require_relative "source_rewrite_added_methods"
require_relative "source_rewrite_awaited_threads"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_libraries"
require_relative "source_rewrite_sockets"

module SourceRewrite
  # ファイル・パイプ・パスの計算（docs/decisions/2026-12-25-program-files.md）。
  #
  #   File.write("a.txt", "x\n")          File.write("a.txt", "x\n")      （File は、中身をプログラムの中に持つ代わりのクラス）
  #   r, w = IO.pipe; w.puts 1            r, w = IO.pipe; Files__sr.puts_on(w, [1])
  #   File.join(Dir.tmpdir, "a#{$$}")     File.join("/\u{F0000}tmp", "a#{"\u{F0000}pid"}")
  #
  # 代わりのクラスは harness/library_sources/files.rb。プロセス番号と一時ディレクトリの名前は、どんな値でも結果が同じとわかる使い方
  # （パスに入れて、ファイルの操作にだけ渡す）のときだけ印の文字列にする。はじめの状態で結果が変わる使い方は、動いたら対象外で止める
  class FilePass < Pass
    include Prelude
    include AddedMethods
    include AwaitedThreads
    include SocketForms

    SOURCES = %w[files directories].map { |x| File.join(__dir__, "library_sources", "#{x}.rb") }.freeze
    MODELS = %i[File IO Dir FileTest].freeze
    # 権限・時刻などを聞くか変える名前。どれも出てこないファイルには、それを覚える文を入れない
    META = %i[stat lstat mtime atime ctime birthtime chmod umask utime lutime ftype identical? link owned? grpowned? setuid? setgid? sticky? symlink? pipe? socket? blockdev? chardev?
              readable? writable? executable? readable_real? writable_real? executable_real? world_readable? world_writable?].freeze
    # binmode を呼んだか・エンコーディングを書いて開いたかを聞くか変える名前。同じく、出てこないファイルには覚える文を入れない
    MODES = %i[binmode? external_encoding internal_encoding set_encoding].freeze
    # ブロックなしなら Enumerator を返すもの
    LAZY = %i[each_codepoint each_char each_byte each_line foreach each_child].freeze
    STAT = "File__sr_Stat"
    # File と IO のどちらでも呼べるもの。`IO.read("| cmd")` のような名前は、動いたら対象外で止まる
    SHARED = %i[read write readlines foreach binread binwrite].freeze
    # FileTest にもあるもの（File のクラスメソッドのうち、`?` の付くものと size）
    FILE_TESTS = %i[blockdev? chardev? directory? empty? executable? executable_real? exist? file? grpowned? identical? owned? pipe? readable? readable_real? setgid? setuid? size size? socket? sticky?
                    symlink? world_readable? world_writable? writable? writable_real? zero?].freeze
    # パスを受け取り、パスを含まない値を返すクラスメソッドのうち、引数の全部がパスのもの（残りは1つ目だけ）
    ALL_PATHS = %i[join delete unlink rename expand_path absolute_path copy_stream chmod utime lutime identical? symlink link].freeze
    # パスの文字列を返すもの
    PATH_VALUES = %i[join basename dirname extname split expand_path absolute_path glob [] readlink path].freeze
    # パスの文字列やその並びに呼んでも、パスの中身が結果に出ないもの。値は、結果もパスを含むか
    KEEPS = { to_s: true, dup: true, freeze: true, :+@ => true, :-@ => true, :+ => true, :<< => true, each: true, map: true, collect: true, flat_map: true, filter_map: true, select: true, reject: true, uniq: true, each_with_index: true, first: true, last: true, :[] => true, reverse: true, to_a: true,
              reverse_each: true, values: true, each_value: true, nil?: false, is_a?: false, :! => false }.freeze
    # File::Constants の定数（IO にもある）。Linux の値
    SHARED_CONSTANTS = { "NULL" => '"/dev/null"', "RDONLY" => 0, "WRONLY" => 1, "RDWR" => 2, "CREAT" => 64, "EXCL" => 128, "NOCTTY" => 256, "TRUNC" => 512, "APPEND" => 1024, "NONBLOCK" => 2048,
                         "BINARY" => 0, "SHARE_DELETE" => 0, "SYNC" => 1_052_672, "DSYNC" => 4096, "RSYNC" => 1_052_672, "NOFOLLOW" => 131_072, "NOATIME" => 262_144, "DIRECT" => 16_384, "TMPFILE" => 4_259_840,
                         "LOCK_SH" => 1, "LOCK_EX" => 2, "LOCK_NB" => 4, "LOCK_UN" => 8,
                         "FNM_NOESCAPE" => 1, "FNM_PATHNAME" => 2, "FNM_DOTMATCH" => 4, "FNM_CASEFOLD" => 8, "FNM_EXTGLOB" => 16, "FNM_SYSCASE" => 0, "FNM_SHORTNAME" => 0 }.freeze
    IO_CONSTANTS = SHARED_CONSTANTS.merge("SEEK_SET" => 0, "SEEK_CUR" => 1, "SEEK_END" => 2, "SEEK_DATA" => 3, "SEEK_HOLE" => 4, "READABLE" => 1, "PRIORITY" => 2, "WRITABLE" => 4).freeze
    CONSTANTS = { IO: IO_CONSTANTS, File: IO_CONSTANTS.merge("SEPARATOR" => '"/"', "Separator" => '"/"', "PATH_SEPARATOR" => '":"', "ALT_SEPARATOR" => "nil").freeze, Constants: SHARED_CONSTANTS }.freeze
    # 定数の文字列が凍結しているか、同じものかで結果が変わりうる名前
    PID = '"\u{F0000}pid"'
    TEMP = '"/\u{F0000}tmp"'
    ASKS = %i[is_a? kind_of? instance_of? == != ===].freeze
    HIDDEN = %r{\b(?:ObjectSpace|instance_eval|instance_exec|Ractor|Thread|Fiber|binding|instance_variables|instance_variable_get|instance_variable_set|Marshal|singleton_class|define_singleton_method|method_missing|ancestors|instance_methods|instance_method|public_methods|methods|undef_method|remove_method|const_get|refine|global_variables|fork|spawn|system|exec|popen|reopen|\w*Socket|TCPServer|UNIXServer|Addrinfo|Tempfile|Gem|autoload|load|require_relative)\b|io/console|\$std(?:out|err)\.syswrite|send(?:__)?[\s(]*:(?:puts|print|printf|putc)\b|\$(?:PROGRAM_NAME|0|\.|_)(?!\w)}n
    SOCKET_HIDDEN = Regexp.new(HIDDEN.source.sub('\w*Socket|TCPServer|UNIXServer|Addrinfo|', ""), Regexp::NOENCODING)
    ALWAYS = %i[__sr_library initialize].freeze

    # { クラスの名前 => { [クラスのメソッドか, 名前] => def } }。meta が偽なら権限・時刻などを覚える行を、links が偽ならシンボリックリンクを調べる行を、modes が偽なら開き方を覚える行を、lazy が偽ならブロックなしの each のための行を、
    # std が偽なら標準出力のオブジェクトのための行を、own が偽なら自分のソースのための行を除く
    def self.library(meta: true, links: true, modes: true, lazy: true, std: true, own: true)
      (@library ||= {})[[meta, links, modes, lazy, std, own]] ||= SOURCES.flat_map { |f| Prism.parse(source_text(File.read(f, encoding: "UTF-8"), meta, links, modes, lazy, std, own)).value.statements.body }.each_with_object({}) do |n, all|
        (all[n.constant_path.slice.to_sym] ||= {}).merge!(n.body.body.grep(Prism::DefNode).to_h { |d| [[!d.receiver.nil?, d.name], d] })
      end
    end

    def self.source_text(text, meta, links, modes, lazy, std, own)
      text = text.gsub(/^(?! *def ).*\b__sr_self_.*\n/, "") unless own
      text = text.gsub(/^(?! *def ).*\b__sr_std_.*\n/, "") unless std
      text = text.gsub(/^(?! *def ).*\b__sr_lazy_.*\n/, "") unless lazy
      text = text.gsub(/^(?! *def ).*\b__sr_mode_.*\n/, "") unless modes
      text = text.gsub(/^(?! *def ).*\b__sr_meta_.*\n/, "") unless meta
      return text.gsub(/^(?! *def ).*\b__sr_link_.*\n/, "") unless links

      text.sub("def self.key(x)", "def self.plain_key(x)").sub("def self.__sr_link_key(x)", "def self.key(x)")
    end

    private

    def plan
      @reads = @nodes.grep(Prism::ConstantReadNode).select { |n| models.include?(n.name) && !buffer?(n) }
      # 代わりのクラスの要らない、定数だけのファイル
      return constants_only if !sockets? && @reads.all? { |n| @parent[n].is_a?(Prism::ConstantPathNode) || asked?(n) }

      check
      check_sockets if sockets?
      @names = Hash.new { |h, k| h[k] = {} }
      begin
        taint
      rescue GiveUp
        # File.basename の値は、わからない部分があれば動いたときに止めることにして、もう1度調べる
        @names = Hash.new { |h, k| h[k] = {} }
        @checked = {}.compare_by_identity
        @valued = @anywhere = nil
        taint
      end
      @reads.each { |n| constant(n) unless @reopened.key?(@parent[n]) }
      # 開き直しも、代わりのクラスの続きとして読む
      @reopened.each_key { |c| @edits[c.body.body.first].then { |was| f = c.body.body.first; @edits[f] = -> { "def #{PREFIX}library = nil; #{was ? instance_exec(&was) : inner(f)}" } } }
      shown_classes if sockets?
      @nodes.grep(Prism::CallNode).each { |n| call(n) }
      bare_calls
      @displayed&.each_key { |n| displayed(n) }
      @nodes.each { |n| tidy(n) if n.is_a?(Prism::IfNode) || n.is_a?(Prism::UnlessNode) }
      @nodes.each { |n| @edits[n] = -> { PID } if source?(n) && !tmp?(n) }
      @nodes.grep(Prism::CallNode).each { |n| other_each(n) if n.name == :each && n.arguments }
      at = @root.statements.body.first
      was = @edits[at]
      @edits[at] = -> { "#{definitions} ".b + (was ? instance_exec(&was) : inner(at)).b }
    end

    def displayed(n)
      raise GiveUp if heredocs_in?(n)

      (@helpers ||= []) << :"#{PREFIX}displayed"
      was = @edits[n]
      @edits[n] = -> { "Files__sr.#{PREFIX}displayed(".b + (was ? instance_exec(&was) : inner(n)).b + ")".b }
    end

    # `IO::Buffer` の IO か。中身は IoBufferPass が置いた代わりのクラス
    def buffer?(n) = ((up = @parent[n]).is_a?(Prism::ConstantPathNode) && up.name == :Buffer && n.name == :IO) || buffer_home?(up)

    # IoBufferPass が置いた `class IO; class Buffer; …; end; end` か
    def buffer_home?(n) = n.is_a?(Prism::ClassNode) && n.name == :IO && n.slice.start_with?("class IO; def #{PREFIX}library")

    # IoBufferPass が読んだ、トップレベルの `class IO::Buffer; …; end` か
    def buffer_reopening?(n) = n.is_a?(Prism::ClassNode) && n.constant_path.slice == "IO::Buffer" && whole_statement?(n) && @nodes.grep(Prism::ClassNode).any? { |c| buffer_home?(c) }

    # `File.delete(x) if File.exist?(x)` と `Dir.mkdir(x) unless Dir.exist?(x)`。はじめに x があってもなくても、後では同じになる
    def tidy(n)
      body = n.statements&.body
      asked = n.predicate
      return unless body&.size == 1 && (n.is_a?(Prism::IfNode) ? n.subsequent : n.else_clause).nil? && one_name(asked) && one_name(body[0]) && one_name(asked) == one_name(body[0]) && unread?(n)

      helper = case [n, body[0].receiver.name, body[0].name, asked.receiver.name, asked.name]
               in [Prism::IfNode, :File, :delete | :unlink, :File, :exist? | :file?] then :cleared
               in [Prism::UnlessNode, :Dir, :mkdir, :Dir | :File, :exist? | :directory?] then :made
               else return
               end
      (@helpers ||= []) << :"#{PREFIX}#{helper}?"
      @edits[asked] = -> { "Files__sr.#{PREFIX}#{helper}?(#{text(asked.arguments)})" }
    end

    # `File.f(x)`・`Dir.f(x)` の x の文面。変わらないとわかる式だけ
    def one_name(c)
      return unless c.is_a?(Prism::CallNode) && c.receiver.is_a?(Prism::ConstantReadNode) && %i[File Dir].include?(c.receiver.name) && c.block.nil? && !c.safe_navigation?

      x, *more = c.arguments&.arguments
      x.slice if more.empty? && [Prism::LocalVariableReadNode, Prism::ConstantReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::StringNode].include?(x.class) && !heredocs_in?(x)
    end

    # 値を使わない文か
    def unread?(n)
      list = @parent[n]
      list.is_a?(Prism::StatementsNode) && (!list.body.last.equal?(n) || [Prism::ProgramNode, Prism::EnsureNode].include?(@parent[list].class))
    end

    # `x.each(:U8)`。x がファイルなら対象外で止める（IO#each の引数は区切り）
    def other_each(n)
      raise GiveUp if n.receiver.nil? || n.safe_navigation? || heredocs_in?(n.receiver)

      (@helpers ||= []) << :not_io
      was = @edits[n.receiver]
      @edits[n.receiver] = -> { "Files__sr.not_io(#{was ? instance_exec(&was) : inner(n.receiver)})" }
    end

    # クラスメソッドのキーワード引数を渡す位置: 名前 => [位置, 名前, …]。間は既定値で埋める
    KEYWORDS = {
      open: [%w[mode], %w[perm], %w[encoding external_encoding]], read: [[], [], %w[encoding external_encoding], %w[mode]], **%i[write binwrite].to_h { |m| [m, [[], [], %w[encoding external_encoding], %w[mode], %w[perm]]] },
      readlines: [[], [], %w[chomp], %w[encoding external_encoding]], foreach: [[], [], %w[chomp], %w[encoding external_encoding]]
    }.freeze
    # Dir のもの
    DIR_KEYWORDS = { **%i[open new children entries each_child foreach].to_h { |m| [m, [%w[encoding]]] }, glob: [%w[flags], %w[base], %w[sort]] }.freeze
    DIR_DEFAULTS = Hash.new(%w[nil]).merge(glob: %w[0 nil true]).freeze
    DEFAULTS = { open: %w["r" nil nil], read: %w[nil nil nil "r"], write: ["", "nil", "nil", '"w"', "nil"], binwrite: ["", "nil", "nil", '"wb"', "nil"], readlines: %w[:__sr_unset :__sr_unset false nil], foreach: %w[:__sr_unset :__sr_unset false nil] }.freeze

    def keyword_call(n, name, as)
      dir = n.receiver.name == :Dir
      made = name == :new && !dir ? :open : name
      places = (dir ? DIR_KEYWORDS : KEYWORDS)[made] or raise GiveUp
      hash = as.last
      as = as[0...-1]
      raise GiveUp if as.empty? || as.any? { |a| a.is_a?(Prism::SplatNode) } || as.size - 1 > places.size || heredocs_in?(n)

      given = hash.elements.to_h do |e|
        raise GiveUp unless e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !e.value.is_a?(Prism::ImplicitNode)

        [places.index { |ks| ks.include?(e.key.unescaped) } || raise(GiveUp), e.value]
      end
      (@keyword_calls ||= []) << [:File, [true, :"#{PREFIX}#{made}"]] unless dir
      # `Dir.glob("*", 1, flags: 0)` は、キーワードの方を使う
      over = made == :glob && as.size == 2 && given[0] && simple_value?(as[1])
      # 位置を入れ替えるなら、書いた順に計算する値は1つまで
      raise GiveUp if given.keys != given.keys.sort && (given.values.count { |v| !simple_value?(v) } > 1 || (given.values.any? { |v| !simple_value?(v) } && given.values.any?(Prism::LocalVariableReadNode)))
      raise GiveUp if given.size != hash.elements.size || (given.keys.min < as.size - 1 && !over)

      as = [as[0]] if over

      @edits[n] = lambda do
        rest = places.each_index.map { |i| as[i + 1] ? text(as[i + 1]) : given[i] ? text(given[i]) : (dir ? DIR_DEFAULTS : DEFAULTS)[made][i] }
        "#{dir ? "Dir.#{made}" : "File.#{PREFIX}#{made}"}(#{[text(as[0]), *rest].join(", ")})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}"
      end
      raise GiveUp if n.block && !n.block.is_a?(Prism::BlockNode)
    end

    # 組み込みのクラスの呼び出しの `*xs` は読めないので、配列を受け取る関数にする
    def splat_call(n, as)
      helper = { join: "join", delete: "remove_all", unlink: "remove_all" }.fetch(n.name) { return }
      raise GiveUp if n.block || heredocs_in?(n)

      (@helpers ||= []) << helper.to_sym
      @edits[n] = -> { "Files__sr.#{helper}([#{as.map { |a| text(a) }.join(", ")}]#{", 0" if n.name == :join})" }
    end

    # a を計算する間に、ローカル変数 v が書き換わりうるか
    def changes?(a, v)
      return false if simple_value?(a)

      frames = [Prism::DefNode, Prism::BlockNode, Prism::LambdaNode]
      @nodes.any? { |w| w.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && w.name == v.name && (descendants(a).any? { |x| x.equal?(w) } || !enclosing(w, *frames).equal?(enclosing(v, *frames))) }
    end

    # 計算する順を変えてもよい値。`|` は、`File::FNM_DOTMATCH | File::FNM_PATHNAME` のような数の定数だけ
    def simple_value?(v) = [Prism::StringNode, Prism::SymbolNode, Prism::TrueNode, Prism::FalseNode, Prism::NilNode, Prism::IntegerNode, Prism::ConstantPathNode, Prism::LocalVariableReadNode, Prism::FloatNode].any? { v.is_a?(_1) } || (v.is_a?(Prism::CallNode) && v.name == :| && v.block.nil? && [v.receiver, *v.arguments&.arguments].all? { |x| x.is_a?(Prism::IntegerNode) || (x.is_a?(Prism::ConstantPathNode) && x.slice.match?(/\AFile::(?:Constants::)?[A-Z_]+\z/)) || (x.is_a?(Prism::CallNode) && simple_value?(x)) })

    # `io.gets(chomp: true)`・`io.read_nonblock(n, exception: false)`
    def keyword_method(n, as)
      hash = as.last
      return unless %i[gets readline readlines each_line read_nonblock write_nonblock].include?(n.name)
      return if redefined?(n.name, :IO) && as.none?(Prism::SplatNode)
      raise GiveUp if redefined?(n.name, :File)

      raise GiveUp unless hash.elements.size == 1 && (e = hash.elements[0]).is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !n.safe_navigation? && !heredocs_in?(n)

      as = as[0...-1]
      if e.key.unescaped == "chomp" && e.value.is_a?(Prism::TrueNode) && as.none?(Prism::SplatNode)
        helper = { gets: :gets_chomp, readline: :readline_chomp, readlines: :readlines_chomp, each_line: :lines_chomp }.fetch(n.name) { raise GiveUp }
        raise GiveUp if n.block && !n.block.is_a?(Prism::BlockNode) || (n.name == :each_line && n.block.nil?)

        @edits[n] = -> { "Files__sr.#{helper}(#{[n.receiver, *as].map { |a| text(a) }.join(", ")})#{" #{text(n.block)}" if n.block}" }
      elsif e.key.unescaped == "exception" && as.any? && as.none?(Prism::SplatNode)
        raise GiveUp if !simple_value?(e.value) || (e.value.is_a?(Prism::LocalVariableReadNode) && as.any? { |a| changes?(a, e.value) })

        helper = n.name == :read_nonblock ? :quiet_read : :quiet_write
        raise GiveUp if as.size > (n.name == :read_nonblock ? 2 : 1)

        @edits[n] = -> { "Files__sr.#{helper}(#{[n.receiver, e.value, *as].map { |a| text(a) }.join(", ")})" }
      else raise GiveUp
      end
      (@helpers ||= []) << helper
    end

    def models = sockets? ? MODELS + SocketForms::CLASSES : MODELS

    # { クラスの名前 => { [クラスのメソッドか, 名前] => def } }。ソケットのクラスと、IO・File に足すものも入れる
    def library
      return FilePass.library(meta: meta?, links: links?, modes: modes?, lazy: lazy?, std: std?, own: own?) unless sockets?

      @library ||= SocketForms.library.each_with_object(FilePass.library(meta: meta?, links: links?, modes: modes?, lazy: lazy?, std: std?, own: own?).dup) { |(k, (_, _, ds)), all| all[k] = (all[k] || {}).merge(ds) }
    end

    # ソケットのクラスが、上のクラスから受け継ぐクラスメソッドを持つクラス
    def class_owner(c)
      k = c.receiver.name
      return unless sockets? && SocketForms::CLASSES.include?(k)

      k = SocketForms.library[k]&.first&.to_sym until k.nil? || library[k]&.key?([true, c.name])
      k
    end

    def model_call?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && models.include?(n.receiver.name)

    def model_of(c) = c.receiver.name == :FileTest || (c.receiver.name == :IO && SHARED.include?(c.name)) ? :File : c.receiver.name

    # 代わりのクラスの定義が、開いたものに呼ぶ名前
    def self.inner_calls
      @inner_calls ||= library.values.flat_map(&:values).flat_map { |d| [*d.compact_child_nodes].then { |q| out = []; while (n = q.shift); out << n if n.is_a?(Prism::CallNode); q.concat(n.compact_child_nodes); end; out } }
                              .select { |c| c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode) || (c.receiver.respond_to?(:name) && (HANDLES.include?(c.receiver.name) || c.receiver.name == :writer)) }.map(&:name).uniq - %i[each_line write_nonblock]
    end

    # ファイルのクラス（本物と代わりのもの）とそのオブジェクトが持つ名前と、代わりのクラスの定義が呼ぶ名前
    def self.known_names
      @known_names ||= [IO, File, Dir, File::Stat].flat_map { |k| k.instance_methods + k.private_instance_methods + k.methods + k.private_methods }.to_set |
                       library.values.flat_map(&:keys).map(&:last) | inner_calls
    end

    def self.socket_names = @socket_names ||= SocketForms.library.values.flat_map { |_, _, ds| ds.keys.map(&:last) }.to_set

    def known_name?(name) = FilePass.known_names.include?(name) || (sockets? && FilePass.socket_names.include?(name))

    # トップレベルに書いた `class IO; def probe = …; end`。足すのがメソッドだけで、代わりのクラスの中の呼び出しに割り込まないもの
    def reopening?(n)
      return false unless n.is_a?(Prism::ClassNode) && %i[IO File Dir].include?(n.constant_path.is_a?(Prism::ConstantReadNode) && n.constant_path.name) && @root.statements.body.any? { |s| s.equal?(n) }
      return false if !(n.superclass.nil? || (n.name == :File && n.superclass.slice == "IO")) || !n.body.is_a?(Prism::StatementsNode)

      real = { IO:, File:, Dir: }[n.name]
      n.body.body.all? do |d|
        next false unless d.is_a?(Prism::DefNode) && !FilePass.inner_calls.include?(d.name) && !d.name.match?(/\A(?:to_\w+|respond_to.*|method_missing|initialize\w*|class|inspect|hash|eql\?|[^a-zA-Z_].*)\z/)
        next d.receiver.is_a?(Prism::SelfNode) && !real.respond_to?(d.name, true) && !(n.name == :IO && File.respond_to?(d.name, true)) if d.receiver
        next false if Object.method_defined?(d.name) || Object.private_method_defined?(d.name) || descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }

        # File のメソッドは IO を開き直しても変わらない。代わりのクラスでは IO に置いたものがある
        n.name != :IO || !File.instance_methods(false).include?(d.name)
      end
    end

    # クラスの中の `def open(path); …; end` か `def self.open(path); …; end` で、このファイルに受け手のない `open(…)` がないもの。Kernel#open は private なので、
    # `x.open(…)` はこの def（か、File・Dir と書いた `File.open(…)`）だけを呼ぶ
    def apart_open?(d)
      return false unless d.name == :open && (d.receiver.nil? || d.receiver.is_a?(Prism::SelfNode)) && enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::DefNode, Prism::BlockNode, Prism::SingletonClassNode).then { |c| c.is_a?(Prism::ClassNode) && c.superclass.nil? && !CORE_NAMES.include?(c.name) }

      @nodes.of(Prism::CallNode, Prism::SymbolNode, Prism::SuperNode, Prism::ForwardingSuperNode).none? do |n|
        case n
        when Prism::CallNode then n.name == :open && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode))
        when Prism::SymbolNode then n.unescaped == "open"
        else enclosing(n, Prism::DefNode)&.name == :open
        end
      end
    end

    # トップレベルに書いた `class Object; def tag = …; end`・`module Kernel; …; end`。足すのが、ファイルや代わりのクラスにはない名前の、ふつうのメソッドだけのもの
    def adds_apart?(n)
      return false unless n.constant_path.is_a?(Prism::ConstantReadNode) && %i[Object Kernel].include?(n.name) && @root.statements.body.any? { |s| s.equal?(n) } && n.body.is_a?(Prism::StatementsNode)
      return false if n.is_a?(Prism::ClassNode) && n.superclass

      n.body.body.all? do |d|
        d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name.match?(/\A[a-z]\w*[?!]?\z/) && !d.name.match?(/\A(?:to_\w+|respond_to.*|method_missing|initialize\w*)\z/) && !known_name?(d.name)
      end
    end

    # 開き直しの中の、受け手のない `puts` など。Kernel のものでなく、開いたものに書く IO のメソッドになる
    def bare_calls
      own = Object.private_instance_methods & File.instance_methods
      @reopened.each_key do |k|
        k.body.body.each do |d|
          descendants(d).grep(Prism::CallNode).each do |c|
            next if c.receiver
            raise GiveUp if d.receiver && (Object.private_instance_methods & (File.singleton_methods | Dir.singleton_methods)).include?(c.name)
            next if d.receiver || k.name == :Dir || !own.include?(c.name)

            as = c.arguments&.arguments.to_a
            next writing(c, as) { "self" } if %i[puts print printf].include?(c.name)
            raise GiveUp if as.last.is_a?(Prism::KeywordHashNode)

            # `self.gets` と書くと、Kernel のものとも読めてしまう
            (@helpers ||= []) << :"#{PREFIX}same"
            (@bare ||= []) << c.name
            was = @edits[c]
            @edits[c] = -> { "Files__sr.#{PREFIX}same(self).".b + (was ? instance_exec(&was) : inner(c)).b }
          end
        end
      end
    end

    # 開き直しが定義する名前か
    def redefined?(name, *classes) = @reopened.each_key.any? { |c| classes.include?(c.name) && c.body.body.any? { |d| d.receiver.nil? && d.name == name } }

    def check
      @reopened = @nodes.grep(Prism::ClassNode).select { |n| reopening?(n) }.to_h { [_1, true] }.compare_by_identity
      raise GiveUp if lazy? && redefined?(:each_line, :IO, :File)
      # `/tmp` と Dir.tmpdir は同じ場所のことが多いが、代わりのファイルでは別の名前になる
      raise GiveUp if code.match?(/\b(?:mk)?tmpdir\b/n) && @nodes.grep(Prism::StringNode).any? { |n| n.unescaped.b.start_with?("/tmp") }
      shown = awaited_only? ? code.gsub(/\bThread\b/n, "nil") : code
      raise GiveUp if without_value_evals(shown).match?(sockets? ? SOCKET_HIDDEN : HIDDEN) || (code.match?(/\brespond_to\?/n) && code.match?(/:size\b/n)) || (code.match?(/\bStringIO\b/n) && !code.match?(/require\s*\(?\s*["']stringio["']/n))

      @nodes.each do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode
          next if buffer_home?(n) || buffer_reopening?(n) || @reopened.key?(n) || adds_apart?(n)
          raise GiveUp if n.constant_path.slice.match?(/\A(?:::)?(?:File|IO|Dir|Object|Kernel|StringIO|Process|Errno|SystemCallError)\b/) || (n.is_a?(Prism::ClassNode) && n.superclass&.slice&.match?(/\A(?:::)?(?:File|IO|Dir)\b/))
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode then raise GiveUp if models.include?(n.name)
        when Prism::XStringNode, Prism::InterpolatedXStringNode, Prism::DefinedNode, Prism::ForwardingArgumentsNode, Prism::MatchLastLineNode then raise GiveUp
        when Prism::CallNode then raise GiveUp if %i[to_io to_path ~].include?(n.name) || (n.name == :select && n.receiver.nil?)
        when Prism::DefNode then raise GiveUp if %i[puts print printf open require p].include?(n.name) && !apart_open?(n)
        when Prism::ConstantPathNode
          raise GiveUp if n.slice.match?(/\A(?:::(?:File|IO|Dir)|Process)\b/)
        end
      end
      @reads.each do |n|
        c = @parent[n]
        next if asked?(n) || @reopened.key?(c)

        next if SocketForms::CLASSES.include?(n.name) && !(c.is_a?(Prism::CallNode) && c.receiver.equal?(n))

        next if stat_class?(c)

        if c.is_a?(Prism::ConstantPathNode) then raise GiveUp unless known_constant(n)
        else
          raise GiveUp unless c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && !c.safe_navigation?
          raise GiveUp if n.name == :FileTest && !FILE_TESTS.include?(c.name)

          own = library[model_of(c)]
          next if (c.name == :new && c.receiver.name == :File && c.block.nil?) || (SocketForms::CLASSES.include?(c.receiver.name) && %i[new class name to_s inspect == ===].include?(c.name) && c.block.nil?) || (c.name == :tmpdir && c.arguments.nil?)
          next if c.receiver.name == :Dir && %i[new []].include?(c.name) && !(c.name == :new && c.block)
          raise GiveUp unless own.key?([true, c.name]) || class_owner(c) || wait?(c) || reopened_function?(c) || (c.name == :pipe && c.receiver.name == :IO && c.arguments.nil?)
        end
      end
    end

    # 開き直しが足した `def self.probe` の呼び出し
    def reopened_function?(c)
      homes = c.receiver.name == :File ? %i[File IO] : [c.receiver.name]
      @reopened.each_key.any? { |k| homes.include?(k.name) && k.body.body.any? { |d| d.receiver && d.name == c.name } }
    end

    # `File::Stat` を、クラスを調べる相手か `File::Stat.new(path)` に書いたもの
    def stat_class?(c)
      return false unless c.is_a?(Prism::ConstantPathNode) && c.slice == "File::Stat"

      up = @parent[c]
      asked?(c) || (up.is_a?(Prism::CallNode) && up.receiver.equal?(c) && up.name == :new && up.arguments&.arguments&.size == 1 && up.block.nil?)
    end

    def asked?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::WhenNode)
      return true if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[=== ==].include?(up.name)

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && ASKS.include?(c.name)
    end

    # --- 値のわからない部分を含む文字列の行き先 ---

    def tmp?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Dir && %i[tmpdir mktmpdir pwd getwd].include?(n.name)

    def source?(n)
      return n.name == :$$ if n.is_a?(Prism::GlobalVariableReadNode)

      tmp?(n) || (n.is_a?(Prism::CallNode) && n.name == :pid && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Process && n.arguments.nil?)
    end

    def taint
      raise GiveUp if @nodes.grep(Prism::ConstantReadNode).any? { |n| n.name == :Process && !source?(@parent[n]) }
      return if @nodes.none? { |n| source?(n) }

      @hot = {}.compare_by_identity
      @queue = @nodes.select { |n| source?(n) }
      while (n = @queue.shift)
        next if @hot[n]

        @hot[n] = true
        flow(n)
      end
    end

    def heat(n) = @queue << n

    # 変数・定数・メソッドの名前を、値のわからない部分を含むものにする
    def name(kind, name)
      return if @names[kind][name]

      @names[kind][name] = true
      @nodes.each do |n|
        hit = case kind
              when :local then n.is_a?(Prism::LocalVariableReadNode) && n.name == name
              when :ivar then n.is_a?(Prism::InstanceVariableReadNode) && n.name == name
              when :gvar then n.is_a?(Prism::GlobalVariableReadNode) && n.name == name
              when :const then (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == name
              when :def then n.is_a?(Prism::CallNode) && n.name == name
              end
        heat(n) if hit
        raise GiveUp if n.is_a?(Prism::SymbolNode) && kind == :def && n.unescaped == name.to_s
        raise GiveUp if kind == :ivar && n.is_a?(Prism::CallNode) && %i[attr_reader attr_accessor attr].include?(n.name)
      end
    end

    def parameters(ps)
      return if ps.nil?
      raise GiveUp if ps.is_a?(Prism::NumberedParametersNode) || ps.is_a?(Prism::ItParametersNode)

      descendants(ps).each { |p| name(:local, p.name) if p.respond_to?(:name) && p.name && !p.is_a?(Prism::BlockParameterNode) }
    end

    # n の値が行く先。結果に出うる使い方なら GiveUp
    def flow(n)
      up = @parent[n]
      if n.is_a?(Prism::CallNode) && n.name == :mktmpdir && n.block then parameters(n.block.is_a?(Prism::BlockNode) ? n.block.parameters : raise(GiveUp)) end
      case up
      when Prism::StatementsNode then up.body.last.equal?(n) ? value_of(up) : nil
      when Prism::ParenthesesNode, Prism::EmbeddedStatementsNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::ElseNode, Prism::BeginNode, Prism::OrNode, Prism::AndNode, Prism::SplatNode then heat(up)
      when Prism::IfNode, Prism::UnlessNode then heat(up) unless up.predicate.equal?(n)
      when Prism::LocalVariableWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableOperatorWriteNode then (name(:local, up.name); heat(up))
      when Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode then (name(:ivar, up.name); heat(up))
      when Prism::GlobalVariableWriteNode then (name(:gvar, up.name); heat(up))
      when Prism::ConstantWriteNode then (name(:const, up.name); heat(up))
      when Prism::MultiWriteNode
        up.lefts.each { |t| t.is_a?(Prism::LocalVariableTargetNode) ? name(:local, t.name) : raise(GiveUp) }
        raise GiveUp if up.rest || up.rights.any? || value_used?(up)
      when Prism::OptionalParameterNode then name(:local, up.name)
      when Prism::ArgumentsNode then argument(n, up)
      when Prism::AssocNode
        # `Dir.glob("*", base: dir)`。結果に dir は出ない
        c = @parent[@parent[@parent[up]]] if @parent[up].is_a?(Prism::KeywordHashNode)
        raise GiveUp unless model_call?(c) && c.receiver.name == :Dir && up.value.equal?(n) && up.key.slice == "base:"
      when Prism::CallNode then receiver(n, up)
      when Prism::BlockArgumentNode then block_value(@parent[up])
      else raise GiveUp
      end
    end

    def value_used?(n) = !(@parent[n].is_a?(Prism::StatementsNode) && (!@parent[n].body.last.equal?(n) || @parent[@parent[n]].is_a?(Prism::ProgramNode)))

    # 文の並びの最後の値が行く先
    def value_of(stmts)
      up = @parent[stmts]
      case up
      when Prism::ProgramNode, Prism::ClassNode, Prism::ModuleNode, Prism::WhileNode, Prism::UntilNode, Prism::EnsureNode then nil
      when Prism::DefNode then name(:def, up.name)
      when Prism::BlockNode then block_value(@parent[up])
      when Prism::RescueNode then raise GiveUp
      else heat(up)
      end
    end

    # 呼び出し c に渡したブロックの値が行く先。c の値と、このファイルのメソッドなら、その中の yield と `b.call`。
    # どのメソッドがブロックを受け取るかが名前からわからなければ、ブロックを動かしうる所の全部
    def block_value(c)
      return if (@valued ||= {}.compare_by_identity)[c]

      @valued[c] = true
      heat(c)
      return block_run_anywhere unless c.is_a?(Prism::CallNode)
      return defined_value(c) if %i[define_method define_singleton_method].include?(c.name)

      made = c.name == :new ? :initialize : c.name
      defs = @nodes.grep(Prism::DefNode).select { |d| d.name == made }
      block_run_anywhere if NAMED_LATER.include?(c.name) || @nodes.of(Prism::SymbolNode).any? { |n| n.unescaped.b == made.to_s.b } || (defs.empty? && !BUILTIN.key?(c.name) && !known_name?(c.name))
      defs.each do |d|
        inside = descendants(d)
        inside.each { |x| heat(x) if x.is_a?(Prism::YieldNode) }
        inside.each { |x| block_value(@parent[x]) if x.is_a?(Prism::BlockArgumentNode) && x.expression.nil? }
        block_run_anywhere if inside.any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }
        b = d.parameters&.block
        inside.each { |x| block_read(x) if x.is_a?(Prism::LocalVariableReadNode) && x.name == b.name } if b.is_a?(Prism::BlockParameterNode) && b.name
      end
    end

    # 呼ぶメソッドの名前を引数で受け取る呼び出し
    NAMED_LATER = %i[send __send__ public_send].freeze
    # Proc を動かすメソッド
    RUNS = %i[call () yield [] ===].freeze

    # `define_method(:f) { … }` のブロックの値は、f の値
    def defined_value(c)
      a = c.arguments&.arguments.to_a[0]
      raise GiveUp unless a.is_a?(Prism::SymbolNode)

      @nodes.of(Prism::CallNode, Prism::SymbolNode).each do |n|
        n.is_a?(Prism::CallNode) ? (heat(n) if n.name.to_s == a.unescaped) : (raise GiveUp if n.unescaped == a.unescaped && !n.equal?(a))
      end
    end

    # 値のわからない部分を含むものを返すブロックを入れた変数を、読むところ
    def block_read(x)
      up = @parent[x]
      case up
      when Prism::CallNode
        return heat(up) if up.receiver.equal?(x) && RUNS.include?(up.name)
        return if up.receiver.equal?(x) && %i[nil? arity lambda? class is_a? parameters !].include?(up.name)
      when Prism::BlockArgumentNode then return block_value(@parent[up])
      when Prism::IfNode, Prism::UnlessNode then return if up.predicate.equal?(x)
      end
      block_run_anywhere
    end

    # ほかの所に渡って、どの呼び出しが動かすかわからないブロック
    def block_run_anywhere
      return if @anywhere

      @anywhere = true
      raise GiveUp if @nodes.of(Prism::SymbolNode).any? { |n| RUNS.include?(n.unescaped.to_sym) }

      @nodes.of(Prism::YieldNode).each { |n| heat(n) }
      @nodes.grep(Prism::CallNode).each do |n|
        heat(n) if n.receiver && RUNS.include?(n.name)
        block_value(n) if n.block.is_a?(Prism::BlockArgumentNode)
      end
    end

    def argument(n, args)
      c = @parent[args]
      return enclosing(c, Prism::DefNode).then { |d| d ? name(:def, d.name) : raise(GiveUp) } if c.is_a?(Prism::ReturnNode)

      if c.is_a?(Prism::YieldNode)
        d = enclosing(c, Prism::DefNode) or raise GiveUp
        return @nodes.each { |x| x.is_a?(Prism::CallNode) && x.name == d.name && x.block && (x.block.is_a?(Prism::BlockNode) ? parameters(x.block.parameters) : raise(GiveUp)) }
      end
      raise GiveUp unless c.is_a?(Prism::CallNode)

      if model_call?(c)
        raise GiveUp unless ALL_PATHS.include?(c.name) || args.arguments.first.equal?(n) || (c.receiver.name == :Dir && c.name == :[])
        return c.block.is_a?(Prism::BlockNode) ? parameters(c.block.parameters) : handed_block(c) if %i[glob chdir].include?(c.name) && c.block
        return @checked[c] = true if @checked && %i[basename readlink].include?(c.name)

        heat(c) if PATH_VALUES.include?(c.name) || c.name == :mktmpdir
      elsif c.name == :+ then heat(c)
      elsif cut?(c) || compared?(c) then nil
      elsif c.name == :call
        any_proc
      elsif c.name == :open && c.receiver.nil? && args.arguments.first.equal?(n) then nil
      elsif %i[p puts print].include?(c.name) && c.receiver.nil? && !n.is_a?(Prism::SplatNode)
        # 中身に、わからない部分があれば、動いたときに止める
        (@displayed ||= {}.compare_by_identity)[n] = true
      else
        made = c.name == :new ? :initialize : c.name
        defs = @nodes.grep(Prism::DefNode).select { |d| d.name == made }
        # 組み込みのクラスにない名前なら、受け手が何でも、このファイルの def のどれかを呼ぶ
        raise GiveUp if defs.empty? || (c.receiver && !c.receiver.is_a?(Prism::SelfNode) && !c.receiver.is_a?(Prism::ConstantReadNode) && c.name != :new && !(c.name == :open && defs.all? { |d| apart_open?(d) }) && (BUILTIN.key?(c.name) || known_name?(c.name)))

        defs.each { |d| (one = receiving(n, args, d.parameters)) ? name(:local, one.name) : parameters(d.parameters) }
      end
    end

    # どの Proc が受け取るかわからないので、全部を見る。`&block` で受け取ったブロックも Proc になる
    def any_proc
      kept = @nodes.of(Prism::DefNode).select { |d| d.parameters&.block.is_a?(Prism::BlockParameterNode) }.map(&:name)
      @nodes.of(Prism::LambdaNode, Prism::BlockNode).each do |x|
        parameters(x.parameters) if x.is_a?(Prism::LambdaNode) || (x.is_a?(Prism::BlockNode) && (%i[lambda proc new].include?(@parent[x].name) || kept.include?(@parent[x].name)))
      end
    end

    # `Dir.chdir(dir, &block)` が、渡されたブロックに渡す dir
    def handed_block(c)
      raise GiveUp unless c.block.is_a?(Prism::BlockArgumentNode) && c.block.expression.is_a?(Prism::LocalVariableReadNode)

      any_proc
    end

    # 引数 n を受け取る仮引数。必ず渡す引数だけの def で、位置から決まるときだけ
    def receiving(n, args, ps)
      return if ps.nil? || args.arguments.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      return if ps.optionals.any? || ps.rest || ps.posts.any? || ps.keywords.any? || ps.keyword_rest || ps.block || ps.requireds.size != args.arguments.size

      one = ps.requireds[args.arguments.index { |a| a.equal?(n) }]
      one if one.is_a?(Prism::RequiredParameterNode)
    end

    # `path.sub(dir, "D")`・`path.delete_prefix(dir)`。頭のわからない部分がなくなる
    def cut?(c)
      as = c.arguments&.arguments || []
      return false if c.receiver.nil? || c.safe_navigation? || c.block || as.size != { sub: 2, delete_prefix: 1 }[c.name] || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::RegularExpressionNode) }

      (@cuts ||= {}.compare_by_identity)[c] = true
    end

    # `Dir.glob(x) == [path]`
    def compared?(c)
      return false unless %i[== !=].include?(c.name) && c.receiver && c.arguments&.arguments&.size == 1

      (@compared ||= {}.compare_by_identity)[c] = true
    end

    def receiver(n, c)
      raise GiveUp unless c.receiver.equal?(n)

      if n.is_a?(Prism::CallNode) && n.name == :mktmpdir && n.block then raise GiveUp end
      return if cut?(c) || compared?(c)

      if c.name == :end_with? && c.arguments&.arguments&.size == 1 && c.arguments.arguments[0].is_a?(Prism::StringNode) && !c.safe_navigation?
        (@endings ||= {}.compare_by_identity)[c] = true
        return
      end
      plain = c.arguments.nil? && c.block.nil?
      if plain && %i[size length count sort].include?(c.name)
        (@measured ||= {}.compare_by_identity)[c] = true
        return c.name == :sort ? heat(c) : nil
      end
      keep = KEEPS.fetch(c.name) { raise GiveUp }
      raise GiveUp if c.block && !c.block.is_a?(Prism::BlockNode)

      parameters(c.block.parameters) if c.block
      # `map { … }` の値は、ブロックの値が含むときだけ、わからない部分を含む
      return if c.block && %i[map collect flat_map filter_map].include?(c.name)

      heat(c) if keep
    end

    # --- 書き換え ---

    def constant(n)
      return socket_constant(n) if SocketForms::CLASSES.include?(n.name)

      c = @parent[n]
      if stat_class?(c)
        up = @parent[c]
        return unless up.is_a?(Prism::CallNode) && up.name == :new

        (@helpers ||= []) << :stat
        return @edits[up] = -> { "Files__sr.stat(#{text(up.arguments.arguments[0])}, \"rb_file_s_stat\")" }
      end
      return unless c.is_a?(Prism::ConstantPathNode)

      at, value = known_constant(n)
      @edits[at] = -> { constant_text(value) }
    end

    # `File::X`・`IO::X`・`File::Constants::X` の n から、定数全体のノードと値の文面。知らない定数なら nil
    def known_constant(n)
      c = @parent[n]
      home = n.name
      if home == :File && c.name == :Constants
        c = @parent[c]
        home = :Constants
      end
      return if !c.is_a?(Prism::ConstantPathNode) || @parent[c].is_a?(Prism::ConstantPathNode)

      value = CONSTANTS[home]&.fetch(c.name.to_s, nil)
      value && [c, value.to_s]
    end

    # 凍結した文字列。`-` を定義し直すファイルでは使えない
    def constant_text(value)
      return value unless value.start_with?('"')
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == :-@ }

      "(-#{value})"
    end

    # ほかに代わりのクラスの要る使い方がなければ、定数だけを値にする
    def constants_only
      return if @reads.empty? || own_names?

      @reads.each do |n|
        next unless @parent[n].is_a?(Prism::ConstantPathNode)

        at, value = known_constant(n)
        @edits[at] = -> { constant_text(value) } if at
      end
    end

    # File・IO という名前を、このファイルのクラスやモジュールか定数が使うか
    def own_names?
      @nodes.any? do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode then n.constant_path.slice.match?(/\b(?:File|IO|Dir|Constants)\b/)
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantPathWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantOperatorWriteNode
          t = n.respond_to?(:target) ? n.target.slice : n.name.to_s
          t.match?(/\b(?:File|IO|Dir|Constants)\b/)
        end
      end
    end

    # 凍結した File や Dir は、書き込みや読み込みが FrozenError になる。代わりのクラスは凍結を写さないので、凍結するところで止める
    LITERALS = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::HashNode, Prism::RangeNode, Prism::RegularExpressionNode, Prism::SymbolNode, Prism::IntegerNode, Prism::FloatNode].freeze

    def freezing(n)
      raise GiveUp if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) ? @reopened.any? : n.safe_navigation? || heredocs_in?(n)
      return if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || LITERALS.include?(n.receiver.class) || n.arguments

      (@helpers ||= []) << :"#{PREFIX}freezable"
      @edits[n] = -> { "Files__sr.#{PREFIX}freezable(#{text(n.receiver)}).freeze" }
    end

    def call(n)
      as = n.arguments&.arguments.to_a
      if n.name == :freeze then freezing(n)
      elsif n.receiver.nil?
        case n.name
        when :require then @edits[n] = -> { "nil" } if as[0].is_a?(Prism::StringNode) && ["tmpdir", "stringio", "io/wait", *("socket" if sockets?)].include?(as[0].unescaped)
        when :open
          raise GiveUp if as.empty?

          @edits[n] = -> { "File.#{inner(n)}" }
        end
      elsif @cuts&.key?(n) then helper_call(n, :without, [n.receiver, *as], as.size == 1 ? ', ""' : "")
      elsif @compared&.key?(n)
        helper_call(n, :same?, [n.receiver, *as])
        was = @edits[n]
        @edits[n] = -> { "!#{instance_exec(&was)}" } if n.name == :!=
      elsif @endings&.key?(n) then helper_call(n, :"#{PREFIX}ends?", [n.receiver, *as])
      elsif @measured&.key?(n) then helper_call(n, n.name == :sort ? :sorted : :counted, [n.receiver])
      elsif model_call?(n) && @checked&.key?(n) then @edits[n] = -> { "Files__sr.shown(#{inner(n)})" }
      elsif model_call?(n) && n.receiver.name == :Dir && n.name == :[] then square(n, as)
      elsif listed?(n) then helper_call(n, :listed, as, ", #{n.name == :foreach}")
      elsif model_call?(n)
        if n.name == :tmpdir then @edits[n] = -> { TEMP }
        elsif wait?(n) then wait(n, as)
        elsif as.any?(Prism::SplatNode) then splat_call(n, as)
        elsif as.last.is_a?(Prism::KeywordHashNode) then keyword_call(n, n.name, as)
        elsif n.name == :new && n.receiver.name == :File then replace_name(n, "File.open")
        elsif n.name == :umask && as.size == 1 && !value_used?(n)
          (@helpers ||= []) << :set_umask
          replace_name(n, "Files__sr.set_umask")
        elsif model_of(n) != n.receiver.name then replace_name(n, "File.#{n.name}")
        end
      elsif as.last.is_a?(Prism::KeywordHashNode) then (sockets? && quiet_socket(n, as)) || keyword_method(n, as)
      elsif %i[puts print printf].include?(n.name) && !stream?(n.receiver)
        writing(n, as) { text(n.receiver) }
      end
    end

    # 開いたものへの `x.puts(…)` など。to は x の文面
    def writing(n, as, &to)
      raise GiveUp if n.safe_navigation? || n.block || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || heredocs_in?(a) }

      list = -> { "[#{as.map { |a| text(a) }.join(", ")}]" }
      @edits[n] = if n.name == :printf then -> { "Files__sr.printf_on(#{instance_exec(&to)}, [#{"format(#{as.map { |a| text(a) }.join(", ")})" if as.any?}])" }
                  else -> { "Files__sr.#{n.name}_on(#{instance_exec(&to)}, #{list.call})" }
                  end
      (@helpers ||= []) << :"#{n.name}_on"
    end

    def helper_call(n, name, args, more = "")
      raise GiveUp if args.any? { |a| heredocs_in?(a) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::SplatNode) }

      (@helpers ||= []) << name
      @edits[n] = -> { "Files__sr.#{name}(#{args.map { |a| text(a) }.join(", ")}#{more})" }
    end

    # `Dir["*.rb", base: d]`
    def square(n, as)
      raise GiveUp if n.block || heredocs_in?(n)

      given = {}
      if as.last.is_a?(Prism::KeywordHashNode)
        as.last.elements.each { |e| given[e.key.is_a?(Prism::SymbolNode) && simple_value?(e.value) ? e.key.unescaped : raise(GiveUp)] = e.value }
        raise GiveUp unless (given.keys - %w[base sort]).empty?

        as = as[0...-1]
      end
      (@helpers ||= []) << :aref
      @edits[n] = -> { "Files__sr.aref([#{as.map { |a| text(a) }.join(", ")}], #{given["base"] ? text(given["base"]) : "nil"}, #{given["sort"] ? text(given["sort"]) : "true"})" }
    end

    # `Dir.foreach(d).sort` のように、すぐ使い切る Enumerator
    LISTED = %i[to_a sort map collect select filter reject first count include? sort_by each_with_index entries to_set partition].freeze

    def listed?(n)
      model_call?(n) && n.receiver.name == :Dir && %i[foreach each_child].include?(n.name) && n.block.nil? && n.arguments&.arguments&.size == 1 &&
        (c = @parent[n]).is_a?(Prism::CallNode) && c.receiver.equal?(n) && LISTED.include?(c.name) && !c.safe_navigation?
    end

    # メソッドの名前（受け手も含む）だけを変える
    def replace_name(n, name) = @edits[n] = -> { "#{name}#{render(n.message_loc.end_offset, n.location.end_offset, [n.arguments, n.block].compact)}" }

    def stream?(r) = (r.is_a?(Prism::GlobalVariableReadNode) && %i[$stdout $stderr $>].include?(r.name)) || (r.is_a?(Prism::ConstantReadNode) && %i[STDOUT STDERR].include?(r.name))

    # --- 代わりのクラスの文面 ---

    def mentioned
      @mentioned ||= @nodes.flat_map { |n|
        case n
        when Prism::CallNode then [n.name]
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then [n.read_name, n.write_name]
        when Prism::CallTargetNode then [n.name]
        when Prism::SymbolNode, Prism::StringNode then n.unescaped.valid_encoding? && n.unescaped.match?(/\A[a-zA-Z_]\w*[?!=]?\z/) ? [n.unescaped.to_sym] : []
        else []
        end
      }.uniq
    end

    # 代わりのクラスにない IO・File のメソッド
    def self.missing = @missing ||= (IO.instance_methods(false) | File.instance_methods(false)) - library.values_at(:IO, :File).flat_map(&:keys).map(&:last) - %i[puts print printf to_io to_path]

    # 代わりのクラスにない Dir のメソッド（読む位置・番号など）
    def self.missing_dir = @missing_dir ||= Dir.instance_methods(false) - library[:Dir].keys.map(&:last) - %i[to_path]

    def links? = @links ||= mentioned.include?(:symlink)

    def modes? = @modes ||= mentioned.intersect?(MODES)

    # 自分のソースのファイルを扱いうるか
    def own? = @own_file.nil? ? @own_file = @nodes.any? { |n| n.is_a?(Prism::SourceFileNode) && !started?(@parent[n]) && !(@parent[n].is_a?(Prism::ArgumentsNode) && started?(@parent[@parent[n]])) } : @own_file

    # `if __FILE__ == $0`
    def started?(c) = c.is_a?(Prism::CallNode) && c.name == :==

    # 中身を読むもの
    CONTENTS = %i[read gets readline readlines foreach binread each_line each_char each_byte each_codepoint each getc getbyte readchar readbyte readpartial sysread pread read_nonblock size size? stat lstat zero? empty? eof? eof copy_stream
                  map to_a first lines pos= seek ungetc ungetbyte].freeze

    # 起動したファイルの文面。名前の形をした文字が残らないように、全部を番号で書く
    def own_text
      return "nil" unless mentioned.intersect?(CONTENTS)
      raise GiveUp if @counter.original.nil? || SourceRewrite.merged?(@counter.original) || @counter.original.bytesize > 65_536

      "\"#{@counter.original.each_byte.map { |b| format("\\x%02x", b) }.join}\""
    end

    # 標準出力・標準エラー出力も値として使うか。そのオブジェクトは、後の StreamPass がこの IO から作る
    def std?
      return @std unless @std.nil?

      @std = @nodes.any? do |n|
        case n
        when Prism::GlobalVariableReadNode, Prism::ConstantReadNode
          %i[$stdout $stderr $> STDOUT STDERR].include?(n.name) && !((c = @parent[n]).is_a?(Prism::CallNode) && c.receiver.equal?(n) && %i[puts print printf sync= flush].include?(c.name))
        when Prism::GlobalVariableWriteNode, Prism::GlobalVariableTargetNode then %i[$stdout $stderr $>].include?(n.name)
        when Prism::CallNode then (n.receiver.nil? && %i[warn putc].include?(n.name)) || n.name == :display
        end
      end
    end

    # `f.each_char`・`File.foreach(path)` のように、ブロックなしで呼んで、Enumerator を受け取る形があるか
    def lazy? = @lazy ||= @nodes.grep(Prism::CallNode).any? { |n| LAZY.include?(n.name) && n.block.nil? && n.receiver && !listed?(n) }

    def meta? = @meta ||= mentioned.intersect?(META) || stats? || permitted?

    # 権限を決めてファイルを作る形（`File.open(path, "w", 0600)`・`perm: 0600`）があるか
    def permitted? = code.match?(/\bperm:/n) || @nodes.grep(Prism::CallNode).any? { |n| model_call?(n) && %i[open new].include?(n.name) && n.arguments&.arguments.to_a.grep_v(Prism::KeywordHashNode).size > 2 }

    def stats? = @stats ||= code.match?(/\bFile::Stat\b/n) || mentioned.intersect?(META - %i[chmod umask utime lutime identical? link])

    def definitions
      lib = library
      # File::Stat は最後に置く
      lib = lib.except(STAT.to_sym, *(:LinkData__sr unless links?)).merge(stats? ? lib.slice(STAT.to_sym) : {})
      names = mentioned + ALWAYS + %i[each inspect] + @bare.to_a
      queue = lib.flat_map { |k, ds| ds.keys.select { |own, m| k == :Files__sr ? @helpers&.include?(m) : k == :Sockets__sr ? @socket_helpers&.include?(m) : ALWAYS.include?(m) || (own ? wanted?(k, m) : names.include?(m) && (k != :Dir || opens_dirs?)) }.map { |m| [k, m] } }
      queue.concat(@keyword_calls || [])
      queue.push([:Files__sr, [true, :__sr_self_file]]) if own?
      queue.push([:IO, [true, :__sr_standard]], [:IO, [false, :write]], [:IO, [false, :putc]], [:IO, [false, :<<]]) if std?
      queue << [STAT.to_sym, [false, :<=>]] if stats?
      seen = {}
      while (k = queue.shift)
        next if seen[k]

        seen[k] = true
        used = descendants(lib[k[0]][k[1]])
        used.grep(Prism::CallNode).each { |c| edges(lib, k, c).each { |x| queue << x unless seen[x] } }
      end
      stubs = ((FilePass.missing - lib[:IO].keys.map(&:last) - (lib[:BasicSocket] || {}).keys.map(&:last)) & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"IO##{m}\")" }
      # File::Stat にはあって File にはないもの。`[File.stat(x), f].map(&:ftype)` のように、どちらにも呼ばれる
      stubs += (File::Stat.instance_methods(false) - File.instance_methods & mentioned).map { |m| "def #{m}(*xs) = raise(NoMethodError, \"undefined method '#{m}' for an instance of \#{self.class}\")" } if stats?
      texts = lib.map do |c, ds|
        own = ds.filter_map { |m, d| LibraryPass.one_line(d.slice) if seen[[c, m]] }
        own.insert(1, "include Comparable") if c == STAT.to_sym
        own.insert(1, "include Enumerable") if c == :IO || (c == :Dir && seen[[:Dir, [false, :each]]])
        own.concat(stubs) if c == :IO
        own.concat((FilePass.missing_dir & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"Dir##{m}\")" }) if c == :Dir && opens_dirs?
        # Dir.glob の定義は、base に Dir が渡されたときだけこれを呼ぶ
        own << "def #{PREFIX}base = nil" if c == :Dir && !dir_objects? && seen[[:Files__sr, [true, :glob]]]
        own.concat((SocketForms.absent(c) & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"#{c.to_s.delete_suffix("__sr")}##{m}\")" }) if sockets?
        head = { Files__sr: "module Files__sr", File: "class File < IO" }.fetch(c) { sockets? ? socket_head(c) : "class #{c}" }
        own.concat((File::Stat.instance_methods(false) - lib[c].keys.map(&:last) & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"File::Stat##{m}\")" }) if c == STAT.to_sym
        "#{head}; #{own.join("; ")}; end; "
      end
      # NamespacePass が外に出し、名前を見せる所を直す
      if stats?
        stat = texts.pop.sub(STAT, "Stat")
        i = lib.keys.index(:File)
        texts[i] = texts[i].sub(/end; \z/) { "#{stat}end; " }
        texts = texts.map { |x| x.gsub(STAT, "File::Stat") }
      end
      "require \"stringio\"; #{"class SocketError < StandardError; end; " if sockets?}$#{PREFIX}files = {}; $#{PREFIX}new_dirs = {}; $#{PREFIX}dirs = 0; $#{PREFIX}cwd = \".\";#{" $#{PREFIX}dir_meta = {}; $#{PREFIX}umask = nil; $#{PREFIX}first_umask = nil;" if meta?}#{" $#{PREFIX}ports = [];" if sockets?} $#{PREFIX}error_texts = #{error_texts?}; #{errors(texts.join)}#{"Files__sr.#{PREFIX}self_file(__FILE__, #{own_text}); " if own?}"
    end

    # システムコールの例外の名前が出てこないファイルでは、起きたら対象外で止める（クラスの定義を足すと、読めなくなる書き方がある）
    def errors(text)
      return text if code.match?(/\b(?:Errno|SystemCallError)\b/n) || shown_errors?

      text.gsub(/raise\(Errno::\w+(?:, (?:"\#\{(?:Files__sr\.)?__sr_failed\(.*?\)\}"|msg))?\)/, "#{PREFIX}out_of_model(\"a system call error\")")
    end

    # 名前がなくても、受け取った例外のクラスをすぐに表示する形か
    def shown_errors?
      names = @nodes.grep(Prism::RescueNode).filter_map(&:reference).grep(Prism::LocalVariableTargetNode).map(&:name)
      return false if names.empty? || code.match?(ErrnoPass::HIDDEN)

      classes = @nodes.grep(Prism::CallNode).select { |n| n.name == :class && n.receiver }
      classes.any? && classes.all? { |n| n.receiver.is_a?(Prism::LocalVariableReadNode) && names.include?(n.receiver.name) && ((up = @parent[n]).is_a?(Prism::ArgumentsNode) ? %i[p puts].include?(@parent[up].then { |c| c.is_a?(Prism::CallNode) && c.receiver.nil? && c.name }) : up.is_a?(Prism::CallNode) && %i[name to_s].include?(up.name)) }
    end

    # 例外の文を読みうるか。例外の値の使い方が、クラスを聞くものだけなら読まない
    def error_texts?
      names = @nodes.grep(Prism::RescueNode).filter_map(&:reference)
      return true if @nodes.grep(Prism::GlobalVariableReadNode).any? { |n| n.name == :$! } || !names.all?(Prism::LocalVariableTargetNode)

      names = names.map(&:name)
      @nodes.any? do |n|
        next if !n.is_a?(Prism::LocalVariableReadNode) || !names.include?(n.name)

        up = @parent[n]
        !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[class is_a? kind_of? instance_of? errno nil?].include?(up.name))
      end
    end

    # 代わりのクラスの定義 k の中の呼び出し c が呼びうる定義
    def edges(lib, k, c)
      own = c.receiver.is_a?(Prism::ConstantReadNode) ? c.receiver.name : (k[0] if (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)) && k[1][0])
      return lib[own]&.key?([true, c.name]) ? [[own, [true, c.name]]] : own == :Dir && c.name == :new ? [[:Dir, [false, :initialize]]] : [] if own

      lib.keys.select { |x| lib[x].key?([false, c.name]) && (x != :Dir || dir_objects?) && handle?(x, c) }.map { |x| [x, [false, c.name]] }
    end

    # 定義の中で、代わりのクラスのオブジェクトの入る変数
    HANDLES = %i[a b f o d r w @peer @data].freeze

    def handle?(x, c)
      c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode) || c.name.start_with?(PREFIX) || (c.receiver.respond_to?(:name) && (HANDLES.include?(c.receiver.name) || (sockets? && SocketForms::HANDLES.include?(c.receiver.name)) || c.receiver.name == :writer)) || (x == :FileData__sr && c.name == :io)
    end

    def opens_dirs? = @opens_dirs ||= @nodes.grep(Prism::CallNode).any? { |n| model_call?(n) && n.receiver.name == :Dir && %i[new open].include?(n.name) }

    # 開いた Dir のオブジェクトを作るか。`Dir.foreach` は中で開く
    def dir_objects? = opens_dirs? || @nodes.grep(Prism::CallNode).any? { |n| model_call?(n) && n.receiver.name == :Dir && n.name == :foreach }

    def wanted?(k, m) = @nodes.grep(Prism::CallNode).any? { |n| (model_call?(n) && (class_owner(n) || model_of(n)) == k && (n.name == m || (n.name == :new && m == :open))) || (k == :File && m == :open && n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :open) }
  end
end
