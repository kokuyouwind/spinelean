# frozen_string_literal: true

module SourceRewrite
  # FilePass のうち、`require "socket"` のあるファイルだけで使うもの（docs/decisions/2026-12-25-program-sockets.md）。
  #
  #   s = TCPServer.new("127.0.0.1", 0)    s = TCPServer.new("127.0.0.1", 0)   （同じプログラムの中だけでつながる代わりのクラス）
  #   Socket::AF_INET                      2
  #   c.accept_nonblock(exception: false)  Sockets__sr.quiet_accept(c, false)
  #
  # 代わりのクラスは harness/library_sources/sockets.rb
  module SocketForms
    SOURCE = File.join(__dir__, "library_sources", "sockets.rb")
    CLASSES = %i[BasicSocket IPSocket TCPSocket TCPServer UDPSocket UNIXSocket UNIXServer Socket Addrinfo].freeze
    # Linux の値
    NUMBERS = {
      AF_INET: 2, AF_INET6: 10, AF_UNIX: 1, AF_UNSPEC: 0, PF_INET: 2, PF_INET6: 10, PF_UNIX: 1, PF_UNSPEC: 0,
      SOCK_STREAM: 1, SOCK_DGRAM: 2, SOCK_RAW: 3, SOCK_SEQPACKET: 5, SOL_SOCKET: 1, SO_REUSEADDR: 2, SO_REUSEPORT: 15, SO_KEEPALIVE: 9,
      SO_BROADCAST: 6, SO_TYPE: 3, SO_ERROR: 4, SO_LINGER: 13, SO_RCVBUF: 8, SO_SNDBUF: 7, SO_RCVTIMEO: 20, SO_SNDTIMEO: 21,
      IPPROTO_IP: 0, IPPROTO_TCP: 6, IPPROTO_UDP: 17, IPPROTO_IPV6: 41, IPV6_V6ONLY: 26, TCP_NODELAY: 1, TCP_KEEPIDLE: 4, TCP_KEEPINTVL: 5,
      TCP_KEEPCNT: 6, SHUT_RD: 0, SHUT_WR: 1, SHUT_RDWR: 2, MSG_PEEK: 2, MSG_OOB: 1, MSG_DONTWAIT: 64, MSG_WAITALL: 256,
      MSG_NOSIGNAL: 16384, SOMAXCONN: 4096, INADDR_ANY: 0, INADDR_LOOPBACK: 2130706433, AI_PASSIVE: 1, AI_NUMERICHOST: 4, NI_NUMERICHOST: 1, NI_NUMERICSERV: 2,
      NI_DGRAM: 16, NI_MAXHOST: 1025, EAI_AGAIN: -3, EAI_BADFLAGS: -1, EAI_FAIL: -4, EAI_FAMILY: -6, EAI_MEMORY: -10, EAI_NONAME: -2,
      EAI_SERVICE: -8, EAI_SOCKTYPE: -7, IFF_UP: 1, IFF_LOOPBACK: 8, IFF_BROADCAST: 2, IFF_DEBUG: 4, IFF_MULTICAST: 4096, IFF_RUNNING: 64,
      IPPORT_USERRESERVED: 5000, IPPORT_RESERVED: 1024, SCM_RIGHTS: 1, IPPROTO_ICMP: 1, INADDR_NONE: 4294967295, INADDR_BROADCAST: 4294967295
    }.freeze
    # 空いているポートの番号の代わりの値（Integer でない）を渡すと、CRuby と違う答えになる呼び出し
    NUMERIC = /\b(?:pack|format|sprintf|printf|Integer|Float|cover\?|between\?|clamp|JSON|Marshal|Thread|fork|spawn|system|refine)\b|%[0-9.]*[dxs]/n
    # sockaddr の文字列を作る呼び出し
    ADDRESS = /sockaddr|getsockname|getpeername/n
    HANDLES = %i[so ad po f d a b x @far].freeze
    QUIET = { accept_nonblock: 0, recv_nonblock: 2, recvfrom_nonblock: 2, connect_nonblock: 1 }.freeze
    COMPARE = { :> => :above, :>= => :above_or, :< => :below, :<= => :below_or }.freeze
    # 代わりの値が受け取ると CRuby と違う結果になる演算
    OPERATORS = %i[+ - * / % ** & | ^ >> < > <= >= <=> -@ +@ ~].freeze
    # CRuby のソケットのクラスにあって、代わりのクラスにないメソッド
    ABSENT = {
      BasicSocket: %i[sendmsg sendmsg_nonblock recvmsg recvmsg_nonblock getpeereid binmode? pwrite sysseek to_i wait_readable wait_writable external_encoding internal_encoding set_encoding],
      TCPServer: %i[sysaccept], UNIXSocket: %i[send_io recv_io], UNIXServer: %i[sysaccept], Socket: %i[sysaccept ipv6only!],
      Addrinfo: %i[bind connect connect_from connect_internal connect_to family_addrinfo getnameinfo listen marshal_dump marshal_load ipv6_linklocal?
                   ipv6_mc_global? ipv6_mc_linklocal? ipv6_mc_nodelocal? ipv6_mc_orglocal? ipv6_mc_sitelocal? ipv6_multicast? ipv6_sitelocal? ipv6_to_ipv4
                   ipv6_unique_local? ipv6_v4compat? ipv6_v4mapped?],
      SocketOption__sr: %i[byte linger unpack ipv4_multicast_ttl ipv4_multicast_loop]
    }.freeze
    # 代わりの値のクラス => CRuby での値のクラス
    STANDS = { Port__sr: Integer, SocketAddress__sr: String }.freeze
    INTEGERS = %w[Integer Numeric Comparable].freeze

    def self.library
      @library ||= Prism.parse(File.read(SOURCE, encoding: "UTF-8")).value.statements.body.select(&:body).to_h do |n|
        [n.constant_path.slice.to_sym, [(n.superclass&.slice if n.is_a?(Prism::ClassNode)), n.is_a?(Prism::ModuleNode), n.body.body.grep(Prism::DefNode).to_h { |d| [[!d.receiver.nil?, d.name], d] }]]
      end
    end

    # クラス c に足す、呼ばれたら対象外で止まるメソッドの名前
    def self.absent(c)
      @absent ||= ABSENT.merge(STANDS.to_h { |k, real| [k, (real.instance_methods - Object.instance_methods).grep(/\A[a-z]\w*[?!]?\z/).grep_v(/\Ato_(?:str|int|sym)\z/) - library[k].last.keys.map(&:last) + %i[frozen?]] })
      @absent.fetch(c, [])
    end

    private

    def sockets?
      return @sockets unless @sockets.nil?

      @sockets = @nodes.grep(Prism::CallNode).any? { |n| n.name == :require && n.receiver.nil? && n.arguments&.arguments&.first.then { |a| a.is_a?(Prism::StringNode) && a.unescaped == "socket" } }
    end

    def check_sockets
      raise GiveUp if code.match?(NUMERIC) && !packs_literals? && @nodes.grep(Prism::CallNode).any? { |n| free_port?(n) }
      raise GiveUp if @nodes.grep(Prism::IntegerNode).any? { |n| n.value.between?(32_768, 60_999) }

      @nodes.each do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode
          next if namesake?(n) || adds_to_socket?(n)
          raise GiveUp if CLASSES.include?(n.constant_path.name) || CLASSES.include?(n.is_a?(Prism::ClassNode) && n.superclass.respond_to?(:name) ? n.superclass.name : nil)
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode then raise GiveUp if CLASSES.include?(n.name)
        when Prism::WhenNode then raise GiveUp if n.conditions.any? { |c| INTEGERS.include?(c.slice) || c.is_a?(Prism::RangeNode) || (c.slice == "String" && code.match?(ADDRESS)) }
        when Prism::SymbolNode then raise GiveUp if %w[class is_a? kind_of? instance_of? + - * / % ** & | ^ < > <= >= <=>].include?(n.unescaped) && @nodes.grep(Prism::CallNode).any? { |x| free_port?(x) }
        when Prism::CallOperatorWriteNode, Prism::IndexOperatorWriteNode then raise GiveUp if @nodes.grep(Prism::CallNode).any? { |x| free_port?(x) }
        end
      end
    end

    # `module Cable; class Socket; …; end; end` のように中に作った、名前だけが同じクラスか。短い名前で読むのは、どのクラス・モジュールの中でもないところだけ
    def namesake?(n)
      return false unless n.constant_path.is_a?(Prism::ConstantReadNode) && enclosing(n, Prism::ClassNode, Prism::ModuleNode) && CLASSES.include?(n.name)
      return false if n.is_a?(Prism::ClassNode) && n.superclass

      @nodes.of(Prism::ConstantReadNode).none? { |c| c.name == n.name && !c.equal?(n.constant_path) && enclosing(c, Prism::ClassNode, Prism::ModuleNode).then { |k| k && !k.constant_path.equal?(c) } }
    end

    # トップレベルに書いた `class BasicSocket; def probe = …; end`。足すのが、代わりのクラスにも本物にもない名前のメソッドだけで、
    # 中から受け手なしや self で呼ぶのも、このクラスが足したものだけのもの
    def adds_to_socket?(n)
      return false unless n.is_a?(Prism::ClassNode) && n.superclass.nil? && n.constant_path.is_a?(Prism::ConstantReadNode) && CLASSES.include?(n.name) && whole_statement?(n)

      body_defs(n).all? do |d|
        next false unless d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name.match?(/\A[a-z]\w*[?!]?\z/) && !d.name.match?(AddedMethods::CALLED) && !known_name?(d.name)

        descendants(d).drop(1).none? do |x|
          case x
          when Prism::CallNode then (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) && ((known_name?(x.name) && !%i[public_send].include?(x.name)) || prints_as_self?(x.name))
          when Prism::DefNode, Prism::SuperNode, Prism::ForwardingSuperNode then true
          else x.class.name.match?(/::(?:InstanceVariable|ClassVariable)/)
          end
        end
      end
    end

    # トップレベルのメソッドで、ソケットを self にして呼ぶと、中の `puts` などが IO のメソッドになるか
    def prints_as_self?(name)
      tops = @root.statements.body.grep(Prism::DefNode)
      tops.any? { |d| d.name == name } && tops.any? { |d| descendants(d).any? { |x| x.class.name.match?(/::InstanceVariable/) || (x.is_a?(Prism::CallNode) && (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) && IO.method_defined?(x.name) && !Object.method_defined?(x.name)) } }
    end

    # NUMERIC に当たるのが `[1, 2].pack("nn")` だけか
    def packs_literals?
      packs = @nodes.grep(Prism::CallNode).select { |n| n.name == :pack }
      code.scan(NUMERIC).then { |ws| ws.uniq == ["pack"] && ws.size == packs.size } && packs.all? { |n| n.receiver.is_a?(Prism::ArrayNode) && n.receiver.elements.all? { |x| [Prism::IntegerNode, Prism::StringNode, Prism::FloatNode].any? { |k| x.is_a?(k) } } }
    end

    # 0 番のポートに結び付けて、空いているポートをもらうか、つなぐ側になるか
    def free_port?(n) = n.is_a?(Prism::CallNode) && %i[addr peeraddr local_address remote_address getsockname getpeername recvfrom recvfrom_nonblock accept accept_nonblock fileno].include?(n.name)

    # `Socket::AF_INET`・`Socket::Constants::AF_INET`・`Socket::Option`
    def socket_constant(n)
      c = @parent[n]
      return unless c.is_a?(Prism::ConstantPathNode) && n.name == :Socket

      if c.name == :Constants
        c = @parent[c]
        raise GiveUp unless c.is_a?(Prism::ConstantPathNode)
      end
      if c.name == :Option
        up = @parent[c]
        (@keyword_calls ||= []) << [:SocketOption__sr, [up.name != :new, up.name == :new ? :initialize : up.name]] if up.is_a?(Prism::CallNode) && up.receiver.equal?(c) && %i[new int bool].include?(up.name)
        @edits[c] = -> { "SocketOption__sr" }
      else
        v = NUMBERS[c.name] or raise GiveUp
        @edits[c] = -> { v.to_s }
      end
    end

    # 代わりのクラスが値のクラスとして見えうるところ
    def shown_classes
      ports = @nodes.grep(Prism::CallNode).any? { |n| free_port?(n) }
      @nodes.each do |n|
        operator_write(n) if ports && [Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode].any? { |k| n.is_a?(k) }
        next unless n.is_a?(Prism::CallNode) && n.receiver && !n.safe_navigation?

        if n.name == :class && n.arguments.nil? && !(n.receiver.is_a?(Prism::LocalVariableReadNode) && rescue_name?(n.receiver.name)) && !n.receiver.is_a?(Prism::GlobalVariableReadNode)
          @edits[n] = -> { "Sockets__sr.like(#{text(n.receiver)}).class" }
          (@socket_helpers ||= []) << :like
        elsif %i[is_a? kind_of? instance_of?].include?(n.name) && (a = n.arguments&.arguments&.first).is_a?(Prism::ConstantReadNode) && (INTEGERS + ["String"]).include?(a.name.to_s)
          @edits[n] = -> { "Sockets__sr.like(#{text(n.receiver)}).#{n.name}(#{a.name})" }
          (@socket_helpers ||= []) << :like
        elsif n.name == :send && (as = n.arguments&.arguments.to_a).size.between?(2, 4) && !as[0].is_a?(Prism::SymbolNode)
          raise GiveUp if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } || n.block || heredocs_in?(n) || @nodes.grep(Prism::DefNode).any? { |d| d.name == :send }

          @edits[n] = -> { "Sockets__sr.send_on(#{[n.receiver, *as].map { |a| text(a) }.join(", ")})" }
          (@socket_helpers ||= []) << :send_on
        elsif %i[== !=].include?(n.name) && !plain_value?(n.receiver) && !plain_value?(n.arguments.arguments[0])
          @edits[n] = -> { "#{"!" if n.name == :!=}Sockets__sr.same(#{text(n.receiver)}, #{text(n.arguments.arguments[0])})" }
          (@socket_helpers ||= []) << :same
        elsif (helper = COMPARE[n.name]) && n.arguments.arguments[0].is_a?(Prism::IntegerNode)
          @edits[n] = -> { "Sockets__sr.#{helper}(#{text(n.receiver)}, #{text(n.arguments.arguments[0])})" }
          (@socket_helpers ||= []) << helper
        elsif n.name == :=== && (INTEGERS + %w[String Object]).include?(n.receiver.slice)
          @edits[n] = -> { "#{text(n.receiver)} === Sockets__sr.like(#{text(n.arguments.arguments[0])})" }
          (@socket_helpers ||= []) << :like
        elsif ports && OPERATORS.include?(n.name) && !n.call_operator_loc && !heredocs_in?(n)
          operator(n)
        end
      end
    end

    def operator(n)
      value = n.arguments&.arguments&.first
      return if [n.receiver, value].compact.all? { |v| number_or_text?(v) }

      (@socket_helpers ||= []) << :plain
      @edits[n] = if value then -> { "(#{plain_text(n.receiver)} #{n.name} #{plain_text(value)})" }
                  else -> { "(#{n.name.to_s.delete("@")}#{plain_text(n.receiver)})" }
                  end
    end

    def operator_write(n)
      return if heredocs_in?(n)

      (@socket_helpers ||= []) << :plain
      @edits[n] = -> { "(#{n.name} = Sockets__sr.plain(#{n.name}) #{n.binary_operator} #{plain_text(n.value)})" }
    end

    def number_or_text?(n) = plain_value?(n) || n.is_a?(Prism::IntegerNode) || n.is_a?(Prism::FloatNode)

    def plain_text(n) = number_or_text?(n) ? text(n) : "Sockets__sr.plain(#{text(n)})"

    # ポートの番号でないとわかるもの
    def plain_value?(n) = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::ArrayNode, Prism::HashNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::ConstantPathNode].any? { |k| n.is_a?(k) }

    # `IO.select(…)`
    def wait?(n) = sockets? && n.name == :select && n.receiver.name == :IO

    def wait(n, as)
      raise GiveUp if n.block || !as.size.between?(1, 4) || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

      @edits[n] = -> { "Sockets__sr.wait(#{as.map { |a| text(a) }.join(", ")})" }
      (@socket_helpers ||= []) << :wait
    end

    def rescue_name?(name) = @nodes.grep(Prism::RescueNode).any? { |n| n.reference.respond_to?(:name) && n.reference.name == name }

    def socket_head(c)
      parent, mod = SocketForms.library[c]
      "#{mod ? "module" : "class"} #{c}#{" < #{parent}" if parent}"
    end

    # `s.accept_nonblock(exception: false)`
    def quiet_socket(n, as)
      count = QUIET[n.name] or return false
      kh = as.last
      raise GiveUp unless kh.elements.size == 1 && (e = kh.elements[0]).is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "exception" && !n.safe_navigation? && !heredocs_in?(n) && n.block.nil?

      as = as[0...-1]
      raise GiveUp if as.size > count || as.any?(Prism::SplatNode) || !simple_value?(e.value)

      helper = :"quiet_#{n.name.to_s.delete_suffix("_nonblock")}"
      (@socket_helpers ||= []) << helper
      @edits[n] = -> { "Sockets__sr.#{helper}(#{[n.receiver, e.value, *as].map { |a| text(a) }.join(", ")})" }
      true
    end
  end
end
