# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_lazy"

module SourceRewrite
  # `Process.clock_gettime(Process::CLOCK_MONOTONIC)` を、外から渡すナノ秒の列（`__sr_clock`。harness/ast.rb が定数 `$%clock` に読む）の
  # 先頭を取り出す関数にする（docs/decisions/2026-12-25-current-time-input.md）。時計の番号や単位を変数に入れたものは、動かすときに調べる
  # （library_sources/process.rb。docs/decisions/2026-12-29-file-streams.md）。`Time.now` は TimePass が同じ列から読む
  class ClockPass < Pass
    include Prelude

    CLOCKS = %w[REALTIME MONOTONIC PROCESS_CPUTIME_ID THREAD_CPUTIME_ID MONOTONIC_RAW REALTIME_COARSE MONOTONIC_COARSE BOOTTIME TAI].map { "Process::CLOCK_#{_1}" }.freeze
    # 単位の名前 => ナノ秒 n からの値
    UNITS = { float_second: "n / 1000000000.0", float_millisecond: "n / 1000000.0", float_microsecond: "n / 1000.0",
              second: "n.div(1000000000)", millisecond: "n.div(1000000)", microsecond: "n.div(1000)", nanosecond: "n" }.freeze

    private

    def plan
      return unless @src.match?(/clock_get(?:time|res)/n)
      return if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| n.constant_path.slice.match?(/\bProcess\z/) }

      calls = @nodes.grep(Prism::CallNode).select { %i[clock_gettime clock_getres].include?(_1.name) }
      # 読めない形が残れば、ファイルごと読まない（残りが本物の時計を読むと、列の時刻と食い違う）
      return if calls.empty? || !calls.all? { clock?(_1) }

      units = calls.to_h { |c| [c, unit_of(c)] }.compare_by_identity
      calls.each { |c| units[c] ? @edits[c] = -> { "#{PREFIX}clock_#{units[c]}()" } : general(c) }

      prepend_definitions do
        defs = Pieces.new("process.rb").functions
        kept = Pieces.closure(defs, calls.reject { units[_1] }.map { reader(_1) }.uniq)
        kept.map { |m| Pieces.line(defs[m]) }.join + units.values.compact.uniq.map { |u|
          "def #{PREFIX}clock_#{u}; n = #{PREFIX}clock.shift; " \
            "#{PREFIX}out_of_model(\"more readings of the clock than the input has\") if n.nil?; #{UNITS[u]}; end;"
        }.join(" ")
      end
    end

    # 引数の数の決まった、Process の時計の読み取りか。`**h` だけの引数は、h が空なら渡らない
    def clock?(c)
      args = c.arguments&.arguments.to_a
      ["Process", "::Process"].include?(c.receiver&.slice) && c.block.nil? && !c.safe_navigation? && args.size.between?(1, 2) && !args[0].is_a?(Prism::KeywordHashNode) &&
        args.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) || (a.is_a?(Prism::KeywordHashNode) && a.elements.none?(Prism::AssocNode)) }
    end

    def reader(c) = c.name == :clock_gettime ? :"#{PREFIX}clock_read" : :"#{PREFIX}clock_step"

    # 時計の番号か単位が、文面では決まらない形
    def general(c)
      @edits[c] = lambda do
        id, unit = c.arguments.arguments
        "#{reader(c)}(#{text(id)}#{unit && ", #{unit.is_a?(Prism::KeywordHashNode) ? "{ #{text(unit)} }" : text(unit)}"})"
      end
    end

    # 書いてある時計と単位が読める形なら、単位の名前
    def unit_of(c)
      id, unit = c.arguments.arguments
      return unless c.name == :clock_gettime && CLOCKS.include?(id.slice.delete_prefix("::")) && (unit.nil? || (unit.is_a?(Prism::SymbolNode) && UNITS.key?(unit.unescaped.to_sym)))

      unit ? unit.unescaped.to_sym : :float_second
    end
  end
end
