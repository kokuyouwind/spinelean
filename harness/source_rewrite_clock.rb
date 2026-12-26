# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # `Process.clock_gettime(Process::CLOCK_MONOTONIC)` を、外から渡すナノ秒の列（`__sr_clock`。harness/ast.rb が定数 `$%clock` に読む）の
  # 先頭を取り出す関数にする（docs/decisions/2026-12-25-current-time-input.md）。`Time.now` は TimePass が同じ列から読む
  class ClockPass < Pass
    include Prelude

    CLOCKS = %w[REALTIME MONOTONIC PROCESS_CPUTIME_ID].map { "Process::CLOCK_#{_1}" }.freeze
    # 単位の名前 => ナノ秒 n からの値
    UNITS = { float_second: "n / 1000000000.0", float_millisecond: "n / 1000000.0", float_microsecond: "n / 1000.0",
              second: "n.div(1000000000)", millisecond: "n.div(1000000)", microsecond: "n.div(1000)", nanosecond: "n" }.freeze

    private

    def plan
      return unless @src.include?("clock_gettime")
      return if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.slice.match?(/\bProcess\z/) }

      calls = @nodes.grep(Prism::CallNode).select { _1.name == :clock_gettime }
      units = calls.map { unit_of(_1) }
      # 読めない形が残れば、ファイルごと読まない（残りが本物の時計を読むと、列の時刻と食い違う）
      return if calls.empty? || units.any?(&:nil?)

      calls.zip(units) { |c, u| @edits[c] = -> { "#{PREFIX}clock_#{u}()" } }

      prepend_definitions do
        units.uniq.map { |u|
          "def #{PREFIX}clock_#{u}; n = #{PREFIX}clock.shift; " \
            "#{PREFIX}out_of_model(\"more readings of the clock than the input has\") if n.nil?; #{UNITS[u]}; end;"
        }.join(" ")
      end
    end

    # 読める形なら、単位の名前
    def unit_of(c)
      return unless c.receiver&.slice == "Process" && c.block.nil? && !c.safe_navigation?

      id, unit, *more = c.arguments&.arguments.to_a
      return unless id && CLOCKS.include?(id.slice) && more.empty? && (unit.nil? || (unit.is_a?(Prism::SymbolNode) && UNITS.key?(unit.unescaped.to_sym)))

      unit ? unit.unescaped.to_sym : :float_second
    end
  end
end
