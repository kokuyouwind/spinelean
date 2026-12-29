# frozen_string_literal: true

require_relative "source_rewrite_clock"

module SourceRewrite
  # Process と Signal の値（docs/decisions/2026-12-29-file-streams.md）。関数は library_sources/process.rb。
  #
  #   Process::WNOHANG              1（Linux の値）
  #   Process.pid・$$               外から渡す整数。ファイルを使うプログラムのものは FilePass が読む
  #   Process.times                 4つの時間を、外から渡す列から作った Process::Tms
  #   Signal.signame(9)・Signal.list   Linux の番号の表
  class ProcessPass < Pass
    include Prelude

    CONSTANTS = {
      CLOCK_REALTIME: 0, CLOCK_MONOTONIC: 1, CLOCK_PROCESS_CPUTIME_ID: 2, CLOCK_THREAD_CPUTIME_ID: 3, CLOCK_MONOTONIC_RAW: 4, CLOCK_REALTIME_COARSE: 5, CLOCK_MONOTONIC_COARSE: 6, CLOCK_BOOTTIME: 7,
      CLOCK_REALTIME_ALARM: 8, CLOCK_BOOTTIME_ALARM: 9, CLOCK_TAI: 11, WNOHANG: 1, WUNTRACED: 2, PRIO_PROCESS: 0, PRIO_PGRP: 1, PRIO_USER: 2,
      RLIM_INFINITY: 18_446_744_073_709_551_615, RLIM_SAVED_MAX: 18_446_744_073_709_551_615, RLIM_SAVED_CUR: 18_446_744_073_709_551_615,
      RLIMIT_CPU: 0, RLIMIT_FSIZE: 1, RLIMIT_DATA: 2, RLIMIT_STACK: 3, RLIMIT_CORE: 4, RLIMIT_RSS: 5, RLIMIT_NPROC: 6, RLIMIT_NOFILE: 7, RLIMIT_MEMLOCK: 8, RLIMIT_AS: 9,
      RLIMIT_SIGPENDING: 11, RLIMIT_MSGQUEUE: 12, RLIMIT_NICE: 13, RLIMIT_RTPRIO: 14, RLIMIT_RTTIME: 15
    }.freeze
    # プロセス番号が名前の一部になりうるもの
    PLACES = /\b(?:File|Dir|IO|FileUtils|Tempfile|Tmpdir|Pathname|open|UNIXServer|UNIXSocket)\b/n

    # 書き換えた文面 text が、時計の列からプロセス番号を取り出すか。記録する側（harness/random_record.rb）に、環境変数で渡す
    def self.drawn(text)
      t = text.b
      { "pid" => "#{PREFIX}process_id(#{PREFIX}clock.shift)", "ppid" => "#{PREFIX}parent_id()" }.filter_map { |k, v| k if t.include?(v) }.join(" ")
    end

    private

    def plan
      return unless code.match?(/\bProcess\b|\bSignal\b|\$\$/n)
      return if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| n.constant_path.slice.match?(/\b(?:Process|Signal|Tms)\z/) }
      # 定数や関数を置き換えるファイルは読まない
      return if @nodes.of(Prism::ConstantWriteNode, Prism::ConstantTargetNode).any? { |n| %i[Process Signal].include?(n.name) }
      return if @nodes.of(Prism::DefNode, Prism::SingletonClassNode).any? { |n| (n.is_a?(Prism::DefNode) ? n.receiver : n.expression)&.slice.to_s.match?(/\A(?:::)?(?:Process|Signal)\z/) }

      used = @nodes.of(Prism::ConstantPathNode, Prism::CallNode).filter_map { |n| n.is_a?(Prism::CallNode) ? call(n) : constant(n) }
      used.concat(@nodes.grep(Prism::GlobalVariableReadNode).select { |n| n.name == :$$ }.filter_map { |n| pid(n) })
      return if used.none?(Symbol)
      # Tms を置く Process のモジュールは、ほかに Process を使わないファイルにだけ作れる
      raise GiveUp if tms?(used) && (code.match?(/\b(?:superclass|ancestors)\b/n) || @nodes.grep(Prism::ConstantReadNode).any? { |n| n.name == :Process && !@edits.key?(@parent[n]) && !tms_path?(@parent[n]) })

      define(used.grep(Symbol).uniq)
    end

    def tms?(used) = used.intersect?(%i[Tms process_times])

    def tms_path?(n) = n.is_a?(Prism::ConstantPathNode) && n.name == :Tms

    def home?(n, name) = (n.is_a?(Prism::ConstantReadNode) || (n.is_a?(Prism::ConstantPathNode) && n.parent.nil?)) && n.name == name

    def constant(n)
      return unless home?(n.parent, :Process) && !@parent[n].is_a?(Prism::DefinedNode)

      return :Tms if tms_path?(n)
      return unless CONSTANTS.key?(n.name) && !(up = @parent[n]).is_a?(Prism::ConstantPathNode) && !up.class.name.include?("ConstantPathWrite")

      @edits[n] = -> { CONSTANTS[n.name].to_s }
      n
    end

    def call(n)
      return if n.block || n.safe_navigation?

      args = n.arguments&.arguments.to_a
      if home?(n.receiver, :Process) && args.empty?
        return pid(n) if n.name == :pid
        return replace(n, :parent_id) if n.name == :ppid && !code.match?(PLACES)
        return replace(n, :process_times) if n.name == :times
      elsif home?(n.receiver, :Signal)
        return replace(n, :signal_names) if n.name == :list && args.empty?
        return replace(n, :signal_name) if n.name == :signame && args.size == 1 && !args[0].is_a?(Prism::SplatNode) && !args[0].is_a?(Prism::KeywordHashNode) && !args[0].is_a?(Prism::ForwardingArgumentsNode)
      end
      nil
    end

    def replace(n, name)
      @edits[n] = -> { "#{PREFIX}#{name}(#{n.arguments && text(n.arguments)})" }
      name
    end

    def pid(n)
      return if code.match?(PLACES)

      @edits[n] = -> { "$#{PREFIX}process" }
      :process_id
    end

    def self.pieces = @pieces ||= Pieces.new("process.rb")

    def define(used)
      prepend_definitions do
        defs = ProcessPass.pieces.functions
        kept = Pieces.closure(defs, used.map { |u| :"#{PREFIX}#{u}" }).reject { |m| @src.match?(/\bdef #{m}\b/n) } # ClockPass が置いたものは除く
        tms = "module Process; def self.#{PREFIX}library = nil; class Tms < Struct.new(:utime, :stime, :cutime, :cstime); end; end; " if tms?(used)
        # プロセス番号は、はじめに1度だけ取り出す
        "#{tms}#{kept.map { |m| Pieces.line(defs[m]) }.join}#{"$#{PREFIX}process = #{PREFIX}process_id(#{PREFIX}clock.shift); " if used.include?(:process_id)}"
      end
    end
  end
end
