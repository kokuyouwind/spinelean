# frozen_string_literal: true

# CRuby と意味論の起動を使い回して、プログラムを1本ずつ動かす（docs/decisions/2026-12-25-check-under-ten.md）。harness/runners.rb が使う。
#   :cruby … オプションなしで起動した CRuby（$CRUBY）を待たせておき、プログラムごとに fork して load する。1本ごとに別のプロセスなので、
#            前のプログラムの定義は残らない。省けるのは、起動のたびの rubygems などの読み込み（約 60 ミリ秒）
#   :lean  … spinel-sem-run serve に、プログラムの JSON を順に渡す。評価器は純粋な関数なので、前のプログラムの影響は残らない
# 時間切れ・異常終了・同じに動かないかもしれないプログラムでは nil を返す。呼ぶ側は、1本ずつ起動する元の方法で動かし直す。
# WARM=0 で使わない。

require "tmpdir"
require_relative "time_limit"

module Warm
  # 待たせておく CRuby の中で動く。依頼は「作業フォルダ\0パス\0出力先\0エラーの出力先\0時間の上限（空なら上限なし）\0警告の段\0先に読み込むファイル…」の1行、答えは終了ステータスの1行
  CRUBY_SERVER = <<~'RUBY'
    r = IO.for_fd(3, "rb")
    w = IO.for_fd(4, "wb")
    while (line = r.gets)
      pwd, path, out, err, limit, level, *before = line.chomp.split("\0")
      pid = fork do
        r.close
        w.close
        i, o = IO.pipe
        o.close
        STDIN.reopen(i)
        i.close
        STDOUT.reopen(File.open(out, "wb"))
        STDERR.reopen(File.open(err, "wb"))
        STDERR.sync = true
        Dir.chdir(pwd)
        $0 = path
        $VERBOSE = nil if level == "0"
        before.each { require(_1) }
        r = w = i = o = pwd = out = err = limit = level = before = line = pid = timer = status = nil
        load(path)
      end
      timer = Thread.new { sleep limit.to_f; Process.kill(:KILL, pid) rescue nil } unless limit.empty?
      # 別のスレッドで待つ。ここで Process.wait を呼ぶと、次のプログラムの $? に、このプログラムの終わり方が残る
      status = Process.detach(pid).value
      timer&.kill
      w.puts(status.exitstatus || -1)
      w.flush
    end
    exit!(0)
  RUBY

  DIR = File.directory?("/dev/shm") ? "/dev/shm" : Dir.tmpdir

  # load では同じに動かないかもしれないもの: #! の行のスイッチ、DATA、標準入出力やプロセスを値として見るもの、呼び出し元やトップレベルの束縛を
  # 見るもの（load では <main> が <top (required)> になる）、メソッドや定数の一覧（並びが、それまでに作られた Symbol で変わる）
  SPECIAL = /\A#!|backtrace|full_message|(?:methods|constants|variables)\b|__END__|\$std|\$[<>0]|STD(?:IN|OUT|ERR)|\bcaller|ObjectSpace|\bGC\b|\bfork\b|Process|PROGRAM_NAME|\bbinding\b|TOPLEVEL|__dir__|require_relative|\bIO\b/n

  class Server
    # mem は :lean のメモリの上限（バイト。なければ nil）
    def initialize(kind, mem = nil)
      from_us, @to = IO.pipe
      @from, to_us = IO.pipe
      [@to, @from].each(&:binmode)
      @pid = if kind == :cruby then spawn({ **DEFAULT_STACK, "LC_ALL" => "C.UTF-8" }, CRUBY, "-e", CRUBY_SERVER, 3 => from_us, 4 => to_us, in: File::NULL)
             else spawn(LEAN_RUN, "serve", in: from_us, out: to_us, err: File::NULL, **(mem ? { rlimit_as: mem } : {}))
             end
      from_us.close
      to_us.close
      Process.detach(@pid)
      @base = File.join(DIR, "spinelean-warm-#{$$}-#{@pid}")
    end

    def stop
      Process.kill(:KILL, @pid)
    rescue SystemCallError
      nil
    ensure
      [@to, @from].each(&:close)
    end

    # [stdout, stderr, 終了ステータス]。時間切れか、シグナルで終わったなら nil
    def cruby(path, timeout, level, before)
      files = ["#{@base}.out", "#{@base}.err"]
      @to.write([Dir.pwd, path, *files, timeout, level, *before].join("\0"), "\n")
      status = @from.gets&.to_i
      return if status.nil? || status == -1

      [*files.map { text(File.binread(_1)) }, status]
    ensure
      files.each { File.delete(_1) if File.exist?(_1) }
    end

    # 上と同じ。答えは「終了ステータス、stdout のバイト数、stderr のバイト数」の行と、その中身
    def lean(json, mode, timeout)
      @to.write("#{mode} #{json.bytesize}\n", json)
      return unless @from.wait_readable(timeout) && (head = @from.gets)

      status, out, err = head.split.map(&:to_i)
      body = @from.read(out + err)
      [text(body.byteslice(0, out)), text(body.byteslice(out, err)), status] if body&.bytesize == out + err
    end

    private

    def text(bytes) = bytes.force_encoding(Encoding.default_external)
  end

  @lock = Mutex.new
  @idle = Hash.new { |h, kind| h[kind] = [] }

  module_function

  # level が 0 なら -W0、before は -r で渡すファイル
  def cruby(path, timeout, level: 1, before: []) = File.binread(path).match?(SPECIAL) ? nil : use(:cruby) { _1.cruby(path, timeout, level, before) }
  def lean(json, mode, timeout, mem = nil) = use(:lean, *mem) { _1.lean(json, mode, timeout) }

  # 空いているものを1つ借りる。答えがあれば返して次に使い、なければ止めて捨てる
  def use(*kind)
    return if ENV["WARM"] == "0"

    server = take(kind)
    answer = yield(server)
    answer ? @lock.synchronize { @idle[kind] << server } : server.stop
    answer
  rescue SystemCallError, IOError
    server&.stop
    nil
  end

  # fork した子は、親のものを使わない（同じパイプに2つのプロセスが書かないように）
  def take(kind)
    @lock.synchronize do
      @idle.clear unless @pid == $$
      @pid = $$
      @idle[kind].pop
    end || Server.new(*kind)
  end
end
