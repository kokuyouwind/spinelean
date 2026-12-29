# frozen_string_literal: true

# ファイル・パイプ・ディレクトリ・パスの計算の読み方のランダムな差分テスト（docs/decisions/2026-12-25-program-files.md）。
#
#   $CRUBY harness/file_check.rb [--seed N] [--count N]
#
# どのプログラムも、毎回、新しい空のディレクトリの中で動かす（前の実行のファイルが残ると、結果が変わりうるため）。
# 3種類を同じ割合で作る: 1つのファイルをいくつかの開き方で読み書きするもの、パイプ、ファイルとディレクトリの操作。
# どれにもパスの計算を混ぜる。例外は、クラスと文を出して続ける。

require_relative "random_compare"

seed = 1
count = 180
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/file_check.rb [--seed N] [--count N]"
  end
end

class FileProgram
  TEXTS = ['"abc\n"', '"x\ny\n"', '"héé\nz"', '""', '"\n\n"', '"no newline"', '"a\r\nb\r\n"', '"p\n\n\nq\n"', "12", ":s", "nil"].freeze
  MODES = %w[r r r+ w w+ a a+ rb r:UTF-8 wb].freeze
  PATHS = %w[a.txt d/b.rb /x/y/ . .. .rc a.tar.gz a. ..x // d//e / a/.b.c x.rb/ é/ü.txt] + [""]

  def initialize(rng) = @rng = rng

  def source
    @errors = @rng.rand < 0.7
    body = [-> { files }, -> { pipes }, -> { tree }][@rng.rand(3)].call
    # システムコールの例外の名前が書いてあるファイルだけが、その例外を読む
    return "#{body.join("\n")}\n" if body[0].start_with?("require")

    "def t\n  yield\nrescue #{"SystemCallError, " if @errors}StandardError => e\n  [e.class, e.message]\nend\n#{body.map { |x| "#{x}\n" }.join}"
  end

  private

  def files
    @names = %w[f g]
    head = ["p t { File.write(\"a\", #{text}) }", "f = File.open(\"a\", #{mode.inspect})", "g = File.open(\"a\", #{pick(%w[r r r r+ a]).inspect})"]
    head + Array.new(12 + @rng.rand(8)) { (r = @rng.rand) < 0.08 ? path_call : r < 0.2 ? whole : @rng.rand < 0.12 ? "f.close\nf = File.open(\"a\", #{mode.inspect})" : step(@rng.rand < 0.75 ? "f" : "g") } + ["f.close", "g.close", "p File.binread(\"a\")"]
  end

  def pipes
    ["r, w = IO.pipe", "w.puts(\"one\", \"two\", \"three\")"] + Array.new(5 + @rng.rand(4)) { @rng.rand < 0.75 ? show("w.#{writing}") : show("r.#{pick(["gets", "readpartial(#{size})", "read(#{pick([1, 2])})", "getc", "getbyte", "read_nonblock(#{size}, exception: false)", "gets(chomp: true)"])}") } +
      ["w.close"] + Array.new(6) { step(@rng.rand < 0.85 ? "r" : "w") } + ["p r.closed?, w.closed?, t { r.close }, t { r.read }, t { r.inspect }"]
  end

  # 名前を渡して、開くところから閉じるところまでを1度にする呼び出し。引数の数や種類の間違いを混ぜる
  def whole
    show(pick(["File.read(\"a\")", "File.read(\"a\", mode: \"rb\").encoding", "File.read(\"a\", encoding: \"UTF-8\")", "File.binread(\"a\", #{size})", "File.write(\"a\", #{text}, mode: \"a\")", "File.write(\"a\", #{text}, #{pick([0, 1, 5])})", "File.binwrite(\"a\", #{text})",
               "File.readlines(\"a\", chomp: true)", "File.foreach(\"a\", chomp: true) { |x| p x }", "File.open(\"a\", #{mode.inspect}) { |h| h.#{reading.gsub("BUF", "+\"\"")} }", "File.open(File::NULL, \"w\") { |h| h.write(#{text}) }", "File.read(\"/dev/null\")", "File.write(File::NULL, #{text})",
               "IO.copy_stream(\"a\", \"copy\")", "[IO.copy_stream(\"a\", \"copy\"), File.read(\"copy\")]", "IO.copy_stream(g, \"copy\")", "File.expand_path(#{path}, \"/r/s\")", "File.absolute_path(#{path}, \"/r\")", "File.join(*[#{path}, #{path}])", "File.join(\"q\", *[#{path}])",
               "File.size(\"a\")", "File.exist?(\"a\")", "File.read", "File.write(\"a\")", "File.read(nil)", "File.basename(1)", "File.join(nil)", "File.open(\"a\", \"q\")", "File.open(\"a\", \"\")", "File.open(\"a\", \"wx\") { |h| h << \"n\" }", "File.open(\"a\", \"rx\")", "f.gets(1, 2, 3)", "f.pos(1)", "f.close(1)", "f.readpartial", "File.exist?", "File.read(\"a\\0b\")", "File.join(\"a\\0b\", \"c\")", "File.basename(\"a\\0b\")", "File.read(\"a\", -1)"]))
  end

  def step(io)
    call = @rng.rand < 0.35 ? writing : reading
    show("#{io}.#{call}")
  end

  def show(x)
    # パイプの inspect には番号が入る
    x += ".class" if x.match?(/\A[rw]\.(?:<<|flush|inspect|each)/)
    x.include?("BUF") ? "b = +\"seed\"\np t { #{x.sub("BUF", "b")} }, b" : "p t { #{x} }"
  end

  def writing
    pick(["write(#{text})", "write(#{text}, #{text})", "puts(#{text})", "puts(#{text}, [#{text}, #{text}])", "print(#{text})", "<< #{text}", "putc(\"q\")", "printf(\"%d-%s\", 3, \"é\")", "flush", "syswrite(#{text})", "write_nonblock(\"nb\")",
          "write(#{text})", "puts(#{text})", "sync = true", "sync"]).sub(/\A<< /, "<<(").then { |x| x.start_with?("<<(") ? "#{x})" : x }
  end

  def reading
    pick(["gets", "gets", "gets(chomp: true)", "gets(#{pick(['"b"', "nil", "2", "0", '"\n", 2'])})", "gets(#{size}, chomp: true)", "read", "read(#{size})", "read(#{size}, BUF)", "readpartial(#{size}, BUF)", "readpartial(#{size})", "sysread(#{size})", "read(#{size}).encoding", "readpartial(#{size}).encoding", "gets.encoding", "getc", "getbyte",
          "readchar", "readbyte", "readline", "readlines", "readlines(chomp: true)", "eof?", "pos", "pos = #{pick([0, 1, 3, 9, -1])}", "seek(#{pick(["0", "2", "-1, IO::SEEK_END", "1, IO::SEEK_CUR", "0, :END", "-3", "-2, IO::SEEK_CUR"])})", "rewind", "rewind", "lineno",
          "lineno = 7", "size", "pread(#{pick([1, 3])}, #{pick([0, 1, 9])})", "each_line { |x| p x }", "each_line(chomp: true) { |x| p x }", "each { |x| p x; break 5 }", "each_char.nil?", "each_char { |x| p x; break }", "each_byte { |x| p x; break }", "map { |x| x.size }", "each_with_index { |x, i| p [i, x] }",
          "first", "first(2)", "count", "to_a", "include?(\"abc\\n\")", "inspect", "path", "closed?", "truncate(#{pick([0, 2, 9, -1])})", "each_slice(2) { |x| p x }", "each_cons(2) { |x| p x }", "sort", "ungetc(getc)", "read_nonblock(#{size}, exception: false)", "close_write", "close_read", "binmode?", "fsync",
          "is_a?(IO)", "class"]).then { |x| x == "ungetc(getc)" ? "getc.then { |c| c }" : x == "each_char.nil?" ? "nil?" : x }
  end

  def tree
    @names = %w[a b d d/x d/y e e/z]
    head = [*%w[a b].map { |x| "File.write(#{x.inspect}, #{text})\nFile.delete(#{x.inspect})" }.shuffle(random: @rng)]
    # 作った後の名前だけは、あるかどうかがわかる。d と e は、作ったのがはじめてだと言えないので、一時ディレクトリの中に作る
    inside = Array.new(14 + @rng.rand(8)) { "  #{@rng.rand < 0.15 ? path_call : operation}" }
    @errors ? ["require \"tmpdir\"", *head, "Dir.mktmpdir do |top|", *inside, "end"] : ["require \"tmpdir\"", *head, "Dir.mktmpdir { |top|", *inside, "}"]
  end

  def place = pick(["\"a\"", "\"./b\"", *%w[f g d d/x d/y e e/z d/e].map { |x| "File.join(top, #{x.inspect})" }])

  def operation
    # 名前が結果に出ない形にする
    pick(["p File.exist?(#{place})", "p File.file?(#{place})", "p File.directory?(#{place})", "p Dir.exist?(#{place})", "p quiet { File.write(#{place}, #{text}) }", "p quiet { File.write(#{place}, #{text}) }", "p quiet { File.read(#{place}) }",
          "p quiet { File.delete(#{place}) }", "p quiet { Dir.mkdir(#{place}) }", "p quiet { Dir.mkdir(#{place}) }", "p quiet { Dir.mkdir(File.join(top, \"d\")) }", "p quiet { Dir.rmdir(#{place}) }", "p quiet { File.rename(#{place}, #{place}) }", "p quiet { File.size(#{place}) }",
          "p quiet { File.zero?(#{place}) }", "p quiet { Dir.children(#{place}) }", "p quiet { Dir.empty?(#{place}) }", "p quiet { File.open(#{place}, \"a\") { |f| f << \"more\"; f.size } }", "p quiet { File.readlines(#{place}, chomp: true) }", "p quiet { File.foreach(#{place}) { |l| p l } }",
          "p quiet { File.write(#{place}, \"Z\", 1) }", "p quiet { File.read(#{place}, 2, 1) }", "p quiet { File.truncate(#{place}, 1) }", "p quiet { File.size?(#{place}) }"]).gsub("quiet {", "begin").then { |x| x.include?("begin") ? "#{x.delete_suffix(" }")}; rescue#{" SystemCallError" if @errors} => e; e.class; end".sub("p begin", "p((begin;") + "))" : x }
  end

  def path_call
    a = path
    pick(["p File.basename(#{a})", "p File.basename(#{a}, #{pick(['".*"', '".rb"', '".gz"', '"."', '"x"'])})", "p File.dirname(#{a})", "p File.extname(#{a})", "p File.split(#{a})", "p File.join(#{a}, #{path})", "p File.join(#{a}, [#{path}, [#{path}]])", "p File.join", "p File.join(#{a})"])
  end

  def path = pick(PATHS).inspect
  def text = pick(TEXTS)
  def mode = pick(MODES)
  def size = pick([1, 2, 3, 5, 40, 0, -1])
  def pick(xs) = xs[@rng.rand(xs.size)]
end

# 種を変えた検査で見つかった形。1行読んだ後の read(n) は、先読みが足りなければ続きもまとめて先に読む。空の書き込みは、位置も中身も変えない
FOUND = [<<~'READ', <<~'REWIND', <<~'EMPTY'].freeze
  def t
    yield
  rescue SystemCallError, IOError => e
    [e.class, e.message]
  end
  r, w = IO.pipe
  w.sync = true
  w.puts("one", "two")
  p r.gets
  w.puts("three", "four")
  p r.read(6), t { r.sysread(2) }
  w.puts("five")
  w.close
  p r.read(4), t { r.sysread(1) }, r.read
  File.write("read_after_line.txt", "a\n" + "b" * 9000)
  File.open("read_after_line.txt") do |f|
    p f.gets, f.read(8191).size, t { f.sysread(2) }, f.pos
  end
  File.delete("read_after_line.txt")
READ
  r, w = IO.pipe
  w.sync = true
  w.puts("one", "two")
  p r.gets
  w.puts("three", "four")
  p r.read(6)
  w.close
  begin
    r.rewind
  rescue SystemCallError => e
    p e.class
  end
  p r.gets
REWIND
  File.write("empty_write.txt", "abc")
  File.open("empty_write.txt", "a+") { |f| p f.syswrite(""), f.pos, f.write("", ""), f.read }
  File.open("empty_write.txt", "r+") do |f|
    f.seek(6)
    p f.syswrite(""), f.pos, File.size("empty_write.txt")
  end
  File.delete("empty_write.txt")
EMPTY

# パイプを読む側が書く側を待ったまま止まるプログラムもできる。どれも短いので、上限を短くして、早く時間切れにする
rng = Random.new(seed)
RandomCompare.compare("file-check", seed, FOUND + Array.new(count) { FileProgram.new(rng).source }, fresh: true, limit: 3, read_all: true)
