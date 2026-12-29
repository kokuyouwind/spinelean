# frozen_string_literal: true

# ファイルの読み方の残り（docs/decisions/2026-12-29-file-streams.md）のランダムな差分テスト。
#
#   $CRUBY harness/file_form_check.rb [--seed N] [--count N]
#
# どのプログラムも、毎回、新しい空のディレクトリの中で動かす。5種類を同じ割合で作る: 区切り・位置・エンコーディングを指定する読み書き、
# 標準出力とファイルを同じ変数に入れるもの、IO・File・Dir にメソッドを足すもの、自分のソースを開くもの、「あれば消す」と定数。
# 例外は、クラスと文を出して続ける。

require_relative "random_compare"

seed = 1
count = 150
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/file_form_check.rb [--seed N] [--count N]"
  end
end

class FileFormProgram
  TEXTS = ['"a\n\n\nb\nc"', '"x--y--\n--z"', '"\n\np\n\nq\n\n\n"', '"héé\n\nz\n"', '"a\r\nb\r\n\r\nc"', '""', '"one\ntwo\n"', '"aXbXX\nc"', '"\xff\xfe\nq\n\n"'].freeze
  SEPARATORS = ['""', '"--"', '"X"', '"\n"', '"\n\n"', "nil", '"\r\n"', "3", "0", '"", 4', '"X", 2', "nil, 5", "3, 2", ":x", '"é"'].freeze
  MODES = %w[r r r+ rb r:UTF-8 a+ w+ rb:UTF-8 r:BINARY].freeze
  HEAD = "def t\n  yield\nrescue SystemCallError, StandardError => e\n  [e.class, e.message]\nend\n"

  def initialize(rng) = @rng = rng

  def source = [-> { reading }, -> { standard }, -> { reopened }, -> { own }, -> { names }][@rng.rand(5)].call

  private

  def reading
    "#{HEAD}File.write(\"a\", #{text})\nf = File.open(\"a\", #{pick(MODES).inspect})\n" + Array.new(12) { "p t { f.#{call} }\n" }.join + "f.close\np t { f.#{call} }\np File.binread(\"a\")\n"
  end

  def call
    sep = pick(SEPARATORS)
    pick(["gets(#{sep})", "gets(#{sep}, chomp: true)", "readline(#{sep}, chomp: true)", "readlines(#{sep})", "readlines(#{sep}, chomp: true)", "each_line(#{sep}, chomp: true) { |x| p x }", "each_line(#{sep}).first(2)", "each_line.with_index.to_a",
          "each_char.first(3)", "each_byte.first(3)", "each_char.to_a.size", "pwrite(#{pick(['"ZZ"', '""', "12"])}, #{pick([0, 2, 9, -1, "nil"])})", "pread(#{pick([0, 2, 50, -1])}, #{pick([0, 1, 90])})", "sysseek(#{pick([0, 1, -1, "2, IO::SEEK_SET"])})",
          "rewind", "rewind", "rewind", "pos", "binmode?", "external_encoding", "internal_encoding", "set_encoding(#{pick(["Encoding::UTF_8", "\"BINARY\"", "Encoding::BINARY", "\"UTF-8\""])}).class", "tty?", "isatty", "close_on_exec?", "pid", "binmode.class",
          "chown(nil, nil)", "read(2)", "write(\"w\")", "read", "gets&.encoding", "ungetc(\"k\")", "eof?", "lineno"])
  end

  def standard
    body = Array.new(10) do
      pick(["io.puts(#{word})", "io.print(#{word}, #{word})", "io << #{word} << 3", "io.write(#{word}, 1)", "io.printf(\"%s-%d\\n\", #{word}, 4)", "io.putc(#{pick([65, '"xy"', 321])})", "p io.sync", "io.sync = true", "p io.closed?", "p io.is_a?(IO)", "p io.class", "p t { io.gets }",
            "p io == $stdout", "io.flush", "p io.equal?($stdout)", "p io.tty?.class", "p io.fileno == 1", "say(io, #{word})", "p t { io.write }", "p io.write(#{word})"])
    end
    "#{HEAD}def say(io, x) = io.puts(\"<\#{x}>\", [x])\n[$stdout, File.open(\"log\", \"w\"), #{pick(["STDOUT", "$stdout", "File.open(\"log2\", \"w\")"])}].each do |io|\n#{body.map { |x| "  #{x}\n" }.join}  io.close unless io == $stdout\nend\np File.read(\"log\")\n"
  end

  def reopened
    k = pick(%w[IO File])
    defs = [
      "def shout(x) = puts(x.to_s.upcase)", "def twice(x)\n    write(x)\n    write(x)\n  end", "def lines_left = readlines.size", "def tagged\n    yield self\n    self\n  end", "def head = gets&.chomp", "def where = [pos, eof?]"
    ].shuffle(random: @rng).first(4)
    uses = { "shout" => "f.shout(#{word})", "twice" => "f.twice(#{word})", "lines_left" => "f.lines_left", "tagged" => "f.tagged { |x| p x.class }.class", "head" => "f.head", "where" => "f.where" }
    used = defs.map { |d| uses[d[/def (\w+)/, 1]] }
    "#{HEAD}class #{k}\n#{defs.map { |d| "  #{d}\n" }.join}end\nFile.write(\"a\", #{text})\nf = File.open(\"a\", #{pick(%w[r r+ a+]).inspect})\n#{Array.new(8) { "p t { #{pick(used + ["f.gets", "f.rewind"])} }\n" }.join}f.close\np File.binread(\"a\")\n"
  end

  def own
    "# é の行\n#{HEAD}src = __FILE__\n" + Array.new(6) do
      pick(["p File.read(src).size", "p File.exist?(__FILE__)", "p File.readlines(src).first", "p File.foreach(__FILE__).count", "File.open(src) { |f| p f.gets, f.pos, f.read(5) }", "p File.size(src) == File.binread(__FILE__).bytesize", "p File.file?(src), File.directory?(src)",
            "p File.read(__FILE__, 9)", "p File.basename(src).size.positive?", "p t { File.open(src).each_line.to_a.last }", "p File.read(src, encoding: \"BINARY\").encoding", "p File.zero?(src)", "p File.readable?(src)", "File.open(__FILE__) { |f| f.seek(-4, IO::SEEK_END); p f.read }"]) + "\n"
    end.join
  end

  def names
    consts = %w[File::SEPARATOR File::PATH_SEPARATOR File::ALT_SEPARATOR File::NULL IO::NULL File::Constants::NULL File::LOCK_EX IO::RDWR File::Constants::EXCL IO::PRIORITY File::NOFOLLOW IO::SEEK_DATA File::FNM_EXTGLOB]
    body = Array.new(9) do
      pick(["File.delete(n) if File.exist?(n)", "File.unlink(n) if File.file?(n)", "p File.exist?(n)", "p File.write(n, #{word})", "p t { File.read(n) }", "p t { File.open(n, File::CREAT | File::EXCL | File::WRONLY) { |f| f.write(\"new\") } }",
            "p t { File.open(n, File::RDWR | File::CREAT | File::SYNC) { |f| f.read } }", "Dir.mkdir(d) unless Dir.exist?(d)", "p File.directory?(d)", "p #{pick(consts)}", "p #{pick(consts)}.frozen?", "p t { #{pick(consts)}.#{pick(["clear", "upcase!", "replace(\"x\")"])} }", "p [1, 2].join(File::PATH_SEPARATOR)", "p File.write(\"\#{d}/\#{n}\", \"in\")"])
    end
    "#{HEAD}n = \"note\"\nd = \"dir\"\nDir.mkdir(d) unless Dir.exist?(d)\nFile.delete(n) if File.exist?(n)\n#{body.join("\n")}\n"
  end

  def word = pick(['"ab"', '"é"', '""', '"l\n"', "nil", ":s", "[1, [nil]]", "2.5"])
  def text = pick(TEXTS)
  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
RandomCompare.compare("file-form-check", seed, Array.new(count) { FileFormProgram.new(rng).source }, fresh: true, limit: 5, read_all: ENV["ALL"] != "0")
