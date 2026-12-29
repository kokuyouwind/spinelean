# ディレクトリを開いて読むものと、名前の型で探す Dir.glob・File.fnmatch を、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-directories.md）。
# files.rb の Dir・File・Files__sr に足す。CRuby 4.0.4 の dir.c に合わせる。並ぶ順はファイルシステムが決めるので、shuffle にする
# （RandomDrawPass が、外から渡す列で決まる並べ替えにする）。1行に1つの文だけを書く。
class Dir
  def initialize(path, enc = nil)
    @path = Files__sr.text(path).dup
    @binary = Files__sr.binary?(enc)
    @key = Files__sr.dir_key(path, "dir_initialize")
    # 何度目に作ったものか
    @made = $__sr_new_dirs[@key]
    @names = nil
    @at = 0
    @closed = false
  end
  # 開いたときの並び。読んでいる間に中身が変わると、何が見えるかは決まっていない。頭から読み直すとき、中身が同じなら並びも同じ
  def __sr_names
    raise(IOError, "closed directory") if @closed
    __sr_out_of_model("a directory that was removed while it is open") unless $__sr_files[@key] == :dir && $__sr_new_dirs[@key] == @made
    now = Files__sr.names(@key).each { |x| Files__sr.shown(x) }.sort
    same = !@names.nil? && @names.reject { |x| x == "." || x == ".." }.sort == now
    unless same
      __sr_out_of_model("a directory that changed while it is open") unless @at.zero?
      @names = Files__sr.mixed([".", ".."] + now)
    end
    @names
  end
  def __sr_given(x) = @binary ? x.b : +"#{x}"
  # Dir.glob の base に渡されたときのパス。開いた後で今の場所が変わると、パスは別のものを指す
  def __sr_base
    raise(IOError, "closed directory") if @closed
    __sr_out_of_model("Dir.glob with a directory opened before Dir.chdir") if Files__sr.key(@path) != @key
    @path
  end
  def __sr_key = @key
  def path = Files__sr.shown(@path).dup
  def __sr_path = @path
  def inspect = "#<Dir:#{Files__sr.shown(__sr_path)}>"
  def close
    @closed = true
    nil
  end
  def read
    x = __sr_names[@at]
    return nil if x.nil?
    @at += 1
    __sr_given(x)
  end
  # 途中の位置の数は、ファイルシステムが決める
  def tell
    raise(IOError, "closed directory") if @closed
    __sr_out_of_model("the position in a directory") unless @at.zero?
    0
  end
  def pos = tell
  def seek(n)
    raise(TypeError, "no implicit conversion from nil to integer") if n.nil?
    __sr_out_of_model("a position in a directory") unless n == 0
    rewind
  end
  def fileno
    raise(IOError, "closed directory") if @closed
    @number = [nil] if @number.nil?
    Files__sr.draw(@number)
  end
  def rewind
    raise(IOError, "closed directory") if @closed
    @at = 0
    self
  end
  def each
    raise(IOError, "closed directory") if @closed
    __sr_out_of_model("Dir#each without a block") unless block_given?
    @at = 0
    while (x = read)
      yield x
    end
    self
  end
  def each_child
    raise(IOError, "closed directory") if @closed
    __sr_out_of_model("Dir#each_child without a block") unless block_given?
    @at = 0
    while (x = read)
      yield x unless x == "." || x == ".."
    end
    self
  end
  def children
    out = []
    each_child { |x| out << x }
    out
  end
  def self.open(path, enc = nil)
    d = Dir.new(path, enc)
    return d unless block_given?
    begin
      yield d
    ensure
      d.close
    end
  end
  def self.foreach(path, enc = nil)
    return Files__sr.__sr_lazy_entries(path, enc) unless block_given?
    __sr_out_of_model("Dir.foreach without a block") unless block_given?
    d = Dir.new(path, enc)
    d.each { |x| yield x }
    nil
  end
  def self.chdir(path = nil)
    __sr_out_of_model("the home directory") if path.nil?
    was = $__sr_cwd
    k = Files__sr.dir_key(path, "chdir_path")
    Files__sr.__sr_meta_closed("")
    $__sr_cwd = k
    return 0 unless block_given?
    begin
      yield path
    ensure
      $__sr_cwd = was
    end
  end
  # はじめの場所の名前はわからない
  def self.pwd = $__sr_cwd.start_with?(".") ? "/\u{F0000}cwd#{$__sr_cwd[1, $__sr_cwd.size]}" : +"#{$__sr_cwd}"
  def self.getwd = Dir.pwd
  def self.glob(pattern, flags = 0, base = nil, sort = true)
    out = Files__sr.glob(pattern, flags, base, sort)
    return out unless block_given?
    out.each { |x| yield x }
    nil
  end
end
class File
  def self.fnmatch(pattern, path, flags = 0) = Files__sr.fnmatch(pattern, path, flags)
  def self.fnmatch?(pattern, path, flags = 0) = Files__sr.fnmatch(pattern, path, flags)
end
module Files__sr
  def self.__sr_lazy_entries(path, enc) = Enumerator.new { |y| Dir.foreach(path, enc) { |x| y << x } }
  # 並ぶ順がわからないもの
  def self.mixed(xs) = xs.size > 1 ? xs.shuffle : xs
  # 中身が全部わかるディレクトリの名前
  def self.dir_key(x, at)
    d = at(x)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", at, x)}") if d.nil?
    raise(Errno::ENOTDIR, "#{__sr_failed("Not a directory", at, x)}") if d.is_a?(FileData__sr)
    k = key(x)
    return k if at == "chdir_path"
    __sr_out_of_model("the files of a directory that the program did not make") if d != :dir || !$__sr_new_dirs.key?(k)
    k
  end
  # `Dir.foreach(d)`・`Dir.each_child(d)` の、すぐ使う Enumerator の代わりの配列
  def self.listed(path, all) = all ? Dir.entries(path) : Dir.children(path)
  # パスの頭のわからない部分を、消すか置き換えたもの
  def self.without(x, head, to)
    __sr_out_of_model("a part of a path of this kind") unless x.is_a?(String) && head.is_a?(String) && to.is_a?(String) && "#{x}".start_with?("#{head}") && !to.include?("\\")
    shown("#{to}#{x.byteslice(head.bytesize, x.bytesize)}")
  end
  # わからない部分を含む文字列かもしれないものの数。文字列の長さは答えられない
  def self.counted(x)
    __sr_out_of_model("the length of a path that contains an unknown part") if x.is_a?(String)
    x.size
  end
  # わからない部分のある名前を並べ替えられるのは、わからない所までが同じときだけ
  def self.sorted(xs)
    __sr_out_of_model("sorting a value of this kind") unless xs.is_a?(Array) && xs.all? { |x| x.is_a?(String) }
    __sr_out_of_model("the order of paths that contain an unknown part") if xs.map { |x| unknown_head(x) }.uniq.size > 1
    xs.sort
  end
  # わからない部分を含むかもしれない文字列（か、その配列）が等しいか。頭が違うものどうしは答えられない
  def self.same?(a, b)
    r = a == b
    return r if r
    xs = a.is_a?(Array) ? a : [a]
    ys = b.is_a?(Array) ? b : [b]
    return false if a.is_a?(Array) != b.is_a?(Array) || xs.size != ys.size
    __sr_out_of_model("comparing values of this kind with a path") unless (xs + ys).all? { |x| x.is_a?(String) }
    __sr_out_of_model("comparing a path that contains an unknown part") if (xs + ys).map { |x| unknown_head(x) }.uniq.size > 1
    false
  end
  def self.unknown_head(x)
    i = x.rindex("\u{F0000}")
    i.nil? ? "" : x[0, i + (x[i + 1] == "d" ? 8 : 4)]
  end
  def self.aref(xs, base = nil, sort = true) = glob(xs.size == 1 ? xs[0] : xs, 0, base, sort)
  def self.int(v)
    raise(TypeError, "no implicit conversion from nil to integer") if v.nil?
    raise(TypeError, "no implicit conversion of String into Integer") if v.is_a?(String)
    raise(TypeError, "no implicit conversion of #{v} into Integer") if true == v || false == v
    __sr_out_of_model("flags of this kind") unless v.is_a?(Integer) || v.is_a?(Float)
    v.to_i
  end
  def self.glob(pattern, flags, base, sort)
    f = int(flags) & ~8
    raise(ArgumentError, "expected true or false as sort: #{sort.inspect}") unless true == sort || false == sort
    __sr_out_of_model("Dir.glob with these flags") if f < 0 || f > 31
    b = base.nil? ? nil : base.is_a?(Dir) ? pattern == [] ? "" : base.__sr_base : text(base)
    b = nil if b == ""
    raise(ArgumentError, "nul-separated glob pattern is deprecated") if pattern.is_a?(String) && pattern.include?("\0")
    out = []
    (pattern.is_a?(Array) ? pattern : [pattern]).each { |x| glob_one(out, text(x), f, b, sort) }
    out
  end
  def self.glob_one(out, s, f, base, sort)
    __sr_out_of_model("a pattern that is not valid UTF-8") unless s.valid_encoding?
    if s.start_with?("{")
      braces(s.chars, f).each { |x| glob_one(out, x.join, f, base, sort) }
      return
    end
    top = s.start_with?("/")
    rest = top ? s[1, s.size] : s
    glob_walk([out, top ? nil : base, f, sort], top ? "/" : "", !top && !base.nil?, nil, [glob_parts(rest.chars, f)], false)
  end
  # `{a,b}` を開く。文字の配列の配列にする。外の1組だけを開き、残りは開いたものをまた開く
  def self.braces(cs, f)
    escape = (f & 1).zero?
    from = nil
    to = nil
    nest = 0
    i = 0
    while i < cs.size && to.nil?
      c = cs[i]
      if c == "{"
        from = i if nest.zero?
        nest += 1
      end
      if c == "}" && !from.nil?
        nest -= 1
        to = i if nest.zero?
      end
      i += 1 if c == "\\" && escape
      i += 1
    end
    return from.nil? ? [cs] : [] if to.nil?
    out = []
    i = from
    while i < to
      i += 1
      at = i
      nest = 0
      while i < to && !(cs[i] == "," && nest.zero?)
        nest += 1 if cs[i] == "{"
        nest -= 1 if cs[i] == "}"
        i += 1 if cs[i] == "\\" && escape && i + 1 < to
        i += 1
      end
      braces(cs[0, from] + cs[at, i - at] + cs[to + 1, cs.size], f).each { |x| out << x }
    end
    out
  end
  # 型の部品の種類。:brace か :magic か :plain
  def self.glob_kind(cs, f)
    kind = :plain
    i = 0
    while i < cs.size
      return :brace if cs[i] == "{"
      kind = :magic if cs[i] == "*" || cs[i] == "?" || cs[i] == "["
      i += 1 if cs[i] == "\\" && (f & 1).zero?
      i += 1
    end
    kind
  end
  # 次の区切りの位置。`[…]` と `{…}` の中の `/` は区切りでない
  def self.glob_slash(cs, at, f)
    open = false
    i = at
    while i < cs.size
      c = cs[i]
      if c == "[" || c == "{"
        open = true
      elsif c == "]" || c == "}"
        open = false
      elsif c == "/"
        return i unless open
      elsif c == "\\" && (f & 1).zero?
        i += 1
      end
      i += 1
    end
    cs.size
  end
  def self.glob_deep?(cs, i) = cs[i] == "*" && cs[i + 1] == "*" && cs[i + 2] == "/"
  # 型を [種類, 文字の配列] の並びにする。終わりは :all か、`/` で終わるなら :dirs
  def self.glob_parts(cs, f)
    out = []
    slash = false
    deep = false
    i = 0
    while i < cs.size
      if glob_deep?(cs, i)
        while glob_deep?(cs, i)
          i += 3
          i += 1 while cs[i] == "/"
        end
        out << [:deep, []]
        slash = true
        deep = true
      else
        m = glob_slash(cs, i, f)
        kind = glob_kind(cs[i, m - i], f)
        # 型のない部品は、続けて1つにする
        if kind == :plain && !deep
          while m < cs.size && glob_kind(cs[m + 1, (n = glob_slash(cs, m + 1, f)) - m - 1], f) == :plain && n < cs.size
            m = n
          end
        end
        out << [kind, cs[i, m - i]]
        slash = m < cs.size
        i = slash ? m + 1 : m
      end
    end
    out << [slash ? :dirs : :all, []]
    out
  end
  def self.glob_text(ps) = ps.reject { |k, x| k == :all }.map { |k, x| k == :deep ? "**" : x.join }.join("/")
  def self.unescape(cs, f)
    return cs unless (f & 1).zero?
    out = []
    i = 0
    while i < cs.size
      i += 1 if cs[i] == "\\"
      out << cs[i] if i < cs.size
      i += 1
    end
    out
  end
  # ctx は [結果, base, flags, 並べ替えるか]。path まで来て、残りの型が ps（いくつもありうる）
  def self.glob_walk(ctx, path, slash, type, ps, inner)
    out, base, f, sort = ctx
    kinds = ps.map { |p| p[0][0] == :deep ? p[1][0] : p[0][0] }
    deep = ps.any? { |p| p[0][0] == :deep }
    if ps.any? { |p| p[0][0] == :deep ? p[1][0] == :brace && p[1][1].include?("/") : p[0][0] == :brace }
      __sr_out_of_model("a pattern of Dir.glob with several forms at a brace") if ps.size > 1
      braces(glob_text(ps[0]).chars, f).each { |x| glob_walk(ctx, path, slash, type, [glob_parts(x, f)], inner) }
      return
    end
    if path != "" || !base.nil?
      type = glob_type(base, path) if type.nil? && (kinds.include?(:all) || kinds.include?(:dirs))
      out << +"#{path}" if kinds.include?(:all) && type != :none
      out << +"#{path}#{"/" if slash}" if kinds.include?(:dirs) && type == :dir
    end
    return if type == :none
    if deep || kinds.include?(:magic)
      glob_read(ctx, path, slash, ps, deep, inner)
    elsif kinds.include?(:plain)
      glob_plain(ctx, path, slash, ps.select { |p| p[0][0] == :plain }, inner)
    end
  end
  def self.glob_full(base, path) = base.nil? ? (path == "" ? "." : path) : path == "" ? base : "#{base}/#{path}"
  # 途中がファイルの名前には、何もない
  def self.inside_file?(x)
    k = key(x)
    return true if slashed?(x) && $__sr_files[k].is_a?(FileData__sr)
    until k == "/" || k == "."
      k = parent(k)
      return true if $__sr_files[k].is_a?(FileData__sr)
    end
    false
  end
  def self.glob_type(base, path)
    return :none if inside_file?(glob_full(base, path))
    d = at(glob_full(base, path))
    d.nil? ? :none : d == :dir ? :dir : :file
  end
  def self.glob_join(path, slash, name) = slash && path != "" ? "#{path}/#{name}" : "#{path}#{name}"
  # 型のない部品。同じ名前になる型はまとめる
  def self.glob_plain(ctx, path, slash, ps, inner)
    rest = ps
    until rest.empty?
      name = unescape(rest[0][0][1], ctx[2])
      same = [rest[0]] + rest.drop(1).select { |p| match_part(p[0][1], name, ctx[2]) }
      left = rest.drop(1).reject { |p| match_part(p[0][1], name, ctx[2]) }
      glob_walk(ctx, glob_join(path, slash, name.join), true, nil, same.map { |p| p.drop(1) }, inner)
      rest = left
    end
  end
  def self.glob_read(ctx, path, slash, ps, deep, inner)
    base = ctx[1]
    f = ctx[2]
    full = glob_full(base, path)
    return if inside_file?(full) || at(full) != :dir
    k = key(full)
    __sr_out_of_model("the files of a directory that the program did not make") unless $__sr_new_dirs.key?(k)
    all = (f & 4) != 0
    names = names(k).each { |x| shown(x) }
    names += ["."] unless inner || (deep && !all)
    (ctx[3] ? names.sort : mixed(names)).each do |name|
      type = name == "." ? :dir : state_of("#{k}/#{name}") == :dir ? :dir : :file
      dots = name == "." ? 2 : name.start_with?(".") ? 1 : 0
      nexts = []
      cs = name.chars
      ps.each do |p|
        q = p
        if p[0][0] == :deep
          nexts << p if type == :dir && dots < (all ? 2 : 1)
          q = p.drop(1)
        end
        kind = q[0][0]
        if kind == :brace
          nexts << q.drop(1) if braces(q[0][1], f).any? { |x| match_part(x, cs, f) }
        elsif kind == :plain || kind == :magic
          nexts << q.drop(1) if match_part(q[0][1], cs, f)
        end
      end
      glob_walk(ctx, glob_join(path, slash, name), true, type, nexts, true) unless nexts.empty?
    end
  end
  # 名前と型の文字の配列を比べる
  def self.match_part(ps, cs, f) = match_from(ps, 0, cs, 0, f)[0]
  # [合ったか, 型の位置, 名前の位置]。FNM_PATHNAME なら次の `/` までを比べる
  def self.match_from(ps, i, cs, j, f)
    escape = (f & 1).zero?
    parts = (f & 2) != 0
    back = nil
    from = nil
    return [false, i, j] if (f & 4).zero? && cs[j] == "." && ps[escape && ps[i] == "\\" ? i + 1 : i] != "."
    while true
      ok = true
      if ps[i] == "*"
        i += 1 while ps[i] == "*"
        e = escape && ps[i] == "\\" ? i + 1 : i
        return [true, e, j] if match_end?(ps, e, parts)
        return [false, i, j] if match_end?(cs, j, parts)
        back = i
        from = j
        next
      elsif ps[i] == "?"
        return [false, i, j] if match_end?(cs, j, parts)
        i += 1
        j += 1
        next
      elsif ps[i] == "["
        return [false, i, j] if match_end?(cs, j, parts)
        t = match_set(ps, i + 1, cs[j], f)
        if t.nil?
          ok = false
        else
          i = t
          j += 1
          next
        end
      end
      if ok
        i += 1 if escape && ps[i] == "\\"
        return [match_end?(ps, i, parts), i, j] if match_end?(cs, j, parts)
        if !match_end?(ps, i, parts) && match_same?(ps[i], cs[j], f)
          i += 1
          j += 1
          next
        end
      end
      return [false, i, j] if back.nil?
      i = back
      from += 1
      j = from
    end
  end
  def self.match_end?(cs, i, parts) = i >= cs.size || (parts && cs[i] == "/")
  def self.match_same?(a, b, f)
    return true if a == b
    return false if (f & 8).zero?
    match_code(a, f) == match_code(b, f)
  end
  def self.match_code(c, f)
    # File::FNM_CASEFOLD がそろえるのは ASCII の文字だけ
    (f & 8).zero? || !c.ascii_only? ? c.ord : c.upcase.ord
  end
  # `[…]` の中の比べ方。合えば次の位置、合わなければ nil
  def self.match_set(ps, at, c, f)
    escape = (f & 1).zero?
    i = at
    return nil if i >= ps.size
    out = ps[i] == "!" || ps[i] == "^"
    i += 1 if out
    ok = false
    while ps[i] != "]"
      i += 1 if escape && ps[i] == "\\"
      return nil if i >= ps.size
      a = ps[i]
      i += 1
      return nil if i >= ps.size
      if ps[i] == "-" && ps[i + 1] != "]"
        i += 1
        i += 1 if escape && ps[i] == "\\"
        return nil if i >= ps.size
        ok = true if a == c || ps[i] == c || (match_code(a, f) <= match_code(c, f) && match_code(c, f) <= match_code(ps[i], f))
        i += 1
        return nil if i > ps.size
      elsif a == c || (!(f & 8).zero? && match_same?(ps[i], c, f))
        # 大文字と小文字を区別しないとき、CRuby は1つ次の文字と比べる
        ok = true
      end
    end
    ok == out ? nil : i + 1
  end
  def self.fnmatch(pattern, path, flags)
    s = text(pattern)
    t = text(path)
    f = int(flags)
    __sr_out_of_model("File.fnmatch with these flags") if f < 0 || f > 31
    __sr_out_of_model("File.fnmatch of a String that is not valid UTF-8") unless s.valid_encoding? && t.valid_encoding?
    cs = t.chars
    ((f & 16).zero? ? [s.chars] : braces(s.chars, f)).any? { |x| match_path(x, cs, f) }
  end
  def self.match_path(ps, cs, f)
    return match_part(ps, cs, f) if (f & 2).zero?
    i = 0
    j = 0
    back = nil
    from = nil
    while true
      if glob_deep?(ps, i)
        i += 3 while glob_deep?(ps, i)
        back = i
        from = j
      end
      ok, i, j = match_from(ps, i, cs, j, f)
      if ok
        j += 1 while j < cs.size && cs[j] != "/"
        return true if i >= ps.size && j >= cs.size
        if i < ps.size && j < cs.size
          i += 1
          j += 1
          next
        end
      end
      return false if back.nil? || ((f & 4).zero? && cs[from] == ".")
      from += 1 while from < cs.size && cs[from] != "/"
      return false if from >= cs.size
      from += 1
      i = back
      j = from
    end
  end
end
