-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/private_key_file.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.Input

namespace SpinelSem.FromRuby.PrivateKeyFile

open SpinelSem

/-- `class FileData__sr` の `def __sr_library()` -/
def FileData__sr.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class FileData__sr` の `def initialize()` -/
def FileData__sr.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.seq (.ivarSet "@io" (.new "StringIO" [(.send (.str "") "%str_new" [])])) (.seq (.ivarSet "@writer" .nil) (.seq (.ivarSet "@version" (.int 0)) (.seq (.ivarSet "@null" (.bool false)) (.ivarSet "@folder" (.bool false))))))

/-- `class FileData__sr` の `def __sr_meta_made(perm)` -/
def FileData__sr.«__sr_meta_made» : MethodDef where
  name := "__sr_meta_made"
  params := ["perm"]
  body := (.seq (.ivarSet "@perm" (.arr [(.var "perm"), (.send (.const "$__sr_umask") "[]" [(.int 0)])])) (.seq (.ivarSet "@times" (.arr [(.arr [.nil]), (.arr [.nil]), (.arr [.nil]), (.arr [.nil])])) (.seq (.ivarSet "@ino" (.arr [.nil])) (.ivarSet "@names" (.int 1)))))

/-- `class FileData__sr` の `def __sr_meta_named(n)` -/
def FileData__sr.«__sr_meta_named» : MethodDef where
  name := "__sr_meta_named"
  params := ["n"]
  body := (.seq (.ite (.isA (.ivar "@names") "NilClass") (.send .nil "%oom:the names of the program's own file" []) .nil) (.seq (.ivarSet "@names" (.binop .add (.ivar "@names") (.var "n"))) (.send .self "__sr_meta_changed" [])))

/-- `class FileData__sr` の `def __sr_meta_written()` -/
def FileData__sr.«__sr_meta_written» : MethodDef where
  name := "__sr_meta_written"
  params := []
  body := (.seq (.ite (.ivar "@null") (.ret .nil) .nil) (.ivarSet "@times" (.arr [(.arr [.nil]), (.send (.ivar "@times") "[]" [(.int 1)]), (.arr [.nil]), (.send (.ivar "@times") "[]" [(.int 3)])])))

/-- `class FileData__sr` の `def __sr_meta_changed()` -/
def FileData__sr.«__sr_meta_changed» : MethodDef where
  name := "__sr_meta_changed"
  params := []
  body := (.seq (.ite (.ivar "@null") (.ret .nil) .nil) (.ivarSet "@times" (.arr [(.send (.ivar "@times") "[]" [(.int 0)]), (.send (.ivar "@times") "[]" [(.int 1)]), (.arr [.nil]), (.send (.ivar "@times") "[]" [(.int 3)])])))

/-- `class FileData__sr` の `def __sr_meta_read()` -/
def FileData__sr.«__sr_meta_read» : MethodDef where
  name := "__sr_meta_read"
  params := []
  body := (.seq (.ite (.ivar "@null") (.ret .nil) .nil) (.ivarSet "@times" (.arr [(.send (.ivar "@times") "[]" [(.int 0)]), (.arr [.nil]), (.send (.ivar "@times") "[]" [(.int 2)]), (.send (.ivar "@times") "[]" [(.int 3)])])))

/-- `class FileData__sr` の `def __sr_meta_usable(reads, writes)` -/
def FileData__sr.«__sr_meta_usable» : MethodDef where
  name := "__sr_meta_usable"
  params := ["reads", "writes"]
  body := (.seq (.ite (.isA (.ivar "@perm") "NilClass") (.ret .nil) .nil) (.seq (.assign "n" (.ite (.isA (.send (.ivar "@perm") "[]" [(.int 1)]) "NilClass") (.send (.ivar "@perm") "[]" [(.int 0)]) (.send (.send (.ivar "@perm") "[]" [(.int 0)]) "&" [(.send (.send (.ivar "@perm") "[]" [(.int 1)]) "~" [])]))) (.ite (.orOp (.andOp (.var "reads") (.send (.send (.var "n") "&" [(.int 256)]) "zero?" [])) (.andOp (.var "writes") (.send (.send (.var "n") "&" [(.int 128)]) "zero?" []))) (.send .nil "%oom:opening a file without the permission" []) .nil)))

/-- `class FileData__sr` の `def __sr_stat()` -/
def FileData__sr.«__sr_stat» : MethodDef where
  name := "__sr_stat"
  params := []
  body := (.seq (.ite (.ivar "@writer") (.send .nil "%oom:the attributes of a file that has writes not yet flushed" []) .nil) (.seq (.ite (.orOp (.ivar "@null") (.ivar "@folder")) (.send .nil "%oom:the attributes of a device or a directory by its handle" []) .nil) (.new "File__sr_Stat" [(.send (.ivar "@io") "size" []), (.ivar "@perm"), (.ivar "@times"), (.ivar "@ino"), (.ivar "@names")])))

/-- `class FileData__sr` の `def null()` -/
def FileData__sr.«null» : MethodDef where
  name := "null"
  params := []
  body := (.ivar "@null")

/-- `class FileData__sr` の `def __sr_discard()` -/
def FileData__sr.«__sr_discard» : MethodDef where
  name := "__sr_discard"
  params := []
  body := (.ivarSet "@null" (.bool true))

/-- `class FileData__sr` の `def io()` -/
def FileData__sr.«io» : MethodDef where
  name := "io"
  params := []
  body := (.seq (.ite (.ivar "@folder") (.send .nil "%oom:reading a directory as a file in this way" []) .nil) (.ivar "@io"))

/-- `class FileData__sr` の `def __sr_folder()` -/
def FileData__sr.«__sr_folder» : MethodDef where
  name := "__sr_folder"
  params := []
  body := (.ivarSet "@folder" (.bool true))

/-- `class FileData__sr` の `def folder()` -/
def FileData__sr.«folder» : MethodDef where
  name := "folder"
  params := []
  body := (.ivar "@folder")

/-- `class FileData__sr` の `def resize(n)` -/
def FileData__sr.«resize» : MethodDef where
  name := "resize"
  params := ["n"]
  body := (.seq (.send .self "__sr_meta_written" []) (.ite (.opCall .gt (.var "n") (.send (.ivar "@io") "size" [])) (.seq (.send (.ivar "@io") "seek" [(.send (.ivar "@io") "size" [])]) (.send (.ivar "@io") "write" [(.binop .mul (.str "\x00") (.binop .sub (.var "n") (.send (.ivar "@io") "size" [])))])) (.ite (.opCall .lt (.var "n") (.send (.ivar "@io") "size" [])) (.seq (.send (.ivar "@io") "truncate" [(.var "n")]) (.send .self "changed" [])) .nil)))

/-- `class FileData__sr` の `def writer()` -/
def FileData__sr.«writer» : MethodDef where
  name := "writer"
  params := []
  body := (.ivar "@writer")

/-- `class FileData__sr` の `def hold(h)` -/
def FileData__sr.«hold» : MethodDef where
  name := "hold"
  params := ["h"]
  body := (.ivarSet "@writer" (.var "h"))

/-- `class FileData__sr` の `def version()` -/
def FileData__sr.«version» : MethodDef where
  name := "version"
  params := []
  body := (.ivar "@version")

/-- `class FileData__sr` の `def changed()` -/
def FileData__sr.«changed» : MethodDef where
  name := "changed"
  params := []
  body := (.ivarSet "@version" (.binop .add (.ivar "@version") (.int 1)))

/-- `class FileData__sr` -/
def «FileData__sr» : ClassDef where
  name := "FileData__sr"
  members := [.defn FileData__sr.«__sr_library», .defn FileData__sr.«initialize», .defn FileData__sr.«__sr_meta_made», .defn FileData__sr.«__sr_meta_named», .defn FileData__sr.«__sr_meta_written», .defn FileData__sr.«__sr_meta_changed», .defn FileData__sr.«__sr_meta_read», .defn FileData__sr.«__sr_meta_usable», .defn FileData__sr.«__sr_stat», .defn FileData__sr.«null», .defn FileData__sr.«__sr_discard», .defn FileData__sr.«io», .defn FileData__sr.«__sr_folder», .defn FileData__sr.«folder», .defn FileData__sr.«resize», .defn FileData__sr.«writer», .defn FileData__sr.«hold», .defn FileData__sr.«version», .defn FileData__sr.«changed»]

/-- `class IO` の `def __sr_library()` -/
def IO.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class IO` の `def initialize(data, path, reads, writes, appends, binary, pipe)` -/
def IO.«initialize» : MethodDef where
  name := "initialize"
  params := ["data", "path", "reads", "writes", "appends", "binary", "pipe"]
  body := (.seq (.ivarSet "@data" (.var "data")) (.seq (.ivarSet "@path" (.ite (.isA (.var "path") "String") (.interp [(.var "path")]) (.var "path"))) (.seq (.ivarSet "@reads" (.var "reads")) (.seq (.ivarSet "@writes" (.var "writes")) (.seq (.ivarSet "@appends" (.var "appends")) (.seq (.ivarSet "@binary" (.var "binary")) (.seq (.ivarSet "@pipe" (.var "pipe")) (.seq (.ivarSet "@pos" (.int 0)) (.seq (.ivarSet "@ahead" (.int 0)) (.seq (.ivarSet "@version" (.int 0)) (.seq (.ivarSet "@lineno" (.int 0)) (.seq (.ivarSet "@sync" (.andOp (.var "pipe") (.var "writes"))) (.seq (.ivarSet "@closed" (.bool false)) (.ivarSet "@peer" .nil))))))))))))))

/-- `class IO` の `def __sr_path()` -/
def IO.«__sr_path» : MethodDef where
  name := "__sr_path"
  params := []
  body := (.ivar "@path")

/-- `class IO` の `def __sr_taken()` -/
def IO.«__sr_taken» : MethodDef where
  name := "__sr_taken"
  params := []
  body := (.ite (.opCall .gt (.ivar "@ahead") (.ivar "@pos")) (.ivar "@ahead") (.ivar "@pos"))

/-- `class IO` の `def __sr_open()` -/
def IO.«__sr_open» : MethodDef where
  name := "__sr_open"
  params := []
  body := (.ite (.ivar "@closed") (.raiseC "IOError" (.str "closed stream")) .nil)

/-- `class IO` の `def __sr_reading()` -/
def IO.«__sr_reading» : MethodDef where
  name := "__sr_reading"
  params := []
  body := (.seq (.ite (.ivar "@closed") (.raiseC "IOError" (.str "closed stream")) .nil) (.seq (.ite (.ivar "@reads") .nil (.raiseC "IOError" (.str "not opened for reading"))) (.seq (.send .self "__sr_settle" []) (.seq (.ite (.send (.ivar "@data") "writer" []) (.send .nil "%oom:reading a file that has writes not yet flushed by another handle" []) .nil) (.seq (.ite (.andOp (.opCall .gt (.ivar "@ahead") (.ivar "@pos")) (.opCall .ne (.ivar "@version") (.send (.ivar "@data") "version" []))) (.send .nil "%oom:reading a file that was changed after a part of it was read ahead" []) .nil) (.seq (.send (.send (.ivar "@data") "io" []) "seek" [(.ivar "@pos")]) (.seq (.ite (.ivar "@pipe") .nil (.send (.ivar "@data") "__sr_meta_read" [])) (.send (.ivar "@data") "io" []))))))))

/-- `class IO` の `def __sr_settle()` -/
def IO.«__sr_settle» : MethodDef where
  name := "__sr_settle"
  params := []
  body := (.ite (.send .nil "%conv" [(.str "%same"), (.send (.ivar "@data") "writer" []), .self]) (.send (.ivar "@data") "hold" [.nil]) .nil)

/-- `class IO` の `def __sr_fill(to)` -/
def IO.«__sr_fill» : MethodDef where
  name := "__sr_fill"
  params := ["to"]
  body := (.seq (.ite (.opCall .le (.ivar "@ahead") (.ivar "@pos")) (.ivarSet "@version" (.send (.ivar "@data") "version" [])) .nil) (.seq (.ite (.opCall .lt (.ivar "@ahead") (.ivar "@pos")) (.ivarSet "@ahead" (.ivar "@pos")) .nil) (.seq (.send .self "__sr_await" [(.var "to"), (.orOp (.opCall .lt (.ivar "@ahead") (.var "to")) (.opCall .eq (.ivar "@ahead") (.ivar "@pos")))]) (.seq (.assign "n" (.send (.send (.ivar "@data") "io" []) "size" [])) (.whileLoop (.orOp (.opCall .lt (.ivar "@ahead") (.var "to")) (.andOp (.opCall .eq (.ivar "@ahead") (.ivar "@pos")) (.opCall .lt (.ivar "@ahead") (.var "n")))) (.ivarSet "@ahead" (.ite (.opCall .gt (.binop .add (.ivar "@ahead") (.int 8192)) (.var "n")) (.var "n") (.binop .add (.ivar "@ahead") (.int 8192)))))))))

/-- `class IO` の `def __sr_await(to, more)` -/
def IO.«__sr_await» : MethodDef where
  name := "__sr_await"
  params := ["to", "more"]
  body := .nil

/-- `class IO` の `def __sr_as_text(s)` -/
def IO.«__sr_as_text» : MethodDef where
  name := "__sr_as_text"
  params := ["s"]
  body := (.ite (.andOp (.ivar "@binary") (.var "s")) (.send (.var "s") "b" []) (.var "s"))

/-- `class IO` の `def __sr_writing()` -/
def IO.«__sr_writing» : MethodDef where
  name := "__sr_writing"
  params := []
  body := (.seq (.ite (.ivar "@closed") (.raiseC "IOError" (.str "closed stream")) .nil) (.seq (.ite (.ivar "@writes") .nil (.raiseC "IOError" (.str "not opened for writing"))) (.seq (.ite (.andOp (.ivar "@pipe") (.send (.ivar "@peer") "closed?" [])) (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.andOp (.send (.ivar "@data") "writer" []) (.notOp (.send .nil "%conv" [(.str "%same"), (.send (.ivar "@data") "writer" []), .self]))) (.send .nil "%oom:two handles that write to one file" []) .nil) (.ivarSet "@ahead" (.int 0))))))

/-- `class IO` の `def __sr_put(s)` -/
def IO.«__sr_put» : MethodDef where
  name := "__sr_put"
  params := ["s"]
  body := (.seq (.ite (.orOp (.send (.ivar "@data") "null" []) (.send (.var "s") "empty?" [])) (.ret (.send (.var "s") "bytesize" [])) .nil) (.seq (.ite (.ivar "@pipe") .nil (.send (.ivar "@data") "__sr_meta_written" [])) (.seq (.assign "io" (.send (.ivar "@data") "io" [])) (.seq (.assign "at" (.ite (.orOp (.ivar "@appends") (.ivar "@pipe")) (.send (.var "io") "size" []) (.ivar "@pos"))) (.seq (.ite (.opCall .lt (.var "at") (.send (.var "io") "size" [])) (.send (.ivar "@data") "changed" []) (.ite (.opCall .gt (.var "at") (.send (.var "io") "size" [])) (.seq (.send (.var "io") "seek" [(.send (.var "io") "size" [])]) (.send (.var "io") "write" [(.binop .mul (.str "\x00") (.binop .sub (.var "at") (.send (.var "io") "size" [])))])) .nil)) (.seq (.send (.var "io") "seek" [(.var "at")]) (.seq (.assign "n" (.send (.var "io") "write" [(.var "s")])) (.seq (.ivarSet "@pos" (.send (.var "io") "pos" [])) (.seq (.ite (.andOp (.ivar "@pipe") (.opCall .gt (.binop .sub (.send (.var "io") "size" []) (.send (.ivar "@peer") "__sr_taken" [])) (.int 32768))) (.send .nil "%oom:writing so much to a pipe that the program may stop" []) .nil) (.var "n"))))))))))

/-- `class IO` の `def write(*xs)` -/
def IO.«write» : MethodDef where
  name := "write"
  params := []
  body := (.seq (.assign "xs" (.sendBlock (.var "xs") "map" [] ["x"] ["x"] (.call "Files__sr.string" [(.var "x")]))) (.seq (.ite (.andOp (.opCall .eq (.send (.var "xs") "size" []) (.int 1)) (.send (.send (.var "xs") "[]" [(.int 0)]) "empty?" [])) (.ret (.int 0)) .nil) (.seq (.send .self "__sr_writing" []) (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.assign "n" (.binop .add (.var "n") (.send .self "__sr_put" [(.var "x")])))) (.seq (.ite (.orOp (.ivar "@sync") (.ivar "@pipe")) .nil (.send (.ivar "@data") "hold" [.self])) (.var "n")))))))
  rest := some "xs"

/-- `class IO` の `def __sr_keeps()` -/
def IO.«__sr_keeps» : MethodDef where
  name := "__sr_keeps"
  params := []
  body := (.ite (.andOp (.ivar "@pipe") (.opCall .gt (.ivar "@ahead") (.ivar "@pos"))) (.send .nil "%oom:moving in a pipe after a part of it was read ahead" []) .nil)

/-- `class IO` の `def close()` -/
def IO.«close» : MethodDef where
  name := "close"
  params := []
  body := (.seq (.ite (.ivar "@closed") (.ret .nil) .nil) (.seq (.send .self "__sr_settle" []) (.seq (.ivarSet "@closed" (.bool true)) .nil)))

/-- `class IO` の `def closed?()` -/
def IO.«closed?» : MethodDef where
  name := "closed?"
  params := []
  body := (.ivar "@closed")

/-- `class IO` の `def __sr_separated(sep)` -/
def IO.«__sr_separated» : MethodDef where
  name := "__sr_separated"
  params := ["sep"]
  body := (.seq (.ite (.orOp (.notOp (.isA (.var "sep") "String")) (.send (.var "sep") "ascii_only?" [])) (.ret .nil) .nil) (.seq (.send .self "__sr_open" []) (.seq (.assign "bytes" (.opCall .eq (.send (.var "sep") "encoding" []) (.send .nil "%conv" [(.str "%encoding"), (.str "ASCII-8BIT")]))) (.ite (.opCall .ne (.ite (.ivar "@binary") (.bool true) (.bool false)) (.var "bytes")) (.raiseC "ArgumentError" (.interp [(.str "encoding mismatch: "), (.ite (.ivar "@binary") (.str "ASCII-8BIT") (.str "UTF-8")), (.str " IO with "), (.ite (.var "bytes") (.str "ASCII-8BIT") (.str "UTF-8")), (.str " RS")])) .nil))))

/-- `class IO` の `def __sr_line(sep, limit)` -/
def IO.«__sr_line» : MethodDef where
  name := "__sr_line"
  params := ["sep", "limit"]
  body := (.seq (.call "Files__sr.separator" [(.var "sep"), (.var "limit")]) (.seq (.send .self "__sr_separated" [(.var "sep")]) (.seq (.assign "io" (.send .self "__sr_reading" [])) (.seq (.ite (.orOp (.opCall .eq (.var "sep") (.int 0)) (.opCall .eq (.var "limit") (.int 0))) (.ret (.send .self "__sr_as_text" [(.send (.str "") "%str_new" [])])) .nil) (.seq (.assign "s" (.ite (.opCall .eq (.var "sep") (.str "")) (.send .self "__sr_paragraph" [(.var "io"), (.var "limit")]) (.ite (.ivar "@binary") (.send .self "__sr_bytes_line" [(.var "io"), (.var "sep"), (.var "limit")]) (.ite (.opCall .eq (.var "sep") (.sym "__sr_unset")) (.send (.var "io") "gets" []) (.ite (.opCall .eq (.var "limit") (.sym "__sr_unset")) (.send (.var "io") "gets" [(.var "sep")]) (.send (.var "io") "gets" [(.var "sep"), (.var "limit")])))))) (.seq (.assign "to" (.send (.var "io") "pos" [])) (.seq (.ite (.andOp (.andOp (.andOp (.ivar "@pipe") (.notOp (.send (.ivar "@peer") "closed?" []))) (.opCall .eq (.var "to") (.send (.var "io") "size" []))) (.orOp (.isA (.var "s") "NilClass") (.notOp (.andOp (.opCall .eq (.var "sep") (.sym "__sr_unset")) (.send (.var "s") "end_with?" [(.str "\n")]))))) (.send .nil "%oom:reading a line that a pipe has not finished" []) .nil) (.seq (.ite (.var "s") (.seq (.send .self "__sr_fill" [(.var "to")]) (.ite (.send .self "__sr_whole_line?" [(.var "s"), (.var "sep"), (.var "limit")]) (.ivarSet "@lineno" (.binop .add (.ivar "@lineno") (.int 1))) .nil)) .nil) (.seq (.ivarSet "@pos" (.var "to")) (.send .self "__sr_as_text" [(.var "s")]))))))))))

/-- `class IO` の `def __sr_paragraph(io, limit)` -/
def IO.«__sr_paragraph» : MethodDef where
  name := "__sr_paragraph"
  params := ["io", "limit"]
  body := (.seq (.assign "s" .nil) (.seq (.whileLoop (.assign "x" (.send (.var "io") "gets" [])) (.seq (.ite (.andOp (.isA (.var "s") "NilClass") (.opCall .eq (.var "x") (.str "\n"))) .nil (.assign "s" (.ite (.isA (.var "s") "NilClass") (.var "x") (.interp [(.var "s"), (.var "x")])))) (.ite (.andOp (.notOp (.isA (.var "s") "NilClass")) (.send (.var "s") "end_with?" [(.str "\n\n")])) (.brk .nil) .nil))) (.seq (.ite (.andOp (.andOp (.andOp (.isA (.var "limit") "Integer") (.notOp (.send (.var "limit") "negative?" []))) (.notOp (.isA (.var "s") "NilClass"))) (.opCall .ge (.send (.var "s") "bytesize" []) (.var "limit"))) (.send .nil "%oom:a limit of a paragraph" []) .nil) (.seq (.assign "at" (.send (.var "io") "pos" [])) (.seq (.whileLoop (.opCall .eq (.send (.var "io") "getbyte" []) (.int 10)) (.assign "at" (.send (.var "io") "pos" []))) (.seq (.send (.var "io") "seek" [(.var "at")]) (.var "s")))))))

/-- `class IO` の `def __sr_bytes_line(io, sep, limit)` -/
def IO.«__sr_bytes_line» : MethodDef where
  name := "__sr_bytes_line"
  params := ["io", "sep", "limit"]
  body := (.seq (.assign "n" (.ite (.isA (.var "sep") "Integer") (.var "sep") (.var "limit"))) (.seq (.assign "s" (.ite (.orOp (.opCall .eq (.var "sep") (.sym "__sr_unset")) (.isA (.var "sep") "Integer")) (.send (.var "io") "gets" []) (.send (.var "io") "gets" [(.var "sep")]))) (.seq (.ite (.orOp (.orOp (.orOp (.isA (.var "s") "NilClass") (.notOp (.isA (.var "n") "Integer"))) (.send (.var "n") "negative?" [])) (.opCall .le (.send (.var "s") "bytesize" []) (.var "n"))) (.ret (.var "s")) .nil) (.seq (.send (.var "io") "seek" [(.ivar "@pos")]) (.send (.var "io") "read" [(.var "n")])))))

/-- `class IO` の `def __sr_whole_line?(s, sep, limit)` -/
def IO.«__sr_whole_line?» : MethodDef where
  name := "__sr_whole_line?"
  params := ["s", "sep", "limit"]
  body := (.seq (.assign "n" (.ite (.isA (.var "sep") "Integer") (.var "sep") (.var "limit"))) (.seq (.ite (.orOp (.orOp (.orOp (.opCall .eq (.var "n") (.sym "__sr_unset")) (.isA (.var "n") "NilClass")) (.opCall .lt (.var "n") (.int 0))) (.opCall .lt (.send (.var "s") "bytesize" []) (.var "n"))) (.ret (.bool true)) .nil) (.seq (.ite (.isA (.var "sep") "NilClass") (.ret (.bool false)) .nil) (.send (.var "s") "end_with?" [(.ite (.orOp (.isA (.var "sep") "Integer") (.opCall .eq (.var "sep") (.sym "__sr_unset"))) (.str "\n") (.ite (.opCall .eq (.var "sep") (.str "")) (.str "\n\n") (.var "sep")))]))))

/-- `class IO` の `def each()` -/
def IO.«each» : MethodDef where
  name := "each"
  params := []
  body := (.seq (.ite .blockGiven .nil (.send .nil "%oom:IO#each without a block" [])) (.seq (.send .self "__sr_reading" []) (.seq (.whileLoop (.assign "s" (.send .self "__sr_line" [(.sym "__sr_unset"), (.sym "__sr_unset")])) (.yield [(.var "s")])) .self)))

/-- `class IO` の `def __sr_seekable()` -/
def IO.«__sr_seekable» : MethodDef where
  name := "__sr_seekable"
  params := []
  body := (.seq (.send .self "__sr_open" []) (.seq (.send .self "__sr_keeps" []) (.seq (.ite (.ivar "@pipe") (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.send (.ivar "@data") "folder" []) (.send .nil "%oom:the position in a directory" []) .nil) (.send .self "__sr_settle" [])))))

/-- `class IO` の `def __sr_move(n)` -/
def IO.«__sr_move» : MethodDef where
  name := "__sr_move"
  params := ["n"]
  body := (.seq (.ivarSet "@pos" (.var "n")) (.ivarSet "@ahead" (.int 0)))

/-- `class IO` の `def __sr_pos(n)` -/
def IO.«__sr_pos» : MethodDef where
  name := "__sr_pos"
  params := ["n"]
  body := (.seq (.ite (.isA (.var "n") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.isA (.var "n") "String") (.raiseC "TypeError" (.str "no implicit conversion of String into Integer")) .nil) (.seq (.ite (.andOp (.isA (.var "n") "Integer") (.opCall .lt (.send (.var "n") "abs" []) (.int 4611686018427387904))) .nil (.send .nil "%oom:a position of this kind" [])) (.seq (.send .self "__sr_seekable" []) (.seq (.ite (.send (.var "n") "negative?" []) (.send .nil "%oom:a system call error" []) .nil) (.send .self "__sr_move" [(.var "n")]))))))

/-- `class IO` の `def stat()` -/
def IO.«stat» : MethodDef where
  name := "stat"
  params := []
  body := (.send .self "__sr_now" [])

/-- `class IO` の `def __sr_now()` -/
def IO.«__sr_now» : MethodDef where
  name := "__sr_now"
  params := []
  body := (.seq (.send .self "__sr_open" []) (.seq (.ite (.ivar "@pipe") (.send .nil "%oom:the attributes of a pipe" []) .nil) (.send (.ivar "@data") "__sr_stat" [])))

/-- `class IO` の `def inspect()` -/
def IO.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.seq (.ite (.ivar "@pipe") .nil (.ret (.ite (.ivar "@closed") (.interp [(.str "#<File:"), (.call "Files__sr.shown" [(.ivar "@path")]), (.str " (closed)>")]) (.interp [(.str "#<File:"), (.call "Files__sr.shown" [(.ivar "@path")]), (.str ">")])))) (.seq (.ite (.ivar "@closed") .nil (.send .nil "%oom:the file descriptor of a pipe" [])) (.str "#<IO:(closed)>")))

/-- `class IO` の `def mode(*xs)` -/
def IO.«mode» : MethodDef where
  name := "mode"
  params := []
  body := (.raiseC "NoMethodError" (.interp [(.str "undefined method 'mode' for an instance of "), (.send (.send (.send .nil "%conv" [(.str "%class"), .self]) "to_s" []) "gsub" [(.str "__sr_"), (.str "::")])]))
  rest := some "xs"

/-- `class IO` -/
def «IO» : ClassDef where
  name := "IO"
  members := [.defn IO.«__sr_library», .defn IO.«initialize», .defn IO.«__sr_path», .defn IO.«__sr_taken», .defn IO.«__sr_open», .defn IO.«__sr_reading», .defn IO.«__sr_settle», .defn IO.«__sr_fill», .defn IO.«__sr_await», .defn IO.«__sr_as_text», .defn IO.«__sr_writing», .defn IO.«__sr_put», .defn IO.«write», .defn IO.«__sr_keeps», .defn IO.«close», .defn IO.«closed?», .defn IO.«__sr_separated», .defn IO.«__sr_line», .defn IO.«__sr_paragraph», .defn IO.«__sr_bytes_line», .defn IO.«__sr_whole_line?», .defn IO.«each», .defn IO.«__sr_seekable», .defn IO.«__sr_move», .defn IO.«__sr_pos», .defn IO.«stat», .defn IO.«__sr_now», .defn IO.«inspect», .defn IO.«mode»]
  includes := ["Enumerable"]

/-- `class File` の `def __sr_library()` -/
def File.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class File` の `def self.write(path, x, at = nil)` -/
def File.«self.write» : MethodDef where
  name := "write"
  params := ["path", "x", "at"]
  body := (.call "File.__sr_write" [(.var "path"), (.var "x"), (.var "at"), .nil, (.str "w")])
  defaults := [.nil]

/-- `class File` の `def self.__sr_write(path, x, at, encoding, mode, perm = nil)` -/
def File.«self.__sr_write» : MethodDef where
  name := "__sr_write"
  params := ["path", "x", "at", "encoding", "mode", "perm"]
  body := (.seq (.ite (.orOp (.isA (.var "at") "NilClass") (.andOp (.andOp (.isA (.var "at") "Integer") (.notOp (.send (.var "at") "negative?" []))) (.opCall .eq (.var "mode") (.str "w")))) .nil (.send .nil "%oom:writing to a place of this kind" [])) (.seq (.assign "f" (.call "Files__sr.open" [(.var "path"), (.ite (.isA (.var "at") "NilClass") (.var "mode") (.int 65)), (.var "encoding"), (.var "perm")])) (.seq (.ite (.var "at") (.send (.var "f") "__sr_pos" [(.var "at")]) .nil) (.seq (.assign "n" (.send (.var "f") "write" [(.var "x")])) (.seq (.send (.var "f") "close" []) (.var "n"))))))
  defaults := [.nil]

/-- `class File` の `def self.stat(path)` -/
def File.«self.stat» : MethodDef where
  name := "stat"
  params := ["path"]
  body := (.call "Files__sr.stat" [(.call "Files__sr.text" [(.var "path")]), (.str "rb_file_s_stat")])

/-- `class File` の `def self.join(*xs)` -/
def File.«self.join» : MethodDef where
  name := "join"
  params := []
  body := (.call "Files__sr.join" [(.var "xs"), (.int 0)])
  rest := some "xs"

/-- `class File < IO` -/
def «File» : ClassDef where
  name := "File"
  members := [.defn File.«__sr_library», .writer "%frozen"]
  parent := some "IO"
  smethods := [File.«self.write», File.«self.__sr_write», File.«self.stat», File.«self.join»]

/-- `class File__sr_Stat` の `def __sr_library()` -/
def File__sr_Stat.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class File__sr_Stat` の `def initialize(size, perm, times, ino, names)` -/
def File__sr_Stat.«initialize» : MethodDef where
  name := "initialize"
  params := ["size", "perm", "times", "ino", "names"]
  body := (.seq (.ivarSet "@size" (.var "size")) (.seq (.ivarSet "@perm" (.var "perm")) (.seq (.ivarSet "@times" (.var "times")) (.seq (.ivarSet "@ino" (.var "ino")) (.seq (.ivarSet "@dev" (.arr [.nil])) (.seq (.ivarSet "@uid" (.arr [.nil])) (.seq (.ivarSet "@gid" (.arr [.nil])) (.seq (.ivarSet "@blksize" (.arr [.nil])) (.seq (.ivarSet "@blocks" (.arr [.nil])) (.seq (.ivarSet "@nlink" (.arr [(.var "names")])) (.ivarSet "@link" (.bool false))))))))))))

/-- `class File__sr_Stat` の `def __sr_bits()` -/
def File__sr_Stat.«__sr_bits» : MethodDef where
  name := "__sr_bits"
  params := []
  body := (.seq (.assign "first" (.call "Files__sr.first_umask" [])) (.seq (.ite (.isA (.ivar "@perm") "NilClass") (.send .nil "%oom:the mode of a directory that the program did not make" []) .nil) (.seq (.assign "mask" (.send (.ivar "@perm") "[]" [(.int 1)])) (.seq (.ite (.isA (.var "mask") "NilClass") (.seq (.ite (.isA (.var "first") "NilClass") (.send .nil "%oom:more readings of the clock than the input has" []) .nil) (.assign "mask" (.var "first"))) .nil) (.send (.send (.ivar "@perm") "[]" [(.int 0)]) "&" [(.send (.var "mask") "~" [])])))))

/-- `class File__sr_Stat` の `def mode()` -/
def File__sr_Stat.«mode» : MethodDef where
  name := "mode"
  params := []
  body := (.binop .add (.send .self "__sr_bits" []) (.ite (.isA (.ivar "@size") "NilClass") (.int 16384) (.ite (.ivar "@link") (.int 40960) (.int 32768))))

/-- `class File__sr_Stat` の `def __sr_mtime()` -/
def File__sr_Stat.«__sr_mtime» : MethodDef where
  name := "__sr_mtime"
  params := []
  body := (.call "Files__sr.draw" [(.send (.ivar "@times") "[]" [(.int 0)])])

/-- `class File__sr_Stat` の `def <=>(o)` -/
def File__sr_Stat.«<=>» : MethodDef where
  name := "<=>"
  params := ["o"]
  body := (.seq (.ite (.isA (.var "o") "File__sr_Stat") .nil (.ret .nil)) (.seq (.assign "a" (.send .self "__sr_mtime" [])) (.seq (.assign "b" (.send (.var "o") "__sr_mtime" [])) (.send (.var "a") "<=>" [(.var "b")]))))

/-- `class File__sr_Stat` の `def inspect()` -/
def File__sr_Stat.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.send .nil "%oom:File::Stat#inspect" [])

/-- `class File__sr_Stat` -/
def «File__sr_Stat» : ClassDef where
  name := "File__sr_Stat"
  members := [.defn File__sr_Stat.«__sr_library», .defn File__sr_Stat.«initialize», .defn File__sr_Stat.«__sr_bits», .defn File__sr_Stat.«mode», .defn File__sr_Stat.«__sr_mtime», .defn File__sr_Stat.«<=>», .defn File__sr_Stat.«inspect», .writer "%frozen"]
  includes := ["Comparable"]

/-- `class Dir` の `def __sr_library()` -/
def Dir.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class Dir` の `def initialize(path, enc = nil)` -/
def Dir.«initialize» : MethodDef where
  name := "initialize"
  params := ["path", "enc"]
  body := (.seq (.ivarSet "@path" (.send (.call "Files__sr.text" [(.var "path")]) "dup" [])) (.seq (.ivarSet "@binary" (.call "Files__sr.binary?" [(.var "enc")])) (.seq (.ivarSet "@key" (.call "Files__sr.dir_key" [(.var "path"), (.str "dir_initialize")])) (.seq (.ivarSet "@made" (.send (.send (.const "$__sr_new_dirs") "[]" [(.int 0)]) "[]" [(.ivar "@key")])) (.seq (.ivarSet "@names" .nil) (.seq (.ivarSet "@at" (.int 0)) (.ivarSet "@closed" (.bool false))))))))
  defaults := [.nil]

/-- `class Dir` の `def self.mktmpdir(prefix = nil, parent = nil)` -/
def Dir.«self.mktmpdir» : MethodDef where
  name := "mktmpdir"
  params := ["prefix", "parent"]
  body := (.seq (.ite (.isA (.var "parent") "NilClass") .nil (.send .nil "%oom:Dir.mktmpdir in a given directory" [])) (.seq (.ite (.orOp (.isA (.var "prefix") "NilClass") (.isA (.var "prefix") "String")) .nil (.send .nil "%oom:Dir.mktmpdir with a prefix of this kind" [])) (.seq (.send (.const "$__sr_dirs") "[]=" [(.int 0), (.binop .add (.send (.const "$__sr_dirs") "[]" [(.int 0)]) (.int 1))]) (.seq (.assign "path" (.interp [(.str "/󰀀tmp/󰀀d"), (.send (.send (.send (.const "$__sr_dirs") "[]" [(.int 0)]) "to_s" []) "rjust" [(.int 6), (.str "0")])])) (.seq (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]=" [(.var "path"), (.sym "dir")]) (.seq (.send (.send (.const "$__sr_new_dirs") "[]" [(.int 0)]) "[]=" [(.var "path"), (.int 1)]) (.seq (.send (.send (.const "$__sr_dir_meta") "[]" [(.int 0)]) "[]=" [(.var "path"), (.call "Files__sr.__sr_meta_temp" [])]) (.seq (.ite .blockGiven .nil (.ret (.var "path"))) (.ensure (.yield [(.var "path")]) (.call "Files__sr.remove_tree" [(.var "path")]))))))))))
  defaults := [.nil, .nil]

/-- `class Dir` -/
def «Dir» : ClassDef where
  name := "Dir"
  members := [.defn Dir.«__sr_library», .defn Dir.«initialize», .writer "%frozen"]
  smethods := [Dir.«self.mktmpdir»]

/-- `module Files__sr` の `def self.draw(cell)` -/
def Files__sr.«self.draw» : MethodDef where
  name := "draw"
  params := ["cell"]
  body := (.seq (.assign "n" (.send (.const "$%clock") "shift" [])) (.seq (.ite (.isA (.send (.var "cell") "[]" [(.int 0)]) "NilClass") (.send (.var "cell") "[]=" [(.int 0), (.var "n")]) .nil) (.seq (.ite (.isA (.send (.var "cell") "[]" [(.int 0)]) "NilClass") (.send .nil "%oom:more readings of the clock than the input has" []) .nil) (.send (.var "cell") "[]" [(.int 0)]))))

/-- `module Files__sr` の `def self.first_umask()` -/
def Files__sr.«self.first_umask» : MethodDef where
  name := "first_umask"
  params := []
  body := (.seq (.assign "n" (.send (.const "$%clock") "shift" [])) (.seq (.ite (.andOp (.isA (.send (.const "$__sr_first_umask") "[]" [(.int 0)]) "NilClass") (.notOp (.isA (.var "n") "NilClass"))) (.send (.const "$__sr_first_umask") "[]=" [(.int 0), (.send (.var "n") "&" [(.int 63)])]) .nil) (.send (.const "$__sr_first_umask") "[]" [(.int 0)])))

/-- `module Files__sr` の `def self.perm(x)` -/
def Files__sr.«self.perm» : MethodDef where
  name := "perm"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.isA (.var "x") "String") (.raiseC "TypeError" (.str "no implicit conversion of String into Integer")) .nil) (.seq (.ite (.andOp (.andOp (.isA (.var "x") "Integer") (.opCall .ge (.var "x") (.int 0))) (.opCall .lt (.var "x") (.int 1024))) .nil (.send .nil "%oom:permissions of this kind" [])) (.var "x"))))

/-- `module Files__sr` の `def self.__sr_meta_temp()` -/
def Files__sr.«self.__sr_meta_temp» : MethodDef where
  name := "__sr_meta_temp"
  params := []
  body := (.arr [(.arr [(.int 448), (.int 0)]), (.arr [.nil])])

/-- `module Files__sr` の `def self.stat(x, at)` -/
def Files__sr.«self.stat» : MethodDef where
  name := "stat"
  params := ["x", "at"]
  body := (.seq (.ite (.isA (.var "x") "IO") (.ret (.send (.var "x") "__sr_now" [])) .nil) (.seq (.ite (.andOp (.andOp (.opCall .ne (.call "Files__sr.key" [(.var "x")]) (.str "/")) (.opCall .ne (.call "Files__sr.key" [(.var "x")]) (.str "."))) (.isA (.call "Files__sr.state_of" [(.call "Files__sr.parent" [(.call "Files__sr.key" [(.var "x")])])]) "FileData__sr")) (.send .nil "%oom:a system call error" []) .nil) (.seq (.assign "d" (.call "Files__sr.at" [(.var "x")])) (.seq (.ite (.isA (.var "d") "NilClass") (.send .nil "%oom:a system call error" []) .nil) (.call "Files__sr.stat_of" [(.var "d"), (.var "x")])))))

/-- `module Files__sr` の `def self.stat_of(d, x)` -/
def Files__sr.«self.stat_of» : MethodDef where
  name := "stat_of"
  params := ["d", "x"]
  body := (.seq (.ite (.isA (.var "d") "FileData__sr") (.ret (.send (.var "d") "__sr_stat" [])) .nil) (.seq (.ite (.opCall .eq (.var "d") (.sym "dir")) .nil (.send .nil "%oom:the attributes of a device" [])) (.seq (.assign "k" (.call "Files__sr.key" [(.var "x")])) (.seq (.ite (.send (.send (.const "$__sr_dir_meta") "[]" [(.int 0)]) "key?" [(.var "k")]) .nil (.send (.send (.const "$__sr_dir_meta") "[]" [(.int 0)]) "[]=" [(.var "k"), (.arr [.nil, (.arr [.nil])])])) (.seq (.masgn [(.var "perm"), (.var "ino")] [(.send (.send (.const "$__sr_dir_meta") "[]" [(.int 0)]) "[]" [(.var "k")])]) (.new "File__sr_Stat" [.nil, (.var "perm"), (.arr [(.arr [.nil]), (.arr [.nil]), (.arr [.nil]), (.arr [.nil])]), (.var "ino"), .nil]))))))

/-- `module Files__sr` の `def self.shown(s)` -/
def Files__sr.«self.shown» : MethodDef where
  name := "shown"
  params := ["s"]
  body := (.seq (.ite (.send (.var "s") "include?" [(.str "󰀀")]) (.send .nil "%oom:a path that contains a process number or the name of a temporary directory" []) .nil) (.var "s"))

/-- `module Files__sr` の `def self.string(x)` -/
def Files__sr.«self.string» : MethodDef where
  name := "string"
  params := ["x"]
  body := (.seq (.assign "s" (.interp [(.var "x")])) (.seq (.ite (.andOp (.send (.var "s") "include?" [(.str "__sr_")]) (.notOp (.isA (.var "x") "String"))) (.send .nil "%oom:the name of a class in a file" []) .nil) (.var "s")))

/-- `module Files__sr` の `def self.text(x)` -/
def Files__sr.«self.text» : MethodDef where
  name := "text"
  params := ["x"]
  body := (.seq (.ite (.andOp (.isA (.var "x") "String") (.send (.var "x") "include?" [(.str "\x00")])) (.raiseC "ArgumentError" (.str "path name contains null byte")) .nil) (.seq (.ite (.isA (.var "x") "String") (.ret (.var "x")) .nil) (.seq (.ite (.isA (.var "x") "File") (.ret (.send (.var "x") "__sr_path" [])) .nil) (.seq (.ite (.isA (.var "x") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion of nil into String")) .nil) (.seq (.ite (.isA (.var "x") "Integer") (.raiseC "TypeError" (.str "no implicit conversion of Integer into String")) .nil) (.send .nil "%oom:a path that is not a String" []))))))

/-- `module Files__sr` の `def self.key(x)` -/
def Files__sr.«self.key» : MethodDef where
  name := "key"
  params := ["x"]
  body := (.seq (.assign "s" (.call "Files__sr.text" [(.var "x")])) (.seq (.ite (.orOp (.orOp (.send (.var "s") "empty?" []) (.send (.var "s") "start_with?" [(.str "~")])) (.send (.var "s") "start_with?" [(.str "|")])) (.send .nil "%oom:a path of this form" []) .nil) (.seq (.ite (.andOp (.notOp (.send (.var "s") "ascii_only?" [])) (.opCall .eq (.send (.var "s") "encoding" []) (.send .nil "%conv" [(.str "%encoding"), (.str "ASCII-8BIT")]))) (.send .nil "%oom:a path of bytes" []) .nil) (.seq (.assign "parts" (.sendBlock (.send (.var "s") "split" [(.str "/")]) "reject" [] ["y"] ["y"] (.orOp (.send (.var "y") "empty?" []) (.opCall .eq (.var "y") (.str "."))))) (.seq (.assign "top" (.ite (.send (.var "s") "start_with?" [(.str "/")]) (.str "") (.ite (.opCall .eq (.send (.const "$__sr_cwd") "[]" [(.int 0)]) (.str "/")) (.str "") (.send (.const "$__sr_cwd") "[]" [(.int 0)])))) (.seq (.ite (.andOp (.send (.var "s") "start_with?" [(.str "/")]) (.opCall .eq (.send (.var "parts") "[]" [(.int 0)]) (.str "󰀀cwd"))) (.seq (.assign "top" (.str ".")) (.assign "parts" (.send (.var "parts") "drop" [(.int 1)]))) .nil) (.seq (.ite (.send (.var "parts") "include?" [(.str "..")]) (.ret (.call "Files__sr.up" [(.var "top"), (.var "parts")])) .nil) (.seq (.ite (.send (.var "parts") "empty?" []) (.ret (.ite (.opCall .eq (.var "top") (.str "")) (.str "/") (.var "top"))) .nil) (.interp [(.var "top"), (.str "/"), (.send (.var "parts") "join" [(.str "/")])])))))))))

/-- `module Files__sr` の `def self.up(top, parts)` -/
def Files__sr.«self.up» : MethodDef where
  name := "up"
  params := ["top", "parts"]
  body := (.seq (.assign "k" (.var "top")) (.seq (.sendBlock (.var "parts") "each" [] ["y"] ["y"] (.ite (.opCall .eq (.var "y") (.str "..")) (.seq (.ite (.andOp (.send (.send (.const "$__sr_new_dirs") "[]" [(.int 0)]) "key?" [(.var "k")]) (.opCall .eq (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]" [(.var "k")]) (.sym "dir"))) .nil (.send .nil "%oom:a path with .." [])) (.assign "k" (.call "Files__sr.parent" [(.var "k")]))) (.assign "k" (.interp [(.var "k"), (.str "/"), (.var "y")])))) (.var "k")))

/-- `module Files__sr` の `def self.at(x)` -/
def Files__sr.«self.at» : MethodDef where
  name := "at"
  params := ["x"]
  body := (.seq (.assign "d" (.call "Files__sr.state_of" [(.call "Files__sr.key" [(.var "x")])])) (.seq (.ite (.opCall .eq (.var "d") (.sym "unknown")) (.send .nil "%oom:whether a file exists before the program writes it" []) .nil) (.seq (.ite (.orOp (.isA (.var "d") "NilClass") (.opCall .eq (.var "d") (.sym "dir"))) .nil (.call "Files__sr.unslashed" [(.var "x")])) (.var "d"))))

/-- `module Files__sr` の `def self.unslashed(x)` -/
def Files__sr.«self.unslashed» : MethodDef where
  name := "unslashed"
  params := ["x"]
  body := (.ite (.call "Files__sr.slashed?" [(.var "x")]) (.send .nil "%oom:a name that ends with a slash but is not a directory" []) .nil)

/-- `module Files__sr` の `def self.slashed?(x)` -/
def Files__sr.«self.slashed?» : MethodDef where
  name := "slashed?"
  params := ["x"]
  body := (.orOp (.send (.call "Files__sr.text" [(.var "x")]) "end_with?" [(.str "/")]) (.send (.call "Files__sr.text" [(.var "x")]) "end_with?" [(.str "/.")]))

/-- `module Files__sr` の `def self.__sr_meta_closed(k)` -/
def Files__sr.«self.__sr_meta_closed» : MethodDef where
  name := "__sr_meta_closed"
  params := ["k"]
  body := (.sendBlock (.send (.const "$__sr_dir_meta") "[]" [(.int 0)]) "each" [] ["d", "m"] ["d", "m"] (.ite (.andOp (.andOp (.andOp (.opCall .ne (.var "d") (.var "k")) (.send (.var "m") "[]" [(.int 0)])) (.opCall .eq (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]" [(.var "d")]) (.sym "dir"))) (.opCall .ne (.send (.send (.send (.send (.var "m") "[]" [(.int 0)]) "[]" [(.int 0)]) "&" [(.send (.ite (.isA (.send (.send (.var "m") "[]" [(.int 0)]) "[]" [(.int 1)]) "NilClass") (.int 0) (.send (.send (.var "m") "[]" [(.int 0)]) "[]" [(.int 1)])) "~" [])]) "&" [(.int 448)]) (.int 448))) (.send .nil "%oom:a name beside a directory without the permission" []) .nil))

/-- `module Files__sr` の `def self.state_of(k)` -/
def Files__sr.«self.state_of» : MethodDef where
  name := "state_of"
  params := ["k"]
  body := (.seq (.call "Files__sr.__sr_meta_closed" [(.var "k")]) (.seq (.ite (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "key?" [(.var "k")]) (.ret (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]" [(.var "k")])) .nil) (.seq (.ite (.orOp (.orOp (.opCall .eq (.var "k") (.str "/")) (.opCall .eq (.var "k") (.str "."))) (.opCall .eq (.var "k") (.str "/󰀀tmp"))) (.ret (.sym "dir")) .nil) (.seq (.ite (.opCall .eq (.var "k") (.str "/dev/null")) (.ret (.sym "null")) .nil) (.seq (.assign "d" (.call "Files__sr.state_of" [(.call "Files__sr.parent" [(.var "k")])])) (.seq (.ite (.isA (.var "d") "NilClass") (.ret .nil) .nil) (.seq (.ite (.isA (.var "d") "FileData__sr") (.send .nil "%oom:a file inside a file" []) .nil) (.seq (.ite (.send (.send (.var "k") "[]" [(.send (.call "Files__sr.parent" [(.var "k")]) "size" []), (.send (.var "k") "size" [])]) "include?" [(.str "󰀀pid")]) (.ret .nil) .nil) (.ite (.send (.send (.const "$__sr_new_dirs") "[]" [(.int 0)]) "key?" [(.call "Files__sr.parent" [(.var "k")])]) .nil (.sym "unknown"))))))))))

/-- `module Files__sr` の `def self.parent(k)` -/
def Files__sr.«self.parent» : MethodDef where
  name := "parent"
  params := ["k"]
  body := (.seq (.assign "i" (.send (.var "k") "rindex" [(.str "/")])) (.ite (.send (.var "i") "zero?" []) (.str "/") (.send (.var "k") "[]" [(.int 0), (.var "i")])))

/-- `module Files__sr` の `def self.__sr_failed(words, at, path)` -/
def Files__sr.«self.__sr_failed» : MethodDef where
  name := "__sr_failed"
  params := ["words", "at", "path"]
  body := (.seq (.assign "t" (.call "Files__sr.text" [(.var "path")])) (.seq (.ite (.send (.const "$__sr_error_texts") "[]" [(.int 0)]) (.call "Files__sr.shown" [(.var "t")]) .nil) (.interp [(.var "words"), (.str " @ "), (.var "at"), (.str " - "), (.var "t")])))

/-- `module Files__sr` の `def self.mode(m)` -/
def Files__sr.«self.mode» : MethodDef where
  name := "mode"
  params := ["m"]
  body := (.seq (.ite (.isA (.var "m") "Integer") (.ret (.call "Files__sr.flags" [(.var "m")])) .nil) (.seq (.ite (.isA (.var "m") "String") .nil (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.send (.send (.send .nil "%conv" [(.str "%class"), (.var "m")]) "to_s" []) "gsub" [(.str "__sr_"), (.str "::")]), (.str " into String")]))) (.seq (.masgn [(.var "name"), (.var "enc")] [(.send (.var "m") "split" [(.str ":"), (.int 2)])]) (.seq (.ite (.isA (.var "name") "NilClass") (.assign "name" (.str "")) .nil) (.seq (.assign "b" (.send (.var "name") "[]" [(.int 0), (.int 1)])) (.seq (.assign "rest" (.orOp (.send (.var "name") "[]" [(.int 1), (.send (.var "name") "size" [])]) (.str ""))) (.seq (.ite (.andOp (.send (.arr [(.str "r"), (.str "w"), (.str "a")]) "include?" [(.var "b")]) (.send (.send (.var "rest") "delete" [(.str "+btx")]) "empty?" [])) .nil (.raiseC "ArgumentError" (.interp [(.str "invalid access mode "), (.var "m")]))) (.seq (.ite (.send (.arr [(.str ""), (.str "+"), (.str "b"), (.str "t"), (.str "+b"), (.str "b+"), (.str "+t"), (.str "t+")]) "include?" [(.var "rest")]) .nil (.send .nil "%oom:File.open with this mode" [])) (.seq (.assign "both" (.send (.var "rest") "include?" [(.str "+")])) (.arr [(.orOp (.opCall .eq (.var "b") (.str "r")) (.var "both")), (.orOp (.opCall .ne (.var "b") (.str "r")) (.var "both")), (.opCall .eq (.var "b") (.str "w")), (.opCall .eq (.var "b") (.str "a")), (.opCall .ne (.var "b") (.str "r")), (.send (.var "rest") "include?" [(.str "b")]), (.var "enc")]))))))))))

/-- `module Files__sr` の `def self.flags(m)` -/
def Files__sr.«self.flags» : MethodDef where
  name := "flags"
  params := ["m"]
  body := (.seq (.ite (.andOp (.send (.send (.var "m") "&" [(.send (.send (.send (.send (.int 3) "|" [(.int 64)]) "|" [(.int 512)]) "|" [(.int 1024)]) "~" [])]) "zero?" []) (.opCall .lt (.send (.var "m") "&" [(.int 3)]) (.int 3))) .nil (.send .nil "%oom:File.open with these flags" [])) (.arr [(.opCall .ne (.send (.var "m") "&" [(.int 3)]) (.int 1)), (.opCall .ne (.send (.var "m") "&" [(.int 3)]) (.int 0)), (.opCall .ne (.send (.var "m") "&" [(.int 512)]) (.int 0)), (.opCall .ne (.send (.var "m") "&" [(.int 1024)]) (.int 0)), (.opCall .ne (.send (.var "m") "&" [(.int 64)]) (.int 0)), (.bool false), .nil]))

/-- `module Files__sr` の `def self.binary?(enc)` -/
def Files__sr.«self.binary?» : MethodDef where
  name := "binary?"
  params := ["enc"]
  body := (.seq (.ite (.isA (.var "enc") "NilClass") (.ret (.bool false)) .nil) (.seq (.ite (.orOp (.isA (.var "enc") "String") (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Encoding")]) "===" [(.var "enc")])) .nil (.send .nil "%oom:an encoding of this kind" [])) (.seq (.assign "s" (.send (.interp [(.var "enc")]) "downcase" [])) (.seq (.ite (.orOp (.opCall .eq (.var "s") (.str "utf-8")) (.opCall .eq (.var "s") (.str "utf-8:utf-8"))) (.ret (.bool false)) .nil) (.seq (.ite (.send (.arr [(.str "binary"), (.str "ascii-8bit"), (.str "binary:utf-8"), (.str "ascii-8bit:utf-8")]) "include?" [(.var "s")]) .nil (.send .nil "%oom:reading a file in this encoding" [])) (.bool true))))))

/-- `module Files__sr` の `def self.open(x, m, enc, perm = nil)` -/
def Files__sr.«self.open» : MethodDef where
  name := "open"
  params := ["x", "m", "enc", "perm"]
  body := (.seq (.assign "k" (.call "Files__sr.key" [(.var "x")])) (.seq (.assign "fresh" (.andOp (.andOp (.isA (.var "m") "String") (.send (.var "m") "start_with?" [(.str "w")])) (.opCall .eq (.send (.send (.send (.var "m") "split" [(.str ":"), (.int 2)]) "[]" [(.int 0)]) "count" [(.str "x")]) (.int 1)))) (.seq (.ite (.var "fresh") (.assign "m" (.send (.var "m") "sub" [(.str "x"), (.str "")])) .nil) (.seq (.ite (.isA (.var "m") "Integer") (.seq (.assign "fresh" (.opCall .eq (.send (.var "m") "&" [(.int 192)]) (.int 192))) (.assign "m" (.send (.var "m") "&" [(.send (.send (.int 128) "|" [(.int 1052672)]) "~" [])]))) .nil) (.seq (.masgn [(.var "reads"), (.var "writes"), (.var "trunc"), (.var "appends"), (.var "create"), (.var "bin"), (.var "enc2")] [(.call "Files__sr.mode" [(.var "m")])]) (.seq (.assign "bin" (.orOp (.call "Files__sr.binary?" [(.orOp (.var "enc") (.var "enc2"))]) (.andOp (.andOp (.var "bin") (.isA (.var "enc") "NilClass")) (.isA (.var "enc2") "NilClass")))) (.seq (.ite (.isA (.var "perm") "NilClass") .nil (.assign "perm" (.call "Files__sr.perm" [(.var "perm")]))) (.seq (.assign "d" (.call "Files__sr.state_of" [(.var "k")])) (.seq (.assign "first" (.andOp (.andOp (.andOp (.opCall .eq (.var "d") (.sym "unknown")) (.var "trunc")) (.var "create")) (.notOp (.var "fresh")))) (.seq (.assign "d" (.ite (.var "first") .nil (.call "Files__sr.at" [(.var "x")]))) (.seq (.ite (.andOp (.var "fresh") (.var "d")) (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.isA (.var "d") "NilClass") (.call "Files__sr.unslashed" [(.var "x")]) .nil) (.seq (.ite (.opCall .eq (.var "d") (.sym "null")) (.seq (.assign "d" (.new "FileData__sr" [])) (.send (.var "d") "__sr_discard" [])) .nil) (.seq (.ite (.andOp (.isA (.var "d") "FileData__sr") (.notOp (.send (.var "d") "null" []))) (.send (.var "d") "__sr_meta_usable" [(.var "reads"), (.var "writes")]) .nil) (.seq (.ite (.andOp (.opCall .eq (.var "d") (.sym "dir")) (.var "writes")) (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.opCall .eq (.var "d") (.sym "dir")) (.seq (.assign "d" (.new "FileData__sr" [])) (.send (.var "d") "__sr_folder" [])) (.ite (.isA (.var "d") "NilClass") (.seq (.ite (.orOp (.notOp (.var "create")) (.isA (.call "Files__sr.state_of" [(.call "Files__sr.parent" [(.var "k")])]) "NilClass")) (.send .nil "%oom:a system call error" []) .nil) (.seq (.assign "d" (.new "FileData__sr" [])) (.seq (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]=" [(.var "k"), (.var "d")]) (.send (.var "d") "__sr_meta_made" [(.ite (.isA (.var "perm") "NilClass") (.int 438) (.var "perm"))])))) (.ite (.andOp (.var "trunc") (.notOp (.send (.var "d") "null" []))) (.seq (.ite (.send (.var "d") "writer" []) (.send .nil "%oom:emptying a file that has writes not yet flushed" []) .nil) (.send (.var "d") "resize" [(.int 0)])) .nil))) (.seq (.assign "f" (.new "File" [(.var "d"), (.call "Files__sr.text" [(.var "x")]), (.var "reads"), (.var "writes"), (.var "appends"), (.var "bin"), (.bool false)])) (.var "f"))))))))))))))))))
  defaults := [.nil]

/-- `module Files__sr` の `def self.remove_tree(k)` -/
def Files__sr.«self.remove_tree» : MethodDef where
  name := "remove_tree"
  params := ["k"]
  body := (.seq (.call "Files__sr.__sr_meta_closed" [(.str "")]) (.seq (.sendBlock (.send (.const "$__sr_files") "[]" [(.int 0)]) "each" [] ["f", "d"] ["f", "d"] (.ite (.andOp (.isA (.var "d") "FileData__sr") (.send (.var "f") "start_with?" [(.interp [(.var "k"), (.str "/")])])) (.send (.var "d") "__sr_meta_named" [(.int (-1))]) .nil)) (.sendBlock (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "keys" []) "each" [] ["f"] ["f"] (.ite (.orOp (.opCall .eq (.var "f") (.var "k")) (.send (.var "f") "start_with?" [(.interp [(.var "k"), (.str "/")])])) (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]=" [(.var "f"), .nil]) .nil))))

/-- `module Files__sr` の `def self.join(xs, depth)` -/
def Files__sr.«self.join» : MethodDef where
  name := "join"
  params := ["xs", "depth"]
  body := (.seq (.ite (.opCall .gt (.var "depth") (.int 100)) (.send .nil "%oom:File.join of a deeply nested Array" []) .nil) (.seq (.assign "out" .nil) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x", "s"] (.seq (.ite (.andOp (.isA (.var "x") "String") (.send (.var "x") "include?" [(.str "\x00")])) (.raiseC "ArgumentError" (.str "string contains null byte")) .nil) (.seq (.assign "s" (.ite (.isA (.var "x") "Array") (.call "Files__sr.join" [(.var "x"), (.binop .add (.var "depth") (.int 1))]) (.call "Files__sr.text" [(.var "x")]))) (.ite (.isA (.var "out") "NilClass") (.assign "out" (.send (.interp [(.var "s")]) "%str_new" [])) (.ite (.andOp (.send (.var "out") "end_with?" [(.str "/")]) (.send (.var "s") "start_with?" [(.str "/")])) (.seq (.whileLoop (.send (.var "out") "end_with?" [(.str "/")]) (.assign "out" (.send (.var "out") "[]" [(.int 0), (.binop .sub (.send (.var "out") "size" []) (.int 1))]))) (.assign "out" (.interp [(.var "out"), (.var "s")]))) (.assign "out" (.ite (.orOp (.send (.var "out") "end_with?" [(.str "/")]) (.send (.var "s") "start_with?" [(.str "/")])) (.interp [(.var "out"), (.var "s")]) (.interp [(.var "out"), (.str "/"), (.var "s")])))))))) (.orOp (.var "out") (.str "")))))

/-- `module Files__sr` の `def self.separator(sep, limit)` -/
def Files__sr.«self.separator» : MethodDef where
  name := "separator"
  params := ["sep", "limit"]
  body := (.seq (.ite (.andOp (.andOp (.isA (.var "sep") "Symbol") (.opCall .ne (.var "sep") (.sym "__sr_unset"))) (.opCall .eq (.var "limit") (.sym "__sr_unset"))) (.raiseC "TypeError" (.str "no implicit conversion of Symbol into Integer")) .nil) (.seq (.ite (.andOp (.isA (.var "sep") "Integer") (.opCall .ne (.var "limit") (.sym "__sr_unset"))) (.raiseC "TypeError" (.str "no implicit conversion of Integer into String")) .nil) (.ite (.andOp (.orOp (.orOp (.orOp (.opCall .eq (.var "sep") (.sym "__sr_unset")) (.isA (.var "sep") "NilClass")) (.isA (.var "sep") "String")) (.isA (.var "sep") "Integer")) (.orOp (.orOp (.opCall .eq (.var "limit") (.sym "__sr_unset")) (.isA (.var "limit") "NilClass")) (.isA (.var "limit") "Integer"))) .nil (.send .nil "%oom:a line separator or a limit of this kind" []))))

/-- `module Files__sr` の `def self.dir_key(x, at)` -/
def Files__sr.«self.dir_key» : MethodDef where
  name := "dir_key"
  params := ["x", "at"]
  body := (.seq (.assign "d" (.call "Files__sr.at" [(.var "x")])) (.seq (.ite (.isA (.var "d") "NilClass") (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.isA (.var "d") "FileData__sr") (.send .nil "%oom:a system call error" []) .nil) (.seq (.assign "k" (.call "Files__sr.key" [(.var "x")])) (.seq (.ite (.opCall .eq (.var "at") (.str "chdir_path")) (.ret (.var "k")) .nil) (.seq (.ite (.orOp (.opCall .ne (.var "d") (.sym "dir")) (.notOp (.send (.send (.const "$__sr_new_dirs") "[]" [(.int 0)]) "key?" [(.var "k")]))) (.send .nil "%oom:the files of a directory that the program did not make" []) .nil) (.var "k")))))))

/-- `module Files__sr` -/
def «Files__sr» : ClassDef where
  name := "Files__sr"
  members := []
  isModule := true
  smethods := [Files__sr.«self.draw», Files__sr.«self.first_umask», Files__sr.«self.perm», Files__sr.«self.__sr_meta_temp», Files__sr.«self.stat», Files__sr.«self.stat_of», Files__sr.«self.shown», Files__sr.«self.string», Files__sr.«self.text», Files__sr.«self.key», Files__sr.«self.up», Files__sr.«self.at», Files__sr.«self.unslashed», Files__sr.«self.slashed?», Files__sr.«self.__sr_meta_closed», Files__sr.«self.state_of», Files__sr.«self.parent», Files__sr.«self.__sr_failed», Files__sr.«self.mode», Files__sr.«self.flags», Files__sr.«self.binary?», Files__sr.«self.open», Files__sr.«self.remove_tree», Files__sr.«self.join», Files__sr.«self.separator», Files__sr.«self.dir_key»]

/-- `def save_key(path, key)` -/
def «save_key» : MethodDef where
  name := "save_key"
  params := ["path", "key"]
  body := (.seq (.call "File.__sr_write" [(.var "path"), (.var "key"), .nil, .nil, (.str "w"), (.int 384)]) (.send (.send (.call "File.stat" [(.var "path")]) "mode" []) "&" [(.int 63)]))

/-- `tests/programs/private_key_file.rb` のプログラム全体。`input` は、起動したときの外の入力（引数・標準入力・環境変数・時計を読んだ値の列）。 -/
def programWith (input : ProgramInput) : Program := [
  .expr (.seq (.constSet "$__sr_files" (.arr [.nil])) (.seq (.constSet "$__sr_new_dirs" (.arr [.nil])) (.seq (.constSet "$__sr_dirs" (.arr [.nil])) (.seq (.constSet "$__sr_cwd" (.arr [.nil])) (.seq (.constSet "$__sr_dir_meta" (.arr [.nil])) (.seq (.constSet "$__sr_umask" (.arr [.nil])) (.seq (.constSet "$__sr_first_umask" (.arr [.nil])) (.seq (.constSet "$__sr_error_texts" (.arr [.nil])) (.seq (.constSet "ARGV" (.arr (input.args.map .str))) (.seq (.constSet "$%clock" (.arr (input.clock.map fun (n : Nat) => .int n))) (.send (.const "$__sr_files") "[]=" [(.int 0), (.hash [.nil])]))))))))))),
  .expr (.send (.const "$__sr_new_dirs") "[]=" [(.int 0), (.hash [.nil])]),
  .expr (.send (.const "$__sr_dirs") "[]=" [(.int 0), (.int 0)]),
  .expr (.send (.const "$__sr_cwd") "[]=" [(.int 0), (.str ".")]),
  .expr (.send (.const "$__sr_dir_meta") "[]=" [(.int 0), (.hash [.nil])]),
  .expr (.send (.const "$__sr_umask") "[]=" [(.int 0), .nil]),
  .expr (.send (.const "$__sr_first_umask") "[]=" [(.int 0), .nil]),
  .expr (.send (.const "$__sr_error_texts") "[]=" [(.int 0), (.bool false)]),
  .classDef «FileData__sr»,
  .classDef «IO»,
  .classDef «File»,
  .classDef «File__sr_Stat»,
  .classDef «Dir»,
  .classDef «Files__sr»,
  .expr .nil,
  .defn «save_key»,
  .expr (.ite (.send (.const "ARGV") "empty?" []) (.puts [(.str "usage: private_key_file save")]) (.callBlock "Dir.mktmpdir" [] ["dir"] ["dir", "open_bits"] (.seq (.assign "open_bits" (.call "save_key" [(.call "File.join" [(.var "dir"), (.str "id")]), (.str "secret")])) (.puts [(.ite (.opCall .eq (.var "open_bits") (.int 0)) (.str "private") (.str "open to others"))]))))]

/-- `tests/programs/private_key_file.rb` を、引数も標準入力も環境変数もなしで、時計の列を渡さずに起動したときのプログラム全体。 -/
def program : Program := programWith {}

end SpinelSem.FromRuby.PrivateKeyFile

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.PrivateKeyFile.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def __sr_library()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_library_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_library».body = FileData__sr.«__sr_library» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_library», FileData__sr.«__sr_library», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def initialize()` を翻訳した Lean のコード。 -/
def FileData__sr.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@io" (← newObj call "StringIO" [← dispatch call (← strLit "") "%str_new" []])
  let _ ← ivarSet "@writer" .nil
  let _ ← ivarSet "@version" (← lit 0)
  let _ ← ivarSet "@null" (.bool false)
  ivarSet "@folder" (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«initialize_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«initialize».body = FileData__sr.«initialize» call := by
  simp only [PrivateKeyFile.FileData__sr.«initialize», FileData__sr.«initialize», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def __sr_meta_made(perm)` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_meta_made» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@perm" (← arrLit [← var "perm", ← dispatch call (← constM "$__sr_umask") "[]" [← lit 0]])
  let _ ← ivarSet "@times" (← arrLit [← arrLit [.nil], ← arrLit [.nil], ← arrLit [.nil], ← arrLit [.nil]])
  let _ ← ivarSet "@ino" (← arrLit [.nil])
  ivarSet "@names" (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_meta_made_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_meta_made».body = FileData__sr.«__sr_meta_made» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_meta_made», FileData__sr.«__sr_meta_made», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def __sr_meta_named(n)` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_meta_named» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← ivar "@names")).truthy then (do
      dispatch call .nil "%oom:the names of the program's own file" []
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@names" (← binop .add (← ivar "@names") (← var "n"))
  dispatch call (← selfVal) "__sr_meta_changed" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_meta_named_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_meta_named».body = FileData__sr.«__sr_meta_named» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_meta_named», FileData__sr.«__sr_meta_named», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def __sr_meta_written()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_meta_written» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@null").truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  ivarSet "@times" (← arrLit [← arrLit [.nil], ← dispatch call (← ivar "@times") "[]" [← lit 1], ← arrLit [.nil], ← dispatch call (← ivar "@times") "[]" [← lit 3]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_meta_written_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_meta_written».body = FileData__sr.«__sr_meta_written» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_meta_written», FileData__sr.«__sr_meta_written», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def __sr_meta_changed()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_meta_changed» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@null").truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  ivarSet "@times" (← arrLit [← dispatch call (← ivar "@times") "[]" [← lit 0], ← dispatch call (← ivar "@times") "[]" [← lit 1], ← arrLit [.nil], ← dispatch call (← ivar "@times") "[]" [← lit 3]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_meta_changed_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_meta_changed».body = FileData__sr.«__sr_meta_changed» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_meta_changed», FileData__sr.«__sr_meta_changed», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def __sr_meta_read()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_meta_read» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@null").truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  ivarSet "@times" (← arrLit [← dispatch call (← ivar "@times") "[]" [← lit 0], ← arrLit [.nil], ← dispatch call (← ivar "@times") "[]" [← lit 2], ← dispatch call (← ivar "@times") "[]" [← lit 3]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_meta_read_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_meta_read».body = FileData__sr.«__sr_meta_read» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_meta_read», FileData__sr.«__sr_meta_read», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def __sr_meta_usable(reads, writes)` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_meta_usable» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← ivar "@perm")).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "n" (← (if (← isAM "NilClass" (← dispatch call (← ivar "@perm") "[]" [← lit 1])).truthy then (do dispatch call (← ivar "@perm") "[]" [← lit 0]) else (do dispatch call (← dispatch call (← ivar "@perm") "[]" [← lit 0]) "&" [← dispatch call (← dispatch call (← ivar "@perm") "[]" [← lit 1]) "~" []])))
  if (← orM (do andM (do var "reads") (do dispatch call (← dispatch call (← var "n") "&" [← lit 256]) "zero?" [])) (do andM (do var "writes") (do dispatch call (← dispatch call (← var "n") "&" [← lit 128]) "zero?" []))).truthy then
    dispatch call .nil "%oom:opening a file without the permission" []
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_meta_usable_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_meta_usable».body = FileData__sr.«__sr_meta_usable» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_meta_usable», FileData__sr.«__sr_meta_usable», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def __sr_stat()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_stat» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@writer").truthy then (do
      dispatch call .nil "%oom:the attributes of a file that has writes not yet flushed" []
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do ivar "@null") (do ivar "@folder")).truthy then (do
      dispatch call .nil "%oom:the attributes of a device or a directory by its handle" []
    ) else (do
      pure .nil
    )
  newObj call "File__sr_Stat" [← dispatch call (← ivar "@io") "size" [], ← ivar "@perm", ← ivar "@times", ← ivar "@ino", ← ivar "@names"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_stat_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_stat».body = FileData__sr.«__sr_stat» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_stat», FileData__sr.«__sr_stat», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def null()` を翻訳した Lean のコード。 -/
def FileData__sr.«null» (call : Callee) : RubyM Value := do
  ivar "@null"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«null_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«null».body = FileData__sr.«null» call := by
  simp only [PrivateKeyFile.FileData__sr.«null», FileData__sr.«null», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def __sr_discard()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_discard» (call : Callee) : RubyM Value := do
  ivarSet "@null" (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_discard_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_discard».body = FileData__sr.«__sr_discard» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_discard», FileData__sr.«__sr_discard», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def io()` を翻訳した Lean のコード。 -/
def FileData__sr.«io» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@folder").truthy then (do
      dispatch call .nil "%oom:reading a directory as a file in this way" []
    ) else (do
      pure .nil
    )
  ivar "@io"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«io_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«io».body = FileData__sr.«io» call := by
  simp only [PrivateKeyFile.FileData__sr.«io», FileData__sr.«io», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def __sr_folder()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_folder» (call : Callee) : RubyM Value := do
  ivarSet "@folder" (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_folder_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«__sr_folder».body = FileData__sr.«__sr_folder» call := by
  simp only [PrivateKeyFile.FileData__sr.«__sr_folder», FileData__sr.«__sr_folder», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def folder()` を翻訳した Lean のコード。 -/
def FileData__sr.«folder» (call : Callee) : RubyM Value := do
  ivar "@folder"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«folder_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«folder».body = FileData__sr.«folder» call := by
  simp only [PrivateKeyFile.FileData__sr.«folder», FileData__sr.«folder», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def resize(n)` を翻訳した Lean のコード。 -/
def FileData__sr.«resize» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "__sr_meta_written" []
  if (← binopM call .gt (← var "n") (← dispatch call (← ivar "@io") "size" [])).truthy then
    let _ ← dispatch call (← ivar "@io") "seek" [← dispatch call (← ivar "@io") "size" []]
    dispatch call (← ivar "@io") "write" [← binop .mul (← strLit "\x00") (← binop .sub (← var "n") (← dispatch call (← ivar "@io") "size" []))]
  else
    if (← binopM call .lt (← var "n") (← dispatch call (← ivar "@io") "size" [])).truthy then
      let _ ← dispatch call (← ivar "@io") "truncate" [← var "n"]
      dispatch call (← selfVal) "changed" []
    else
      pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«resize_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«resize».body = FileData__sr.«resize» call := by
  simp only [PrivateKeyFile.FileData__sr.«resize», FileData__sr.«resize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def writer()` を翻訳した Lean のコード。 -/
def FileData__sr.«writer» (call : Callee) : RubyM Value := do
  ivar "@writer"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«writer_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«writer».body = FileData__sr.«writer» call := by
  simp only [PrivateKeyFile.FileData__sr.«writer», FileData__sr.«writer», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def hold(h)` を翻訳した Lean のコード。 -/
def FileData__sr.«hold» (call : Callee) : RubyM Value := do
  ivarSet "@writer" (← var "h")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«hold_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«hold».body = FileData__sr.«hold» call := by
  simp only [PrivateKeyFile.FileData__sr.«hold», FileData__sr.«hold», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def version()` を翻訳した Lean のコード。 -/
def FileData__sr.«version» (call : Callee) : RubyM Value := do
  ivar "@version"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«version_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«version».body = FileData__sr.«version» call := by
  simp only [PrivateKeyFile.FileData__sr.«version», FileData__sr.«version», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def changed()` を翻訳した Lean のコード。 -/
def FileData__sr.«changed» (call : Callee) : RubyM Value := do
  ivarSet "@version" (← binop .add (← ivar "@version") (← lit 1))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«changed_eq» (call : Callee) : denote call PrivateKeyFile.FileData__sr.«changed».body = FileData__sr.«changed» call := by
  simp only [PrivateKeyFile.FileData__sr.«changed», FileData__sr.«changed», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_library()` を翻訳した Lean のコード。 -/
def IO.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_library_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_library».body = IO.«__sr_library» call := by
  simp only [PrivateKeyFile.IO.«__sr_library», IO.«__sr_library», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def initialize(data, path, reads, writes, appends, binary, pipe)` を翻訳した Lean のコード。 -/
def IO.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@data" (← var "data")
  let _ ← ivarSet "@path" (← (if (← isAM "String" (← var "path")).truthy then (do interp [← var "path"]) else (do var "path")))
  let _ ← ivarSet "@reads" (← var "reads")
  let _ ← ivarSet "@writes" (← var "writes")
  let _ ← ivarSet "@appends" (← var "appends")
  let _ ← ivarSet "@binary" (← var "binary")
  let _ ← ivarSet "@pipe" (← var "pipe")
  let _ ← ivarSet "@pos" (← lit 0)
  let _ ← ivarSet "@ahead" (← lit 0)
  let _ ← ivarSet "@version" (← lit 0)
  let _ ← ivarSet "@lineno" (← lit 0)
  let _ ← ivarSet "@sync" (← andM (do var "pipe") (do var "writes"))
  let _ ← ivarSet "@closed" (.bool false)
  ivarSet "@peer" .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«initialize_eq» (call : Callee) : denote call PrivateKeyFile.IO.«initialize».body = IO.«initialize» call := by
  simp only [PrivateKeyFile.IO.«initialize», IO.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_path()` を翻訳した Lean のコード。 -/
def IO.«__sr_path» (call : Callee) : RubyM Value := do
  ivar "@path"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_path_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_path».body = IO.«__sr_path» call := by
  simp only [PrivateKeyFile.IO.«__sr_path», IO.«__sr_path», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_taken()` を翻訳した Lean のコード。 -/
def IO.«__sr_taken» (call : Callee) : RubyM Value := do
  if (← binopM call .gt (← ivar "@ahead") (← ivar "@pos")).truthy then
    ivar "@ahead"
  else
    ivar "@pos"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_taken_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_taken».body = IO.«__sr_taken» call := by
  simp only [PrivateKeyFile.IO.«__sr_taken», IO.«__sr_taken», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_open()` を翻訳した Lean のコード。 -/
def IO.«__sr_open» (call : Callee) : RubyM Value := do
  if (← ivar "@closed").truthy then
    raiseCM "IOError" (← strLit "closed stream")
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_open_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_open».body = IO.«__sr_open» call := by
  simp only [PrivateKeyFile.IO.«__sr_open», IO.«__sr_open», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_reading()` を翻訳した Lean のコード。 -/
def IO.«__sr_reading» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@closed").truthy then (do
      raiseCM "IOError" (← strLit "closed stream")
    ) else (do
      pure .nil
    )
  let _ ← if (← ivar "@reads").truthy then (do
      pure .nil
    ) else (do
      raiseCM "IOError" (← strLit "not opened for reading")
    )
  let _ ← dispatch call (← selfVal) "__sr_settle" []
  let _ ← if (← dispatch call (← ivar "@data") "writer" []).truthy then (do
      dispatch call .nil "%oom:reading a file that has writes not yet flushed by another handle" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .gt (← ivar "@ahead") (← ivar "@pos")) (do binopM call .ne (← ivar "@version") (← dispatch call (← ivar "@data") "version" []))).truthy then (do
      dispatch call .nil "%oom:reading a file that was changed after a part of it was read ahead" []
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← dispatch call (← ivar "@data") "io" []) "seek" [← ivar "@pos"]
  let _ ← if (← ivar "@pipe").truthy then (do
      pure .nil
    ) else (do
      dispatch call (← ivar "@data") "__sr_meta_read" []
    )
  dispatch call (← ivar "@data") "io" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_reading_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_reading».body = IO.«__sr_reading» call := by
  simp only [PrivateKeyFile.IO.«__sr_reading», IO.«__sr_reading», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_settle()` を翻訳した Lean のコード。 -/
def IO.«__sr_settle» (call : Callee) : RubyM Value := do
  if (← dispatch call .nil "%conv" [← strLit "%same", ← dispatch call (← ivar "@data") "writer" [], ← selfVal]).truthy then
    dispatch call (← ivar "@data") "hold" [.nil]
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_settle_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_settle».body = IO.«__sr_settle» call := by
  simp only [PrivateKeyFile.IO.«__sr_settle», IO.«__sr_settle», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_fill(to)` を翻訳した Lean のコード。 -/
def IO.«__sr_fill» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .le (← ivar "@ahead") (← ivar "@pos")).truthy then (do
      ivarSet "@version" (← dispatch call (← ivar "@data") "version" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .lt (← ivar "@ahead") (← ivar "@pos")).truthy then (do
      ivarSet "@ahead" (← ivar "@pos")
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_await" [← var "to", ← orM (do binopM call .lt (← ivar "@ahead") (← var "to")) (do binopM call .eq (← ivar "@ahead") (← ivar "@pos"))]
  let _ ← assign "n" (← dispatch call (← dispatch call (← ivar "@data") "io" []) "size" [])
  whileM (do orM (do binopM call .lt (← ivar "@ahead") (← var "to")) (do andM (do binopM call .eq (← ivar "@ahead") (← ivar "@pos")) (do binopM call .lt (← ivar "@ahead") (← var "n")))) (do
    ivarSet "@ahead" (← (if (← binopM call .gt (← binop .add (← ivar "@ahead") (← lit 8192)) (← var "n")).truthy then (do var "n") else (do binop .add (← ivar "@ahead") (← lit 8192))))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_fill_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_fill».body = IO.«__sr_fill» call := by
  simp only [PrivateKeyFile.IO.«__sr_fill», IO.«__sr_fill», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_await(to, more)` を翻訳した Lean のコード。 -/
def IO.«__sr_await» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_await_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_await».body = IO.«__sr_await» call := by
  simp only [PrivateKeyFile.IO.«__sr_await», IO.«__sr_await», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_as_text(s)` を翻訳した Lean のコード。 -/
def IO.«__sr_as_text» (call : Callee) : RubyM Value := do
  if (← andM (do ivar "@binary") (do var "s")).truthy then
    dispatch call (← var "s") "b" []
  else
    var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_as_text_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_as_text».body = IO.«__sr_as_text» call := by
  simp only [PrivateKeyFile.IO.«__sr_as_text», IO.«__sr_as_text», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_writing()` を翻訳した Lean のコード。 -/
def IO.«__sr_writing» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@closed").truthy then (do
      raiseCM "IOError" (← strLit "closed stream")
    ) else (do
      pure .nil
    )
  let _ ← if (← ivar "@writes").truthy then (do
      pure .nil
    ) else (do
      raiseCM "IOError" (← strLit "not opened for writing")
    )
  let _ ← if (← andM (do ivar "@pipe") (do dispatch call (← ivar "@peer") "closed?" [])).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do dispatch call (← ivar "@data") "writer" []) (do notM (← dispatch call .nil "%conv" [← strLit "%same", ← dispatch call (← ivar "@data") "writer" [], ← selfVal]))).truthy then (do
      dispatch call .nil "%oom:two handles that write to one file" []
    ) else (do
      pure .nil
    )
  ivarSet "@ahead" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_writing_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_writing».body = IO.«__sr_writing» call := by
  simp only [PrivateKeyFile.IO.«__sr_writing», IO.«__sr_writing», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_put(s)` を翻訳した Lean のコード。 -/
def IO.«__sr_put» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do dispatch call (← ivar "@data") "null" []) (do dispatch call (← var "s") "empty?" [])).truthy then (do
      returnM (← dispatch call (← var "s") "bytesize" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← ivar "@pipe").truthy then (do
      pure .nil
    ) else (do
      dispatch call (← ivar "@data") "__sr_meta_written" []
    )
  let _ ← assign "io" (← dispatch call (← ivar "@data") "io" [])
  let _ ← assign "at" (← (if (← orM (do ivar "@appends") (do ivar "@pipe")).truthy then (do dispatch call (← var "io") "size" []) else (do ivar "@pos")))
  let _ ← if (← binopM call .lt (← var "at") (← dispatch call (← var "io") "size" [])).truthy then (do
      dispatch call (← ivar "@data") "changed" []
    ) else (do
      if (← binopM call .gt (← var "at") (← dispatch call (← var "io") "size" [])).truthy then
        let _ ← dispatch call (← var "io") "seek" [← dispatch call (← var "io") "size" []]
        dispatch call (← var "io") "write" [← binop .mul (← strLit "\x00") (← binop .sub (← var "at") (← dispatch call (← var "io") "size" []))]
      else
        pure .nil
    )
  let _ ← dispatch call (← var "io") "seek" [← var "at"]
  let _ ← assign "n" (← dispatch call (← var "io") "write" [← var "s"])
  let _ ← ivarSet "@pos" (← dispatch call (← var "io") "pos" [])
  let _ ← if (← andM (do ivar "@pipe") (do binopM call .gt (← binop .sub (← dispatch call (← var "io") "size" []) (← dispatch call (← ivar "@peer") "__sr_taken" [])) (← lit 32768))).truthy then (do
      dispatch call .nil "%oom:writing so much to a pipe that the program may stop" []
    ) else (do
      pure .nil
    )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_put_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_put».body = IO.«__sr_put» call := by
  simp only [PrivateKeyFile.IO.«__sr_put», IO.«__sr_put», denote_unfold] <;> rfl

/-- `class IO` の `def write(*xs)` を翻訳した Lean のコード。 -/
def IO.«write» (call : Callee) : RubyM Value := do
  let _ ← assign "xs" (← sendBlock call (← var "xs") "map" [] (blockM ["x"] ["x"] (do
    call "Files__sr.string" [← var "x"]
  )))
  let _ ← if (← andM (do binopM call .eq (← dispatch call (← var "xs") "size" []) (← lit 1)) (do dispatch call (← dispatch call (← var "xs") "[]" [← lit 0]) "empty?" [])).truthy then (do
      returnM (← lit 0)
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_writing" []
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x"] (do
    assign "n" (← binop .add (← var "n") (← dispatch call (← selfVal) "__sr_put" [← var "x"]))
  ))
  let _ ← if (← orM (do ivar "@sync") (do ivar "@pipe")).truthy then (do
      pure .nil
    ) else (do
      dispatch call (← ivar "@data") "hold" [← selfVal]
    )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«write_eq» (call : Callee) : denote call PrivateKeyFile.IO.«write».body = IO.«write» call := by
  simp only [PrivateKeyFile.IO.«write», IO.«write», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_keeps()` を翻訳した Lean のコード。 -/
def IO.«__sr_keeps» (call : Callee) : RubyM Value := do
  if (← andM (do ivar "@pipe") (do binopM call .gt (← ivar "@ahead") (← ivar "@pos"))).truthy then
    dispatch call .nil "%oom:moving in a pipe after a part of it was read ahead" []
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_keeps_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_keeps».body = IO.«__sr_keeps» call := by
  simp only [PrivateKeyFile.IO.«__sr_keeps», IO.«__sr_keeps», denote_unfold] <;> rfl

/-- `class IO` の `def close()` を翻訳した Lean のコード。 -/
def IO.«close» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@closed").truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_settle" []
  let _ ← ivarSet "@closed" (.bool true)
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«close_eq» (call : Callee) : denote call PrivateKeyFile.IO.«close».body = IO.«close» call := by
  simp only [PrivateKeyFile.IO.«close», IO.«close», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def closed?()` を翻訳した Lean のコード。 -/
def IO.«closed?» (call : Callee) : RubyM Value := do
  ivar "@closed"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«closed?_eq» (call : Callee) : denote call PrivateKeyFile.IO.«closed?».body = IO.«closed?» call := by
  simp only [PrivateKeyFile.IO.«closed?», IO.«closed?», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_separated(sep)` を翻訳した Lean のコード。 -/
def IO.«__sr_separated» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do notM (← isAM "String" (← var "sep"))) (do dispatch call (← var "sep") "ascii_only?" [])).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_open" []
  let _ ← assign "bytes" (← binopM call .eq (← dispatch call (← var "sep") "encoding" []) (← dispatch call .nil "%conv" [← strLit "%encoding", ← strLit "ASCII-8BIT"]))
  if (← binopM call .ne (← (if (← ivar "@binary").truthy then (do pure (.bool true)) else (do pure (.bool false)))) (← var "bytes")).truthy then
    raiseCM "ArgumentError" (← interp [← strLit "encoding mismatch: ", ← (if (← ivar "@binary").truthy then (do strLit "ASCII-8BIT") else (do strLit "UTF-8")), ← strLit " IO with ", ← (if (← var "bytes").truthy then (do strLit "ASCII-8BIT") else (do strLit "UTF-8")), ← strLit " RS"])
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_separated_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_separated».body = IO.«__sr_separated» call := by
  simp only [PrivateKeyFile.IO.«__sr_separated», IO.«__sr_separated», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_line(sep, limit)` を翻訳した Lean のコード。 -/
def IO.«__sr_line» (call : Callee) : RubyM Value := do
  let _ ← call "Files__sr.separator" [← var "sep", ← var "limit"]
  let _ ← dispatch call (← selfVal) "__sr_separated" [← var "sep"]
  let _ ← assign "io" (← dispatch call (← selfVal) "__sr_reading" [])
  let _ ← if (← orM (do binopM call .eq (← var "sep") (← lit 0)) (do binopM call .eq (← var "limit") (← lit 0))).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_as_text" [← dispatch call (← strLit "") "%str_new" []])
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← (if (← binopM call .eq (← var "sep") (← strLit "")).truthy then (do dispatch call (← selfVal) "__sr_paragraph" [← var "io", ← var "limit"]) else (do (if (← ivar "@binary").truthy then (do dispatch call (← selfVal) "__sr_bytes_line" [← var "io", ← var "sep", ← var "limit"]) else (do (if (← binopM call .eq (← var "sep") (← symLit "__sr_unset")).truthy then (do dispatch call (← var "io") "gets" []) else (do (if (← binopM call .eq (← var "limit") (← symLit "__sr_unset")).truthy then (do dispatch call (← var "io") "gets" [← var "sep"]) else (do dispatch call (← var "io") "gets" [← var "sep", ← var "limit"])))))))))
  let _ ← assign "to" (← dispatch call (← var "io") "pos" [])
  let _ ← if (← andM (do andM (do andM (do ivar "@pipe") (do notM (← dispatch call (← ivar "@peer") "closed?" []))) (do binopM call .eq (← var "to") (← dispatch call (← var "io") "size" []))) (do orM (do isAM "NilClass" (← var "s")) (do notM (← andM (do binopM call .eq (← var "sep") (← symLit "__sr_unset")) (do dispatch call (← var "s") "end_with?" [← strLit "\n"]))))).truthy then (do
      dispatch call .nil "%oom:reading a line that a pipe has not finished" []
    ) else (do
      pure .nil
    )
  let _ ← if (← var "s").truthy then (do
      let _ ← dispatch call (← selfVal) "__sr_fill" [← var "to"]
      if (← dispatch call (← selfVal) "__sr_whole_line?" [← var "s", ← var "sep", ← var "limit"]).truthy then
        ivarSet "@lineno" (← binop .add (← ivar "@lineno") (← lit 1))
      else
        pure .nil
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@pos" (← var "to")
  dispatch call (← selfVal) "__sr_as_text" [← var "s"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_line_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_line».body = IO.«__sr_line» call := by
  simp only [PrivateKeyFile.IO.«__sr_line», IO.«__sr_line», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_paragraph(io, limit)` を翻訳した Lean のコード。 -/
def IO.«__sr_paragraph» (call : Callee) : RubyM Value := do
  let _ ← assign "s" .nil
  let _ ← whileM (do assign "x" (← dispatch call (← var "io") "gets" [])) (do
    let _ ← if (← andM (do isAM "NilClass" (← var "s")) (do binopM call .eq (← var "x") (← strLit "\n"))).truthy then (do
        pure .nil
      ) else (do
        assign "s" (← (if (← isAM "NilClass" (← var "s")).truthy then (do var "x") else (do interp [← var "s", ← var "x"])))
      )
    if (← andM (do notM (← isAM "NilClass" (← var "s"))) (do dispatch call (← var "s") "end_with?" [← strLit "\n\n"])).truthy then
      breakM .nil
    else
      pure .nil
  )
  let _ ← if (← andM (do andM (do andM (do isAM "Integer" (← var "limit")) (do notM (← dispatch call (← var "limit") "negative?" []))) (do notM (← isAM "NilClass" (← var "s")))) (do binopM call .ge (← dispatch call (← var "s") "bytesize" []) (← var "limit"))).truthy then (do
      dispatch call .nil "%oom:a limit of a paragraph" []
    ) else (do
      pure .nil
    )
  let _ ← assign "at" (← dispatch call (← var "io") "pos" [])
  let _ ← whileM (do binopM call .eq (← dispatch call (← var "io") "getbyte" []) (← lit 10)) (do
    assign "at" (← dispatch call (← var "io") "pos" [])
  )
  let _ ← dispatch call (← var "io") "seek" [← var "at"]
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_paragraph_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_paragraph».body = IO.«__sr_paragraph» call := by
  simp only [PrivateKeyFile.IO.«__sr_paragraph», IO.«__sr_paragraph», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_bytes_line(io, sep, limit)` を翻訳した Lean のコード。 -/
def IO.«__sr_bytes_line» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← (if (← isAM "Integer" (← var "sep")).truthy then (do var "sep") else (do var "limit")))
  let _ ← assign "s" (← (if (← orM (do binopM call .eq (← var "sep") (← symLit "__sr_unset")) (do isAM "Integer" (← var "sep"))).truthy then (do dispatch call (← var "io") "gets" []) else (do dispatch call (← var "io") "gets" [← var "sep"])))
  let _ ← if (← orM (do orM (do orM (do isAM "NilClass" (← var "s")) (do notM (← isAM "Integer" (← var "n")))) (do dispatch call (← var "n") "negative?" [])) (do binopM call .le (← dispatch call (← var "s") "bytesize" []) (← var "n"))).truthy then (do
      returnM (← var "s")
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← var "io") "seek" [← ivar "@pos"]
  dispatch call (← var "io") "read" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_bytes_line_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_bytes_line».body = IO.«__sr_bytes_line» call := by
  simp only [PrivateKeyFile.IO.«__sr_bytes_line», IO.«__sr_bytes_line», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_whole_line?(s, sep, limit)` を翻訳した Lean のコード。 -/
def IO.«__sr_whole_line?» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← (if (← isAM "Integer" (← var "sep")).truthy then (do var "sep") else (do var "limit")))
  let _ ← if (← orM (do orM (do orM (do binopM call .eq (← var "n") (← symLit "__sr_unset")) (do isAM "NilClass" (← var "n"))) (do binopM call .lt (← var "n") (← lit 0))) (do binopM call .lt (← dispatch call (← var "s") "bytesize" []) (← var "n"))).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "sep")).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  dispatch call (← var "s") "end_with?" [← (if (← orM (do isAM "Integer" (← var "sep")) (do binopM call .eq (← var "sep") (← symLit "__sr_unset"))).truthy then (do strLit "\n") else (do (if (← binopM call .eq (← var "sep") (← strLit "")).truthy then (do strLit "\n\n") else (do var "sep"))))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_whole_line?_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_whole_line?».body = IO.«__sr_whole_line?» call := by
  simp only [PrivateKeyFile.IO.«__sr_whole_line?», IO.«__sr_whole_line?», denote_unfold] <;> rfl

/-- `class IO` の `def each()` を翻訳した Lean のコード。 -/
def IO.«each» (call : Callee) : RubyM Value := do
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:IO#each without a block" []
    )
  let _ ← dispatch call (← selfVal) "__sr_reading" []
  let _ ← whileM (do assign "s" (← dispatch call (← selfVal) "__sr_line" [← symLit "__sr_unset", ← symLit "__sr_unset"])) (do
    yieldM [← var "s"]
  )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«each_eq» (call : Callee) : denote call PrivateKeyFile.IO.«each».body = IO.«each» call := by
  simp only [PrivateKeyFile.IO.«each», IO.«each», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_seekable()` を翻訳した Lean のコード。 -/
def IO.«__sr_seekable» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "__sr_open" []
  let _ ← dispatch call (← selfVal) "__sr_keeps" []
  let _ ← if (← ivar "@pipe").truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← ivar "@data") "folder" []).truthy then (do
      dispatch call .nil "%oom:the position in a directory" []
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_settle" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_seekable_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_seekable».body = IO.«__sr_seekable» call := by
  simp only [PrivateKeyFile.IO.«__sr_seekable», IO.«__sr_seekable», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_move(n)` を翻訳した Lean のコード。 -/
def IO.«__sr_move» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@pos" (← var "n")
  ivarSet "@ahead" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_move_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_move».body = IO.«__sr_move» call := by
  simp only [PrivateKeyFile.IO.«__sr_move», IO.«__sr_move», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_pos(n)` を翻訳した Lean のコード。 -/
def IO.«__sr_pos» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "n")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion from nil to integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "n")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of String into Integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Integer" (← var "n")) (do binopM call .lt (← dispatch call (← var "n") "abs" []) (← lit 4611686018427387904))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:a position of this kind" []
    )
  let _ ← dispatch call (← selfVal) "__sr_seekable" []
  let _ ← if (← dispatch call (← var "n") "negative?" []).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  dispatch call (← selfVal) "__sr_move" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_pos_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_pos».body = IO.«__sr_pos» call := by
  simp only [PrivateKeyFile.IO.«__sr_pos», IO.«__sr_pos», denote_unfold] <;> rfl

/-- `class IO` の `def stat()` を翻訳した Lean のコード。 -/
def IO.«stat» (call : Callee) : RubyM Value := do
  dispatch call (← selfVal) "__sr_now" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«stat_eq» (call : Callee) : denote call PrivateKeyFile.IO.«stat».body = IO.«stat» call := by
  simp only [PrivateKeyFile.IO.«stat», IO.«stat», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_now()` を翻訳した Lean のコード。 -/
def IO.«__sr_now» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "__sr_open" []
  let _ ← if (← ivar "@pipe").truthy then (do
      dispatch call .nil "%oom:the attributes of a pipe" []
    ) else (do
      pure .nil
    )
  dispatch call (← ivar "@data") "__sr_stat" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_now_eq» (call : Callee) : denote call PrivateKeyFile.IO.«__sr_now».body = IO.«__sr_now» call := by
  simp only [PrivateKeyFile.IO.«__sr_now», IO.«__sr_now», denote_unfold] <;> rfl

/-- `class IO` の `def inspect()` を翻訳した Lean のコード。 -/
def IO.«inspect» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@pipe").truthy then (do
      pure .nil
    ) else (do
      returnM (← (if (← ivar "@closed").truthy then (do interp [← strLit "#<File:", ← call "Files__sr.shown" [← ivar "@path"], ← strLit " (closed)>"]) else (do interp [← strLit "#<File:", ← call "Files__sr.shown" [← ivar "@path"], ← strLit ">"])))
    )
  let _ ← if (← ivar "@closed").truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:the file descriptor of a pipe" []
    )
  strLit "#<IO:(closed)>"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«inspect_eq» (call : Callee) : denote call PrivateKeyFile.IO.«inspect».body = IO.«inspect» call := by
  simp only [PrivateKeyFile.IO.«inspect», IO.«inspect», denote_unfold] <;> rfl

/-- `class IO` の `def mode(*xs)` を翻訳した Lean のコード。 -/
def IO.«mode» (call : Callee) : RubyM Value := do
  raiseCM "NoMethodError" (← interp [← strLit "undefined method 'mode' for an instance of ", ← dispatch call (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← selfVal]) "to_s" []) "gsub" [← strLit "__sr_", ← strLit "::"]])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«mode_eq» (call : Callee) : denote call PrivateKeyFile.IO.«mode».body = IO.«mode» call := by
  simp only [PrivateKeyFile.IO.«mode», IO.«mode», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class File` の `def __sr_library()` を翻訳した Lean のコード。 -/
def File.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«__sr_library_eq» (call : Callee) : denote call PrivateKeyFile.File.«__sr_library».body = File.«__sr_library» call := by
  simp only [PrivateKeyFile.File.«__sr_library», File.«__sr_library», denote_unfold] <;> rfl

/-- `class File` の `def self.write(path, x, at = nil)` を翻訳した Lean のコード。 -/
def File.«self.write» (call : Callee) : RubyM Value := do
  call "File.__sr_write" [← var "path", ← var "x", ← var "at", .nil, ← strLit "w"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«self.write_eq» (call : Callee) : denote call PrivateKeyFile.File.«self.write».body = File.«self.write» call := by
  simp only [PrivateKeyFile.File.«self.write», File.«self.write», denote_unfold] <;> rfl

/-- `class File` の `def self.__sr_write(path, x, at, encoding, mode, perm = nil)` を翻訳した Lean のコード。 -/
def File.«self.__sr_write» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "NilClass" (← var "at")) (do andM (do andM (do isAM "Integer" (← var "at")) (do notM (← dispatch call (← var "at") "negative?" []))) (do binopM call .eq (← var "mode") (← strLit "w")))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:writing to a place of this kind" []
    )
  let _ ← assign "f" (← call "Files__sr.open" [← var "path", ← (if (← isAM "NilClass" (← var "at")).truthy then (do var "mode") else (do lit 65)), ← var "encoding", ← var "perm"])
  let _ ← if (← var "at").truthy then (do
      dispatch call (← var "f") "__sr_pos" [← var "at"]
    ) else (do
      pure .nil
    )
  let _ ← assign "n" (← dispatch call (← var "f") "write" [← var "x"])
  let _ ← dispatch call (← var "f") "close" []
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«self.__sr_write_eq» (call : Callee) : denote call PrivateKeyFile.File.«self.__sr_write».body = File.«self.__sr_write» call := by
  simp only [PrivateKeyFile.File.«self.__sr_write», File.«self.__sr_write», denote_unfold] <;> rfl

/-- `class File` の `def self.stat(path)` を翻訳した Lean のコード。 -/
def File.«self.stat» (call : Callee) : RubyM Value := do
  call "Files__sr.stat" [← call "Files__sr.text" [← var "path"], ← strLit "rb_file_s_stat"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«self.stat_eq» (call : Callee) : denote call PrivateKeyFile.File.«self.stat».body = File.«self.stat» call := by
  simp only [PrivateKeyFile.File.«self.stat», File.«self.stat», denote_unfold] <;> rfl

/-- `class File` の `def self.join(*xs)` を翻訳した Lean のコード。 -/
def File.«self.join» (call : Callee) : RubyM Value := do
  call "Files__sr.join" [← var "xs", ← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«self.join_eq» (call : Callee) : denote call PrivateKeyFile.File.«self.join».body = File.«self.join» call := by
  simp only [PrivateKeyFile.File.«self.join», File.«self.join», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class File__sr_Stat` の `def __sr_library()` を翻訳した Lean のコード。 -/
def File__sr_Stat.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File__sr_Stat.«__sr_library_eq» (call : Callee) : denote call PrivateKeyFile.File__sr_Stat.«__sr_library».body = File__sr_Stat.«__sr_library» call := by
  simp only [PrivateKeyFile.File__sr_Stat.«__sr_library», File__sr_Stat.«__sr_library», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class File__sr_Stat` の `def initialize(size, perm, times, ino, names)` を翻訳した Lean のコード。 -/
def File__sr_Stat.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@size" (← var "size")
  let _ ← ivarSet "@perm" (← var "perm")
  let _ ← ivarSet "@times" (← var "times")
  let _ ← ivarSet "@ino" (← var "ino")
  let _ ← ivarSet "@dev" (← arrLit [.nil])
  let _ ← ivarSet "@uid" (← arrLit [.nil])
  let _ ← ivarSet "@gid" (← arrLit [.nil])
  let _ ← ivarSet "@blksize" (← arrLit [.nil])
  let _ ← ivarSet "@blocks" (← arrLit [.nil])
  let _ ← ivarSet "@nlink" (← arrLit [← var "names"])
  ivarSet "@link" (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File__sr_Stat.«initialize_eq» (call : Callee) : denote call PrivateKeyFile.File__sr_Stat.«initialize».body = File__sr_Stat.«initialize» call := by
  simp only [PrivateKeyFile.File__sr_Stat.«initialize», File__sr_Stat.«initialize», denote_unfold] <;> rfl

/-- `class File__sr_Stat` の `def __sr_bits()` を翻訳した Lean のコード。 -/
def File__sr_Stat.«__sr_bits» (call : Callee) : RubyM Value := do
  let _ ← assign "first" (← call "Files__sr.first_umask" [])
  let _ ← if (← isAM "NilClass" (← ivar "@perm")).truthy then (do
      dispatch call .nil "%oom:the mode of a directory that the program did not make" []
    ) else (do
      pure .nil
    )
  let _ ← assign "mask" (← dispatch call (← ivar "@perm") "[]" [← lit 1])
  let _ ← if (← isAM "NilClass" (← var "mask")).truthy then (do
      let _ ← if (← isAM "NilClass" (← var "first")).truthy then (do
          dispatch call .nil "%oom:more readings of the clock than the input has" []
        ) else (do
          pure .nil
        )
      assign "mask" (← var "first")
    ) else (do
      pure .nil
    )
  dispatch call (← dispatch call (← ivar "@perm") "[]" [← lit 0]) "&" [← dispatch call (← var "mask") "~" []]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File__sr_Stat.«__sr_bits_eq» (call : Callee) : denote call PrivateKeyFile.File__sr_Stat.«__sr_bits».body = File__sr_Stat.«__sr_bits» call := by
  simp only [PrivateKeyFile.File__sr_Stat.«__sr_bits», File__sr_Stat.«__sr_bits», denote_unfold] <;> rfl

/-- `class File__sr_Stat` の `def mode()` を翻訳した Lean のコード。 -/
def File__sr_Stat.«mode» (call : Callee) : RubyM Value := do
  binop .add (← dispatch call (← selfVal) "__sr_bits" []) (← (if (← isAM "NilClass" (← ivar "@size")).truthy then (do lit 16384) else (do (if (← ivar "@link").truthy then (do lit 40960) else (do lit 32768)))))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File__sr_Stat.«mode_eq» (call : Callee) : denote call PrivateKeyFile.File__sr_Stat.«mode».body = File__sr_Stat.«mode» call := by
  simp only [PrivateKeyFile.File__sr_Stat.«mode», File__sr_Stat.«mode», denote_unfold] <;> rfl

/-- `class File__sr_Stat` の `def __sr_mtime()` を翻訳した Lean のコード。 -/
def File__sr_Stat.«__sr_mtime» (call : Callee) : RubyM Value := do
  call "Files__sr.draw" [← dispatch call (← ivar "@times") "[]" [← lit 0]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File__sr_Stat.«__sr_mtime_eq» (call : Callee) : denote call PrivateKeyFile.File__sr_Stat.«__sr_mtime».body = File__sr_Stat.«__sr_mtime» call := by
  simp only [PrivateKeyFile.File__sr_Stat.«__sr_mtime», File__sr_Stat.«__sr_mtime», denote_unfold] <;> rfl

/-- `class File__sr_Stat` の `def <=>(o)` を翻訳した Lean のコード。 -/
def File__sr_Stat.«<=>» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "File__sr_Stat" (← var "o")).truthy then (do
      pure .nil
    ) else (do
      returnM .nil
    )
  let _ ← assign "a" (← dispatch call (← selfVal) "__sr_mtime" [])
  let _ ← assign "b" (← dispatch call (← var "o") "__sr_mtime" [])
  dispatch call (← var "a") "<=>" [← var "b"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File__sr_Stat.«<=>_eq» (call : Callee) : denote call PrivateKeyFile.File__sr_Stat.«<=>».body = File__sr_Stat.«<=>» call := by
  simp only [PrivateKeyFile.File__sr_Stat.«<=>», File__sr_Stat.«<=>», denote_unfold] <;> rfl

/-- `class File__sr_Stat` の `def inspect()` を翻訳した Lean のコード。 -/
def File__sr_Stat.«inspect» (call : Callee) : RubyM Value := do
  dispatch call .nil "%oom:File::Stat#inspect" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File__sr_Stat.«inspect_eq» (call : Callee) : denote call PrivateKeyFile.File__sr_Stat.«inspect».body = File__sr_Stat.«inspect» call := by
  simp only [PrivateKeyFile.File__sr_Stat.«inspect», File__sr_Stat.«inspect», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Dir` の `def __sr_library()` を翻訳した Lean のコード。 -/
def Dir.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Dir.«__sr_library_eq» (call : Callee) : denote call PrivateKeyFile.Dir.«__sr_library».body = Dir.«__sr_library» call := by
  simp only [PrivateKeyFile.Dir.«__sr_library», Dir.«__sr_library», denote_unfold] <;> rfl

/-- `class Dir` の `def initialize(path, enc = nil)` を翻訳した Lean のコード。 -/
def Dir.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@path" (← dispatch call (← call "Files__sr.text" [← var "path"]) "dup" [])
  let _ ← ivarSet "@binary" (← call "Files__sr.binary?" [← var "enc"])
  let _ ← ivarSet "@key" (← call "Files__sr.dir_key" [← var "path", ← strLit "dir_initialize"])
  let _ ← ivarSet "@made" (← dispatch call (← dispatch call (← constM "$__sr_new_dirs") "[]" [← lit 0]) "[]" [← ivar "@key"])
  let _ ← ivarSet "@names" .nil
  let _ ← ivarSet "@at" (← lit 0)
  ivarSet "@closed" (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Dir.«initialize_eq» (call : Callee) : denote call PrivateKeyFile.Dir.«initialize».body = Dir.«initialize» call := by
  simp only [PrivateKeyFile.Dir.«initialize», Dir.«initialize», denote_unfold] <;> rfl

/-- `class Dir` の `def self.mktmpdir(prefix = nil, parent = nil)` を翻訳した Lean のコード。 -/
def Dir.«self.mktmpdir» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "parent")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:Dir.mktmpdir in a given directory" []
    )
  let _ ← if (← orM (do isAM "NilClass" (← var "prefix")) (do isAM "String" (← var "prefix"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:Dir.mktmpdir with a prefix of this kind" []
    )
  let _ ← dispatch call (← constM "$__sr_dirs") "[]=" [← lit 0, ← binop .add (← dispatch call (← constM "$__sr_dirs") "[]" [← lit 0]) (← lit 1)]
  let _ ← assign "path" (← interp [← strLit "/󰀀tmp/󰀀d", ← dispatch call (← dispatch call (← dispatch call (← constM "$__sr_dirs") "[]" [← lit 0]) "to_s" []) "rjust" [← lit 6, ← strLit "0"]])
  let _ ← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]=" [← var "path", ← symLit "dir"]
  let _ ← dispatch call (← dispatch call (← constM "$__sr_new_dirs") "[]" [← lit 0]) "[]=" [← var "path", ← lit 1]
  let _ ← dispatch call (← dispatch call (← constM "$__sr_dir_meta") "[]" [← lit 0]) "[]=" [← var "path", ← call "Files__sr.__sr_meta_temp" []]
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      returnM (← var "path")
    )
  ensureM (do
    yieldM [← var "path"]
  ) (do
    call "Files__sr.remove_tree" [← var "path"]
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Dir.«self.mktmpdir_eq» (call : Callee) : denote call PrivateKeyFile.Dir.«self.mktmpdir».body = Dir.«self.mktmpdir» call := by
  simp only [PrivateKeyFile.Dir.«self.mktmpdir», Dir.«self.mktmpdir», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.draw(cell)` を翻訳した Lean のコード。 -/
def Files__sr.«self.draw» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← dispatch call (← constM "$%clock") "shift" [])
  let _ ← if (← isAM "NilClass" (← dispatch call (← var "cell") "[]" [← lit 0])).truthy then (do
      dispatch call (← var "cell") "[]=" [← lit 0, ← var "n"]
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← dispatch call (← var "cell") "[]" [← lit 0])).truthy then (do
      dispatch call .nil "%oom:more readings of the clock than the input has" []
    ) else (do
      pure .nil
    )
  dispatch call (← var "cell") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.draw_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.draw».body = Files__sr.«self.draw» call := by
  simp only [PrivateKeyFile.Files__sr.«self.draw», Files__sr.«self.draw», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.first_umask()` を翻訳した Lean のコード。 -/
def Files__sr.«self.first_umask» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← dispatch call (← constM "$%clock") "shift" [])
  let _ ← if (← andM (do isAM "NilClass" (← dispatch call (← constM "$__sr_first_umask") "[]" [← lit 0])) (do notM (← isAM "NilClass" (← var "n")))).truthy then (do
      dispatch call (← constM "$__sr_first_umask") "[]=" [← lit 0, ← dispatch call (← var "n") "&" [← lit 63]]
    ) else (do
      pure .nil
    )
  dispatch call (← constM "$__sr_first_umask") "[]" [← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.first_umask_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.first_umask».body = Files__sr.«self.first_umask» call := by
  simp only [PrivateKeyFile.Files__sr.«self.first_umask», Files__sr.«self.first_umask», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.perm(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.perm» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion from nil to integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "x")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of String into Integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do isAM "Integer" (← var "x")) (do binopM call .ge (← var "x") (← lit 0))) (do binopM call .lt (← var "x") (← lit 1024))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:permissions of this kind" []
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.perm_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.perm».body = Files__sr.«self.perm» call := by
  simp only [PrivateKeyFile.Files__sr.«self.perm», Files__sr.«self.perm», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `module Files__sr` の `def self.__sr_meta_temp()` を翻訳した Lean のコード。 -/
def Files__sr.«self.__sr_meta_temp» (call : Callee) : RubyM Value := do
  arrLit [← arrLit [← lit 448, ← lit 0], ← arrLit [.nil]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.__sr_meta_temp_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.__sr_meta_temp».body = Files__sr.«self.__sr_meta_temp» call := by
  simp only [PrivateKeyFile.Files__sr.«self.__sr_meta_temp», Files__sr.«self.__sr_meta_temp», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.stat(x, at)` を翻訳した Lean のコード。 -/
def Files__sr.«self.stat» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "IO" (← var "x")).truthy then (do
      returnM (← dispatch call (← var "x") "__sr_now" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do andM (do binopM call .ne (← call "Files__sr.key" [← var "x"]) (← strLit "/")) (do binopM call .ne (← call "Files__sr.key" [← var "x"]) (← strLit "."))) (do isAM "FileData__sr" (← call "Files__sr.state_of" [← call "Files__sr.parent" [← call "Files__sr.key" [← var "x"]]]))).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← assign "d" (← call "Files__sr.at" [← var "x"])
  let _ ← if (← isAM "NilClass" (← var "d")).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  call "Files__sr.stat_of" [← var "d", ← var "x"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.stat_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.stat».body = Files__sr.«self.stat» call := by
  simp only [PrivateKeyFile.Files__sr.«self.stat», Files__sr.«self.stat», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.stat_of(d, x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.stat_of» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "FileData__sr" (← var "d")).truthy then (do
      returnM (← dispatch call (← var "d") "__sr_stat" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "d") (← symLit "dir")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:the attributes of a device" []
    )
  let _ ← assign "k" (← call "Files__sr.key" [← var "x"])
  let _ ← if (← dispatch call (← dispatch call (← constM "$__sr_dir_meta") "[]" [← lit 0]) "key?" [← var "k"]).truthy then (do
      pure .nil
    ) else (do
      dispatch call (← dispatch call (← constM "$__sr_dir_meta") "[]" [← lit 0]) "[]=" [← var "k", ← arrLit [.nil, ← arrLit [.nil]]]
    )
  let _ ← masgnM [(.var "perm"), (.var "ino")] [← dispatch call (← dispatch call (← constM "$__sr_dir_meta") "[]" [← lit 0]) "[]" [← var "k"]]
  newObj call "File__sr_Stat" [.nil, ← var "perm", ← arrLit [← arrLit [.nil], ← arrLit [.nil], ← arrLit [.nil], ← arrLit [.nil]], ← var "ino", .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.stat_of_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.stat_of».body = Files__sr.«self.stat_of» call := by
  simp only [PrivateKeyFile.Files__sr.«self.stat_of», Files__sr.«self.stat_of», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.shown(s)` を翻訳した Lean のコード。 -/
def Files__sr.«self.shown» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "s") "include?" [← strLit "󰀀"]).truthy then (do
      dispatch call .nil "%oom:a path that contains a process number or the name of a temporary directory" []
    ) else (do
      pure .nil
    )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.shown_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.shown».body = Files__sr.«self.shown» call := by
  simp only [PrivateKeyFile.Files__sr.«self.shown», Files__sr.«self.shown», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.string(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.string» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← interp [← var "x"])
  let _ ← if (← andM (do dispatch call (← var "s") "include?" [← strLit "__sr_"]) (do notM (← isAM "String" (← var "x")))).truthy then (do
      dispatch call .nil "%oom:the name of a class in a file" []
    ) else (do
      pure .nil
    )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.string_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.string».body = Files__sr.«self.string» call := by
  simp only [PrivateKeyFile.Files__sr.«self.string», Files__sr.«self.string», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.text(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.text» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do isAM "String" (← var "x")) (do dispatch call (← var "x") "include?" [← strLit "\x00"])).truthy then (do
      raiseCM "ArgumentError" (← strLit "path name contains null byte")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "x")).truthy then (do
      returnM (← var "x")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "File" (← var "x")).truthy then (do
      returnM (← dispatch call (← var "x") "__sr_path" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "x")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of nil into String")
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Integer" (← var "x")).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of Integer into String")
    ) else (do
      pure .nil
    )
  dispatch call .nil "%oom:a path that is not a String" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.text_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.text».body = Files__sr.«self.text» call := by
  simp only [PrivateKeyFile.Files__sr.«self.text», Files__sr.«self.text», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.key(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.key» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← call "Files__sr.text" [← var "x"])
  let _ ← if (← orM (do orM (do dispatch call (← var "s") "empty?" []) (do dispatch call (← var "s") "start_with?" [← strLit "~"])) (do dispatch call (← var "s") "start_with?" [← strLit "|"])).truthy then (do
      dispatch call .nil "%oom:a path of this form" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← dispatch call (← var "s") "ascii_only?" [])) (do binopM call .eq (← dispatch call (← var "s") "encoding" []) (← dispatch call .nil "%conv" [← strLit "%encoding", ← strLit "ASCII-8BIT"]))).truthy then (do
      dispatch call .nil "%oom:a path of bytes" []
    ) else (do
      pure .nil
    )
  let _ ← assign "parts" (← sendBlock call (← dispatch call (← var "s") "split" [← strLit "/"]) "reject" [] (blockM ["y"] ["y"] (do
    orM (do dispatch call (← var "y") "empty?" []) (do binopM call .eq (← var "y") (← strLit "."))
  )))
  let _ ← assign "top" (← (if (← dispatch call (← var "s") "start_with?" [← strLit "/"]).truthy then (do strLit "") else (do (if (← binopM call .eq (← dispatch call (← constM "$__sr_cwd") "[]" [← lit 0]) (← strLit "/")).truthy then (do strLit "") else (do dispatch call (← constM "$__sr_cwd") "[]" [← lit 0])))))
  let _ ← if (← andM (do dispatch call (← var "s") "start_with?" [← strLit "/"]) (do binopM call .eq (← dispatch call (← var "parts") "[]" [← lit 0]) (← strLit "󰀀cwd"))).truthy then (do
      let _ ← assign "top" (← strLit ".")
      assign "parts" (← dispatch call (← var "parts") "drop" [← lit 1])
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "parts") "include?" [← strLit ".."]).truthy then (do
      returnM (← call "Files__sr.up" [← var "top", ← var "parts"])
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "parts") "empty?" []).truthy then (do
      returnM (← (if (← binopM call .eq (← var "top") (← strLit "")).truthy then (do strLit "/") else (do var "top")))
    ) else (do
      pure .nil
    )
  interp [← var "top", ← strLit "/", ← dispatch call (← var "parts") "join" [← strLit "/"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.key_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.key».body = Files__sr.«self.key» call := by
  simp only [PrivateKeyFile.Files__sr.«self.key», Files__sr.«self.key», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.up(top, parts)` を翻訳した Lean のコード。 -/
def Files__sr.«self.up» (call : Callee) : RubyM Value := do
  let _ ← assign "k" (← var "top")
  let _ ← sendBlock call (← var "parts") "each" [] (blockM ["y"] ["y"] (do
    if (← binopM call .eq (← var "y") (← strLit "..")).truthy then
      let _ ← if (← andM (do dispatch call (← dispatch call (← constM "$__sr_new_dirs") "[]" [← lit 0]) "key?" [← var "k"]) (do binopM call .eq (← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]" [← var "k"]) (← symLit "dir"))).truthy then (do
          pure .nil
        ) else (do
          dispatch call .nil "%oom:a path with .." []
        )
      assign "k" (← call "Files__sr.parent" [← var "k"])
    else
      assign "k" (← interp [← var "k", ← strLit "/", ← var "y"])
  ))
  var "k"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.up_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.up».body = Files__sr.«self.up» call := by
  simp only [PrivateKeyFile.Files__sr.«self.up», Files__sr.«self.up», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.at(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.at» (call : Callee) : RubyM Value := do
  let _ ← assign "d" (← call "Files__sr.state_of" [← call "Files__sr.key" [← var "x"]])
  let _ ← if (← binopM call .eq (← var "d") (← symLit "unknown")).truthy then (do
      dispatch call .nil "%oom:whether a file exists before the program writes it" []
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "NilClass" (← var "d")) (do binopM call .eq (← var "d") (← symLit "dir"))).truthy then (do
      pure .nil
    ) else (do
      call "Files__sr.unslashed" [← var "x"]
    )
  var "d"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.at_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.at».body = Files__sr.«self.at» call := by
  simp only [PrivateKeyFile.Files__sr.«self.at», Files__sr.«self.at», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.unslashed(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.unslashed» (call : Callee) : RubyM Value := do
  if (← call "Files__sr.slashed?" [← var "x"]).truthy then
    dispatch call .nil "%oom:a name that ends with a slash but is not a directory" []
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.unslashed_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.unslashed».body = Files__sr.«self.unslashed» call := by
  simp only [PrivateKeyFile.Files__sr.«self.unslashed», Files__sr.«self.unslashed», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.slashed?(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.slashed?» (call : Callee) : RubyM Value := do
  orM (do dispatch call (← call "Files__sr.text" [← var "x"]) "end_with?" [← strLit "/"]) (do dispatch call (← call "Files__sr.text" [← var "x"]) "end_with?" [← strLit "/."])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.slashed?_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.slashed?».body = Files__sr.«self.slashed?» call := by
  simp only [PrivateKeyFile.Files__sr.«self.slashed?», Files__sr.«self.slashed?», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.__sr_meta_closed(k)` を翻訳した Lean のコード。 -/
def Files__sr.«self.__sr_meta_closed» (call : Callee) : RubyM Value := do
  sendBlock call (← dispatch call (← constM "$__sr_dir_meta") "[]" [← lit 0]) "each" [] (blockM ["d", "m"] ["d", "m"] (do
    if (← andM (do andM (do andM (do binopM call .ne (← var "d") (← var "k")) (do dispatch call (← var "m") "[]" [← lit 0])) (do binopM call .eq (← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]" [← var "d"]) (← symLit "dir"))) (do binopM call .ne (← dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "m") "[]" [← lit 0]) "[]" [← lit 0]) "&" [← dispatch call (← (if (← isAM "NilClass" (← dispatch call (← dispatch call (← var "m") "[]" [← lit 0]) "[]" [← lit 1])).truthy then (do lit 0) else (do dispatch call (← dispatch call (← var "m") "[]" [← lit 0]) "[]" [← lit 1]))) "~" []]) "&" [← lit 448]) (← lit 448))).truthy then
      dispatch call .nil "%oom:a name beside a directory without the permission" []
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.__sr_meta_closed_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.__sr_meta_closed».body = Files__sr.«self.__sr_meta_closed» call := by
  simp only [PrivateKeyFile.Files__sr.«self.__sr_meta_closed», Files__sr.«self.__sr_meta_closed», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.state_of(k)` を翻訳した Lean のコード。 -/
def Files__sr.«self.state_of» (call : Callee) : RubyM Value := do
  let _ ← call "Files__sr.__sr_meta_closed" [← var "k"]
  let _ ← if (← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "key?" [← var "k"]).truthy then (do
      returnM (← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]" [← var "k"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do binopM call .eq (← var "k") (← strLit "/")) (do binopM call .eq (← var "k") (← strLit "."))) (do binopM call .eq (← var "k") (← strLit "/󰀀tmp"))).truthy then (do
      returnM (← symLit "dir")
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "k") (← strLit "/dev/null")).truthy then (do
      returnM (← symLit "null")
    ) else (do
      pure .nil
    )
  let _ ← assign "d" (← call "Files__sr.state_of" [← call "Files__sr.parent" [← var "k"]])
  let _ ← if (← isAM "NilClass" (← var "d")).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "FileData__sr" (← var "d")).truthy then (do
      dispatch call .nil "%oom:a file inside a file" []
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← dispatch call (← var "k") "[]" [← dispatch call (← call "Files__sr.parent" [← var "k"]) "size" [], ← dispatch call (← var "k") "size" []]) "include?" [← strLit "󰀀pid"]).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  if (← dispatch call (← dispatch call (← constM "$__sr_new_dirs") "[]" [← lit 0]) "key?" [← call "Files__sr.parent" [← var "k"]]).truthy then
    pure .nil
  else
    symLit "unknown"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.state_of_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.state_of».body = Files__sr.«self.state_of» call := by
  simp only [PrivateKeyFile.Files__sr.«self.state_of», Files__sr.«self.state_of», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.parent(k)` を翻訳した Lean のコード。 -/
def Files__sr.«self.parent» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← dispatch call (← var "k") "rindex" [← strLit "/"])
  if (← dispatch call (← var "i") "zero?" []).truthy then
    strLit "/"
  else
    dispatch call (← var "k") "[]" [← lit 0, ← var "i"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.parent_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.parent».body = Files__sr.«self.parent» call := by
  simp only [PrivateKeyFile.Files__sr.«self.parent», Files__sr.«self.parent», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.__sr_failed(words, at, path)` を翻訳した Lean のコード。 -/
def Files__sr.«self.__sr_failed» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← call "Files__sr.text" [← var "path"])
  let _ ← if (← dispatch call (← constM "$__sr_error_texts") "[]" [← lit 0]).truthy then (do
      call "Files__sr.shown" [← var "t"]
    ) else (do
      pure .nil
    )
  interp [← var "words", ← strLit " @ ", ← var "at", ← strLit " - ", ← var "t"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.__sr_failed_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.__sr_failed».body = Files__sr.«self.__sr_failed» call := by
  simp only [PrivateKeyFile.Files__sr.«self.__sr_failed», Files__sr.«self.__sr_failed», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.mode(m)` を翻訳した Lean のコード。 -/
def Files__sr.«self.mode» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "Integer" (← var "m")).truthy then (do
      returnM (← call "Files__sr.flags" [← var "m"])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "m")).truthy then (do
      pure .nil
    ) else (do
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← dispatch call (← dispatch call (← dispatch call .nil "%conv" [← strLit "%class", ← var "m"]) "to_s" []) "gsub" [← strLit "__sr_", ← strLit "::"], ← strLit " into String"])
    )
  let _ ← masgnM [(.var "name"), (.var "enc")] [← dispatch call (← var "m") "split" [← strLit ":", ← lit 2]]
  let _ ← if (← isAM "NilClass" (← var "name")).truthy then (do
      assign "name" (← strLit "")
    ) else (do
      pure .nil
    )
  let _ ← assign "b" (← dispatch call (← var "name") "[]" [← lit 0, ← lit 1])
  let _ ← assign "rest" (← orM (do dispatch call (← var "name") "[]" [← lit 1, ← dispatch call (← var "name") "size" []]) (do strLit ""))
  let _ ← if (← andM (do dispatch call (← arrLit [← strLit "r", ← strLit "w", ← strLit "a"]) "include?" [← var "b"]) (do dispatch call (← dispatch call (← var "rest") "delete" [← strLit "+btx"]) "empty?" [])).truthy then (do
      pure .nil
    ) else (do
      raiseCM "ArgumentError" (← interp [← strLit "invalid access mode ", ← var "m"])
    )
  let _ ← if (← dispatch call (← arrLit [← strLit "", ← strLit "+", ← strLit "b", ← strLit "t", ← strLit "+b", ← strLit "b+", ← strLit "+t", ← strLit "t+"]) "include?" [← var "rest"]).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:File.open with this mode" []
    )
  let _ ← assign "both" (← dispatch call (← var "rest") "include?" [← strLit "+"])
  arrLit [← orM (do binopM call .eq (← var "b") (← strLit "r")) (do var "both"), ← orM (do binopM call .ne (← var "b") (← strLit "r")) (do var "both"), ← binopM call .eq (← var "b") (← strLit "w"), ← binopM call .eq (← var "b") (← strLit "a"), ← binopM call .ne (← var "b") (← strLit "r"), ← dispatch call (← var "rest") "include?" [← strLit "b"], ← var "enc"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.mode_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.mode».body = Files__sr.«self.mode» call := by
  simp only [PrivateKeyFile.Files__sr.«self.mode», Files__sr.«self.mode», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.flags(m)` を翻訳した Lean のコード。 -/
def Files__sr.«self.flags» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do dispatch call (← dispatch call (← var "m") "&" [← dispatch call (← dispatch call (← dispatch call (← dispatch call (← lit 3) "|" [← lit 64]) "|" [← lit 512]) "|" [← lit 1024]) "~" []]) "zero?" []) (do binopM call .lt (← dispatch call (← var "m") "&" [← lit 3]) (← lit 3))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:File.open with these flags" []
    )
  arrLit [← binopM call .ne (← dispatch call (← var "m") "&" [← lit 3]) (← lit 1), ← binopM call .ne (← dispatch call (← var "m") "&" [← lit 3]) (← lit 0), ← binopM call .ne (← dispatch call (← var "m") "&" [← lit 512]) (← lit 0), ← binopM call .ne (← dispatch call (← var "m") "&" [← lit 1024]) (← lit 0), ← binopM call .ne (← dispatch call (← var "m") "&" [← lit 64]) (← lit 0), (.bool false), .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.flags_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.flags».body = Files__sr.«self.flags» call := by
  simp only [PrivateKeyFile.Files__sr.«self.flags», Files__sr.«self.flags», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.binary?(enc)` を翻訳した Lean のコード。 -/
def Files__sr.«self.binary?» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "enc")).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "String" (← var "enc")) (do dispatch call (← dispatch call .nil "%conv" [← strLit "%class_const", ← strLit "Encoding"]) "===" [← var "enc"])).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:an encoding of this kind" []
    )
  let _ ← assign "s" (← dispatch call (← interp [← var "enc"]) "downcase" [])
  let _ ← if (← orM (do binopM call .eq (← var "s") (← strLit "utf-8")) (do binopM call .eq (← var "s") (← strLit "utf-8:utf-8"))).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← arrLit [← strLit "binary", ← strLit "ascii-8bit", ← strLit "binary:utf-8", ← strLit "ascii-8bit:utf-8"]) "include?" [← var "s"]).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:reading a file in this encoding" []
    )
  pure (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.binary?_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.binary?».body = Files__sr.«self.binary?» call := by
  simp only [PrivateKeyFile.Files__sr.«self.binary?», Files__sr.«self.binary?», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.open(x, m, enc, perm = nil)` を翻訳した Lean のコード。 -/
def Files__sr.«self.open» (call : Callee) : RubyM Value := do
  let _ ← assign "k" (← call "Files__sr.key" [← var "x"])
  let _ ← assign "fresh" (← andM (do andM (do isAM "String" (← var "m")) (do dispatch call (← var "m") "start_with?" [← strLit "w"])) (do binopM call .eq (← dispatch call (← dispatch call (← dispatch call (← var "m") "split" [← strLit ":", ← lit 2]) "[]" [← lit 0]) "count" [← strLit "x"]) (← lit 1)))
  let _ ← if (← var "fresh").truthy then (do
      assign "m" (← dispatch call (← var "m") "sub" [← strLit "x", ← strLit ""])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Integer" (← var "m")).truthy then (do
      let _ ← assign "fresh" (← binopM call .eq (← dispatch call (← var "m") "&" [← lit 192]) (← lit 192))
      assign "m" (← dispatch call (← var "m") "&" [← dispatch call (← dispatch call (← lit 128) "|" [← lit 1052672]) "~" []])
    ) else (do
      pure .nil
    )
  let _ ← masgnM [(.var "reads"), (.var "writes"), (.var "trunc"), (.var "appends"), (.var "create"), (.var "bin"), (.var "enc2")] [← call "Files__sr.mode" [← var "m"]]
  let _ ← assign "bin" (← orM (do call "Files__sr.binary?" [← orM (do var "enc") (do var "enc2")]) (do andM (do andM (do var "bin") (do isAM "NilClass" (← var "enc"))) (do isAM "NilClass" (← var "enc2"))))
  let _ ← if (← isAM "NilClass" (← var "perm")).truthy then (do
      pure .nil
    ) else (do
      assign "perm" (← call "Files__sr.perm" [← var "perm"])
    )
  let _ ← assign "d" (← call "Files__sr.state_of" [← var "k"])
  let _ ← assign "first" (← andM (do andM (do andM (do binopM call .eq (← var "d") (← symLit "unknown")) (do var "trunc")) (do var "create")) (do notM (← var "fresh")))
  let _ ← assign "d" (← (if (← var "first").truthy then (do pure .nil) else (do call "Files__sr.at" [← var "x"])))
  let _ ← if (← andM (do var "fresh") (do var "d")).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "d")).truthy then (do
      call "Files__sr.unslashed" [← var "x"]
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "d") (← symLit "null")).truthy then (do
      let _ ← assign "d" (← newObj call "FileData__sr" [])
      dispatch call (← var "d") "__sr_discard" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "FileData__sr" (← var "d")) (do notM (← dispatch call (← var "d") "null" []))).truthy then (do
      dispatch call (← var "d") "__sr_meta_usable" [← var "reads", ← var "writes"]
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binopM call .eq (← var "d") (← symLit "dir")) (do var "writes")).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binopM call .eq (← var "d") (← symLit "dir")).truthy then (do
      let _ ← assign "d" (← newObj call "FileData__sr" [])
      dispatch call (← var "d") "__sr_folder" []
    ) else (do
      if (← isAM "NilClass" (← var "d")).truthy then
        let _ ← if (← orM (do notM (← var "create")) (do isAM "NilClass" (← call "Files__sr.state_of" [← call "Files__sr.parent" [← var "k"]]))).truthy then (do
            dispatch call .nil "%oom:a system call error" []
          ) else (do
            pure .nil
          )
        let _ ← assign "d" (← newObj call "FileData__sr" [])
        let _ ← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]=" [← var "k", ← var "d"]
        dispatch call (← var "d") "__sr_meta_made" [← (if (← isAM "NilClass" (← var "perm")).truthy then (do lit 438) else (do var "perm"))]
      else
        if (← andM (do var "trunc") (do notM (← dispatch call (← var "d") "null" []))).truthy then
          let _ ← if (← dispatch call (← var "d") "writer" []).truthy then (do
              dispatch call .nil "%oom:emptying a file that has writes not yet flushed" []
            ) else (do
              pure .nil
            )
          dispatch call (← var "d") "resize" [← lit 0]
        else
          pure .nil
    )
  let _ ← assign "f" (← newObj call "File" [← var "d", ← call "Files__sr.text" [← var "x"], ← var "reads", ← var "writes", ← var "appends", ← var "bin", (.bool false)])
  var "f"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.open_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.open».body = Files__sr.«self.open» call := by
  simp only [PrivateKeyFile.Files__sr.«self.open», Files__sr.«self.open», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.remove_tree(k)` を翻訳した Lean のコード。 -/
def Files__sr.«self.remove_tree» (call : Callee) : RubyM Value := do
  let _ ← call "Files__sr.__sr_meta_closed" [← strLit ""]
  let _ ← sendBlock call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "each" [] (blockM ["f", "d"] ["f", "d"] (do
    if (← andM (do isAM "FileData__sr" (← var "d")) (do dispatch call (← var "f") "start_with?" [← interp [← var "k", ← strLit "/"]])).truthy then
      dispatch call (← var "d") "__sr_meta_named" [← lit (-1)]
    else
      pure .nil
  ))
  sendBlock call (← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "keys" []) "each" [] (blockM ["f"] ["f"] (do
    if (← orM (do binopM call .eq (← var "f") (← var "k")) (do dispatch call (← var "f") "start_with?" [← interp [← var "k", ← strLit "/"]])).truthy then
      dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]=" [← var "f", .nil]
    else
      pure .nil
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.remove_tree_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.remove_tree».body = Files__sr.«self.remove_tree» call := by
  simp only [PrivateKeyFile.Files__sr.«self.remove_tree», Files__sr.«self.remove_tree», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.join(xs, depth)` を翻訳した Lean のコード。 -/
def Files__sr.«self.join» (call : Callee) : RubyM Value := do
  let _ ← if (← binopM call .gt (← var "depth") (← lit 100)).truthy then (do
      dispatch call .nil "%oom:File.join of a deeply nested Array" []
    ) else (do
      pure .nil
    )
  let _ ← assign "out" .nil
  let _ ← sendBlock call (← var "xs") "each" [] (blockM ["x"] ["x", "s"] (do
    let _ ← if (← andM (do isAM "String" (← var "x")) (do dispatch call (← var "x") "include?" [← strLit "\x00"])).truthy then (do
        raiseCM "ArgumentError" (← strLit "string contains null byte")
      ) else (do
        pure .nil
      )
    let _ ← assign "s" (← (if (← isAM "Array" (← var "x")).truthy then (do call "Files__sr.join" [← var "x", ← binop .add (← var "depth") (← lit 1)]) else (do call "Files__sr.text" [← var "x"])))
    if (← isAM "NilClass" (← var "out")).truthy then
      assign "out" (← dispatch call (← interp [← var "s"]) "%str_new" [])
    else
      if (← andM (do dispatch call (← var "out") "end_with?" [← strLit "/"]) (do dispatch call (← var "s") "start_with?" [← strLit "/"])).truthy then
        let _ ← whileM (do dispatch call (← var "out") "end_with?" [← strLit "/"]) (do
          assign "out" (← dispatch call (← var "out") "[]" [← lit 0, ← binop .sub (← dispatch call (← var "out") "size" []) (← lit 1)])
        )
        assign "out" (← interp [← var "out", ← var "s"])
      else
        assign "out" (← (if (← orM (do dispatch call (← var "out") "end_with?" [← strLit "/"]) (do dispatch call (← var "s") "start_with?" [← strLit "/"])).truthy then (do interp [← var "out", ← var "s"]) else (do interp [← var "out", ← strLit "/", ← var "s"])))
  ))
  orM (do var "out") (do strLit "")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.join_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.join».body = Files__sr.«self.join» call := by
  simp only [PrivateKeyFile.Files__sr.«self.join», Files__sr.«self.join», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.separator(sep, limit)` を翻訳した Lean のコード。 -/
def Files__sr.«self.separator» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do isAM "Symbol" (← var "sep")) (do binopM call .ne (← var "sep") (← symLit "__sr_unset"))) (do binopM call .eq (← var "limit") (← symLit "__sr_unset"))).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of Symbol into Integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Integer" (← var "sep")) (do binopM call .ne (← var "limit") (← symLit "__sr_unset"))).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of Integer into String")
    ) else (do
      pure .nil
    )
  if (← andM (do orM (do orM (do orM (do binopM call .eq (← var "sep") (← symLit "__sr_unset")) (do isAM "NilClass" (← var "sep"))) (do isAM "String" (← var "sep"))) (do isAM "Integer" (← var "sep"))) (do orM (do orM (do binopM call .eq (← var "limit") (← symLit "__sr_unset")) (do isAM "NilClass" (← var "limit"))) (do isAM "Integer" (← var "limit")))).truthy then
    pure .nil
  else
    dispatch call .nil "%oom:a line separator or a limit of this kind" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.separator_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.separator».body = Files__sr.«self.separator» call := by
  simp only [PrivateKeyFile.Files__sr.«self.separator», Files__sr.«self.separator», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.dir_key(x, at)` を翻訳した Lean のコード。 -/
def Files__sr.«self.dir_key» (call : Callee) : RubyM Value := do
  let _ ← assign "d" (← call "Files__sr.at" [← var "x"])
  let _ ← if (← isAM "NilClass" (← var "d")).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "FileData__sr" (← var "d")).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← assign "k" (← call "Files__sr.key" [← var "x"])
  let _ ← if (← binopM call .eq (← var "at") (← strLit "chdir_path")).truthy then (do
      returnM (← var "k")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binopM call .ne (← var "d") (← symLit "dir")) (do notM (← dispatch call (← dispatch call (← constM "$__sr_new_dirs") "[]" [← lit 0]) "key?" [← var "k"]))).truthy then (do
      dispatch call .nil "%oom:the files of a directory that the program did not make" []
    ) else (do
      pure .nil
    )
  var "k"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.dir_key_eq» (call : Callee) : denote call PrivateKeyFile.Files__sr.«self.dir_key».body = Files__sr.«self.dir_key» call := by
  simp only [PrivateKeyFile.Files__sr.«self.dir_key», Files__sr.«self.dir_key», denote_unfold] <;> rfl

/-- `def save_key(path, key)` を翻訳した Lean のコード（引数はローカル変数 `path`, `key`）。 -/
def «save_key» (call : Callee) : RubyM Value := do
  let _ ← call "File.__sr_write" [← var "path", ← var "key", .nil, .nil, ← strLit "w", ← lit 384]
  dispatch call (← dispatch call (← call "File.stat" [← var "path"]) "mode" []) "&" [← lit 63]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «save_key_eq» (call : Callee) : denote call PrivateKeyFile.«save_key».body = «save_key» call := by
  simp only [PrivateKeyFile.«save_key», «save_key», denote_unfold] <;> rfl

end SpinelSem.FromRuby.PrivateKeyFile.Code
