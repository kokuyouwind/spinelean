-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/close_on_error.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.CloseOnError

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
  body := (.ite (.binop .gt (.var "n") (.send (.ivar "@io") "size" [])) (.seq (.send (.ivar "@io") "seek" [(.send (.ivar "@io") "size" [])]) (.send (.ivar "@io") "write" [(.send (.binop .mul (.str "\x00") (.binop .sub (.var "n") (.send (.ivar "@io") "size" []))) "%str_new" [])])) (.ite (.binop .lt (.var "n") (.send (.ivar "@io") "size" [])) (.seq (.send (.ivar "@io") "truncate" [(.var "n")]) (.send .self "changed" [])) .nil))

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
  members := [.defn FileData__sr.«__sr_library», .defn FileData__sr.«initialize», .defn FileData__sr.«null», .defn FileData__sr.«__sr_discard», .defn FileData__sr.«io», .defn FileData__sr.«__sr_folder», .defn FileData__sr.«folder», .defn FileData__sr.«resize», .defn FileData__sr.«writer», .defn FileData__sr.«hold», .defn FileData__sr.«version», .defn FileData__sr.«changed»]

/-- `class IO` の `def __sr_library()` -/
def IO.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class IO` の `def initialize(data, path, reads, writes, appends, binary, pipe)` -/
def IO.«initialize» : MethodDef where
  name := "initialize"
  params := ["data", "path", "reads", "writes", "appends", "binary", "pipe"]
  body := (.seq (.ivarSet "@data" (.var "data")) (.seq (.ivarSet "@path" (.ite (.isA (.var "path") "String") (.send (.interp [(.var "path")]) "%str_new" []) (.var "path"))) (.seq (.ivarSet "@reads" (.var "reads")) (.seq (.ivarSet "@writes" (.var "writes")) (.seq (.ivarSet "@appends" (.var "appends")) (.seq (.ivarSet "@binary" (.var "binary")) (.seq (.ivarSet "@pipe" (.var "pipe")) (.seq (.ivarSet "@pos" (.int 0)) (.seq (.ivarSet "@ahead" (.int 0)) (.seq (.ivarSet "@version" (.int 0)) (.seq (.ivarSet "@lineno" (.int 0)) (.seq (.ivarSet "@sync" (.andOp (.var "pipe") (.var "writes"))) (.seq (.ivarSet "@closed" (.bool false)) (.ivarSet "@peer" .nil))))))))))))))

/-- `class IO` の `def __sr_path()` -/
def IO.«__sr_path» : MethodDef where
  name := "__sr_path"
  params := []
  body := (.ivar "@path")

/-- `class IO` の `def __sr_taken()` -/
def IO.«__sr_taken» : MethodDef where
  name := "__sr_taken"
  params := []
  body := (.ite (.binop .gt (.ivar "@ahead") (.ivar "@pos")) (.ivar "@ahead") (.ivar "@pos"))

/-- `class IO` の `def __sr_open()` -/
def IO.«__sr_open» : MethodDef where
  name := "__sr_open"
  params := []
  body := (.ite (.ivar "@closed") (.raiseC "IOError" (.str "closed stream")) .nil)

/-- `class IO` の `def __sr_reading()` -/
def IO.«__sr_reading» : MethodDef where
  name := "__sr_reading"
  params := []
  body := (.seq (.ite (.ivar "@closed") (.raiseC "IOError" (.str "closed stream")) .nil) (.seq (.ite (.ivar "@reads") .nil (.raiseC "IOError" (.str "not opened for reading"))) (.seq (.send .self "__sr_settle" []) (.seq (.ite (.send (.ivar "@data") "writer" []) (.send .nil "%oom:reading a file that has writes not yet flushed by another handle" []) .nil) (.seq (.ite (.andOp (.binop .gt (.ivar "@ahead") (.ivar "@pos")) (.binop .ne (.ivar "@version") (.send (.ivar "@data") "version" []))) (.send .nil "%oom:reading a file that was changed after a part of it was read ahead" []) .nil) (.seq (.send (.send (.ivar "@data") "io" []) "seek" [(.ivar "@pos")]) (.send (.ivar "@data") "io" [])))))))

/-- `class IO` の `def __sr_settle()` -/
def IO.«__sr_settle» : MethodDef where
  name := "__sr_settle"
  params := []
  body := (.ite (.send .nil "%conv" [(.str "%same"), (.send (.ivar "@data") "writer" []), .self]) (.send (.ivar "@data") "hold" [.nil]) .nil)

/-- `class IO` の `def __sr_whole()` -/
def IO.«__sr_whole» : MethodDef where
  name := "__sr_whole"
  params := []
  body := (.seq (.assign "io" (.send .self "__sr_reading" [])) (.seq (.ite (.andOp (.ivar "@pipe") (.notOp (.send (.ivar "@peer") "closed?" []))) (.send .nil "%oom:reading a pipe to the end before its writer is closed" []) .nil) (.var "io")))

/-- `class IO` の `def __sr_fill(to)` -/
def IO.«__sr_fill» : MethodDef where
  name := "__sr_fill"
  params := ["to"]
  body := (.seq (.ite (.binop .le (.ivar "@ahead") (.ivar "@pos")) (.ivarSet "@version" (.send (.ivar "@data") "version" [])) .nil) (.seq (.ite (.binop .lt (.ivar "@ahead") (.ivar "@pos")) (.ivarSet "@ahead" (.ivar "@pos")) .nil) (.seq (.send .self "__sr_await" [(.var "to"), (.orOp (.binop .lt (.ivar "@ahead") (.var "to")) (.binop .eq (.ivar "@ahead") (.ivar "@pos")))]) (.seq (.assign "n" (.send (.send (.ivar "@data") "io" []) "size" [])) (.whileLoop (.orOp (.binop .lt (.ivar "@ahead") (.var "to")) (.andOp (.binop .eq (.ivar "@ahead") (.ivar "@pos")) (.binop .lt (.ivar "@ahead") (.var "n")))) (.ivarSet "@ahead" (.ite (.binop .gt (.binop .add (.ivar "@ahead") (.int 8192)) (.var "n")) (.var "n") (.binop .add (.ivar "@ahead") (.int 8192)))))))))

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
  body := (.seq (.ite (.orOp (.send (.ivar "@data") "null" []) (.send (.var "s") "empty?" [])) (.ret (.send (.var "s") "bytesize" [])) .nil) (.seq (.assign "io" (.send (.ivar "@data") "io" [])) (.seq (.assign "at" (.ite (.orOp (.ivar "@appends") (.ivar "@pipe")) (.send (.var "io") "size" []) (.ivar "@pos"))) (.seq (.ite (.binop .lt (.var "at") (.send (.var "io") "size" [])) (.send (.ivar "@data") "changed" []) (.ite (.binop .gt (.var "at") (.send (.var "io") "size" [])) (.seq (.send (.var "io") "seek" [(.send (.var "io") "size" [])]) (.send (.var "io") "write" [(.send (.binop .mul (.str "\x00") (.binop .sub (.var "at") (.send (.var "io") "size" []))) "%str_new" [])])) .nil)) (.seq (.send (.var "io") "seek" [(.var "at")]) (.seq (.assign "n" (.send (.var "io") "write" [(.var "s")])) (.seq (.ivarSet "@pos" (.send (.var "io") "pos" [])) (.seq (.ite (.andOp (.ivar "@pipe") (.binop .gt (.binop .sub (.send (.var "io") "size" []) (.send (.ivar "@peer") "__sr_taken" [])) (.int 32768))) (.send .nil "%oom:writing so much to a pipe that the program may stop" []) .nil) (.var "n")))))))))

/-- `class IO` の `def write(*xs)` -/
def IO.«write» : MethodDef where
  name := "write"
  params := []
  body := (.seq (.assign "xs" (.sendBlock (.var "xs") "map" [] ["x"] ["x"] (.call "Files__sr.string" [(.var "x")]))) (.seq (.ite (.andOp (.binop .eq (.send (.var "xs") "size" []) (.int 1)) (.send (.send (.var "xs") "[]" [(.int 0)]) "empty?" [])) (.ret (.int 0)) .nil) (.seq (.send .self "__sr_writing" []) (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "xs") "each" [] ["x"] ["x"] (.assign "n" (.binop .add (.var "n") (.send .self "__sr_put" [(.var "x")])))) (.seq (.ite (.orOp (.ivar "@sync") (.ivar "@pipe")) .nil (.send (.ivar "@data") "hold" [.self])) (.var "n")))))))
  rest := some "xs"

/-- `class IO` の `def __sr_keeps()` -/
def IO.«__sr_keeps» : MethodDef where
  name := "__sr_keeps"
  params := []
  body := (.ite (.andOp (.ivar "@pipe") (.binop .gt (.ivar "@ahead") (.ivar "@pos"))) (.send .nil "%oom:moving in a pipe after a part of it was read ahead" []) .nil)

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

/-- `class IO` の `def __sr_length(n, negative)` -/
def IO.«__sr_length» : MethodDef where
  name := "__sr_length"
  params := ["n", "negative"]
  body := (.seq (.ite (.isA (.var "n") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.isA (.var "n") "String") (.raiseC "TypeError" (.str "no implicit conversion of String into Integer")) .nil) (.seq (.ite (.andOp (.isA (.var "n") "Integer") (.binop .lt (.send (.var "n") "abs" []) (.int 4611686018427387904))) .nil (.send .nil "%oom:reading with a length of this kind" [])) (.ite (.send (.var "n") "negative?" []) (.raiseC "ArgumentError" (.interp [(.var "negative")])) .nil))))

/-- `class IO` の `def __sr_buffer(buf)` -/
def IO.«__sr_buffer» : MethodDef where
  name := "__sr_buffer"
  params := ["buf"]
  body := (.seq (.ite (.isA (.var "buf") "NilClass") (.ret .nil) .nil) (.seq (.ite (.isA (.var "buf") "String") .nil (.send .nil "%oom:reading into a value that is not a String" [])) (.send (.var "buf") "replace" [(.var "buf")])))

/-- `class IO` の `def __sr_give(s, buf)` -/
def IO.«__sr_give» : MethodDef where
  name := "__sr_give"
  params := ["s", "buf"]
  body := (.seq (.ite (.isA (.var "buf") "NilClass") (.ret (.var "s")) .nil) (.seq (.send .self "__sr_into" [(.var "buf"), (.var "s")]) (.ite (.var "s") (.var "buf") .nil)))

/-- `class IO` の `def __sr_into(buf, s)` -/
def IO.«__sr_into» : MethodDef where
  name := "__sr_into"
  params := ["buf", "s"]
  body := (.seq (.send .self "__sr_buffer" [(.var "buf")]) (.seq (.assign "t" (.orOp (.var "s") (.str ""))) (.send (.var "buf") "replace" [(.ite (.send (.var "t") "ascii_only?" []) (.send (.binop .add (.var "buf") (.var "t")) "byteslice" [(.send (.var "buf") "bytesize" []), (.send (.var "t") "bytesize" [])]) (.send (.send (.var "t") "dup" []) "force_encoding" [(.send (.var "buf") "encoding" [])]))])))

/-- `class IO` の `def read(n = nil, buf = nil)` -/
def IO.«read» : MethodDef where
  name := "read"
  params := ["n", "buf"]
  body := (.seq (.ite (.andOp (.send (.ivar "@data") "folder" []) (.isA (.var "buf") "NilClass")) (.send .self "__sr_unreadable" [(.var "n")]) .nil) (.seq (.ite (.isA (.var "n") "NilClass") (.seq (.assign "s" (.send (.send .self "__sr_whole" []) "read" [])) (.seq (.ivarSet "@pos" (.send (.send (.ivar "@data") "io" []) "pos" [])) (.seq (.ivarSet "@ahead" (.int 0)) (.ret (.send .self "__sr_give" [(.send .self "__sr_as_text" [(.var "s")]), (.var "buf")]))))) .nil) (.seq (.send .self "__sr_length" [(.var "n"), (.send (.interp [(.str "negative length "), (.var "n"), (.str " given")]) "%str_new" [])]) (.seq (.send .self "__sr_buffer" [(.var "buf")]) (.seq (.assign "io" (.send .self "__sr_reading" [])) (.seq (.ite (.andOp (.andOp (.ivar "@pipe") (.notOp (.send (.ivar "@peer") "closed?" []))) (.binop .lt (.binop .sub (.send (.var "io") "size" []) (.ivar "@pos")) (.var "n"))) (.send .nil "%oom:reading more than a pipe has before its writer is closed" []) .nil) (.seq (.ite (.send (.var "n") "zero?" []) (.ret (.send .self "__sr_give" [(.send (.str "") "b" []), (.var "buf")])) .nil) (.seq (.send .self "__sr_await" [(.binop .add (.ivar "@pos") (.var "n")), (.bool false)]) (.seq (.ite (.andOp (.binop .gt (.ivar "@ahead") (.ivar "@pos")) (.binop .gt (.binop .add (.ivar "@pos") (.var "n")) (.ivar "@ahead"))) (.send .self "__sr_fill" [(.ite (.binop .gt (.binop .add (.ivar "@pos") (.var "n")) (.send (.var "io") "size" [])) (.send (.var "io") "size" []) (.binop .add (.ivar "@pos") (.var "n")))]) .nil) (.seq (.assign "s" (.send (.var "io") "read" [(.var "n")])) (.seq (.ivarSet "@pos" (.send (.var "io") "pos" [])) (.send .self "__sr_give" [(.var "s"), (.var "buf")]))))))))))))
  defaults := [.nil, .nil]

/-- `class IO` の `def __sr_unreadable(n)` -/
def IO.«__sr_unreadable» : MethodDef where
  name := "__sr_unreadable"
  params := ["n"]
  body := (.seq (.send .self "__sr_open" []) (.seq (.ite (.orOp (.isA (.var "n") "NilClass") (.andOp (.isA (.var "n") "Integer") (.send (.var "n") "positive?" []))) .nil (.send .nil "%oom:reading a directory with values of this kind" [])) (.send .nil "%oom:a system call error" [])))

/-- `class IO` の `def __sr_separated(sep)` -/
def IO.«__sr_separated» : MethodDef where
  name := "__sr_separated"
  params := ["sep"]
  body := (.seq (.ite (.orOp (.notOp (.isA (.var "sep") "String")) (.send (.var "sep") "ascii_only?" [])) (.ret .nil) .nil) (.seq (.send .self "__sr_open" []) (.seq (.assign "bytes" (.binop .eq (.send (.var "sep") "encoding" []) (.send .nil "%conv" [(.str "%encoding"), (.str "ASCII-8BIT")]))) (.ite (.binop .ne (.ite (.ivar "@binary") (.bool true) (.bool false)) (.var "bytes")) (.raiseC "ArgumentError" (.interp [(.str "encoding mismatch: "), (.ite (.ivar "@binary") (.str "ASCII-8BIT") (.str "UTF-8")), (.str " IO with "), (.ite (.var "bytes") (.str "ASCII-8BIT") (.str "UTF-8")), (.str " RS")])) .nil))))

/-- `class IO` の `def __sr_line(sep, limit)` -/
def IO.«__sr_line» : MethodDef where
  name := "__sr_line"
  params := ["sep", "limit"]
  body := (.seq (.call "Files__sr.separator" [(.var "sep"), (.var "limit")]) (.seq (.send .self "__sr_separated" [(.var "sep")]) (.seq (.assign "io" (.send .self "__sr_reading" [])) (.seq (.ite (.orOp (.binop .eq (.var "sep") (.int 0)) (.binop .eq (.var "limit") (.int 0))) (.ret (.send .self "__sr_as_text" [(.send (.str "") "%str_new" [])])) .nil) (.seq (.assign "s" (.ite (.binop .eq (.var "sep") (.str "")) (.send .self "__sr_paragraph" [(.var "io"), (.var "limit")]) (.ite (.ivar "@binary") (.send .self "__sr_bytes_line" [(.var "io"), (.var "sep"), (.var "limit")]) (.ite (.binop .eq (.var "sep") (.sym "__sr_unset")) (.send (.var "io") "gets" []) (.ite (.binop .eq (.var "limit") (.sym "__sr_unset")) (.send (.var "io") "gets" [(.var "sep")]) (.send (.var "io") "gets" [(.var "sep"), (.var "limit")])))))) (.seq (.assign "to" (.send (.var "io") "pos" [])) (.seq (.ite (.andOp (.andOp (.andOp (.ivar "@pipe") (.notOp (.send (.ivar "@peer") "closed?" []))) (.binop .eq (.var "to") (.send (.var "io") "size" []))) (.orOp (.isA (.var "s") "NilClass") (.notOp (.andOp (.binop .eq (.var "sep") (.sym "__sr_unset")) (.send (.var "s") "end_with?" [(.str "\n")]))))) (.send .nil "%oom:reading a line that a pipe has not finished" []) .nil) (.seq (.ite (.var "s") (.seq (.send .self "__sr_fill" [(.var "to")]) (.ite (.send .self "__sr_whole_line?" [(.var "s"), (.var "sep"), (.var "limit")]) (.ivarSet "@lineno" (.binop .add (.ivar "@lineno") (.int 1))) .nil)) .nil) (.seq (.ivarSet "@pos" (.var "to")) (.send .self "__sr_as_text" [(.var "s")]))))))))))

/-- `class IO` の `def __sr_paragraph(io, limit)` -/
def IO.«__sr_paragraph» : MethodDef where
  name := "__sr_paragraph"
  params := ["io", "limit"]
  body := (.seq (.assign "s" .nil) (.seq (.whileLoop (.assign "x" (.send (.var "io") "gets" [])) (.seq (.ite (.andOp (.isA (.var "s") "NilClass") (.binop .eq (.var "x") (.str "\n"))) .nil (.assign "s" (.ite (.isA (.var "s") "NilClass") (.var "x") (.send (.interp [(.var "s"), (.var "x")]) "%str_new" [])))) (.ite (.andOp (.notOp (.isA (.var "s") "NilClass")) (.send (.var "s") "end_with?" [(.str "\n\n")])) (.brk .nil) .nil))) (.seq (.ite (.andOp (.andOp (.andOp (.isA (.var "limit") "Integer") (.notOp (.send (.var "limit") "negative?" []))) (.notOp (.isA (.var "s") "NilClass"))) (.binop .ge (.send (.var "s") "bytesize" []) (.var "limit"))) (.send .nil "%oom:a limit of a paragraph" []) .nil) (.seq (.assign "at" (.send (.var "io") "pos" [])) (.seq (.whileLoop (.binop .eq (.send (.var "io") "getbyte" []) (.int 10)) (.assign "at" (.send (.var "io") "pos" []))) (.seq (.send (.var "io") "seek" [(.var "at")]) (.var "s")))))))

/-- `class IO` の `def __sr_bytes_line(io, sep, limit)` -/
def IO.«__sr_bytes_line» : MethodDef where
  name := "__sr_bytes_line"
  params := ["io", "sep", "limit"]
  body := (.seq (.assign "n" (.ite (.isA (.var "sep") "Integer") (.var "sep") (.var "limit"))) (.seq (.assign "s" (.ite (.orOp (.binop .eq (.var "sep") (.sym "__sr_unset")) (.isA (.var "sep") "Integer")) (.send (.var "io") "gets" []) (.send (.var "io") "gets" [(.var "sep")]))) (.seq (.ite (.orOp (.orOp (.orOp (.isA (.var "s") "NilClass") (.notOp (.isA (.var "n") "Integer"))) (.send (.var "n") "negative?" [])) (.binop .le (.send (.var "s") "bytesize" []) (.var "n"))) (.ret (.var "s")) .nil) (.seq (.send (.var "io") "seek" [(.ivar "@pos")]) (.send (.var "io") "read" [(.var "n")])))))

/-- `class IO` の `def __sr_whole_line?(s, sep, limit)` -/
def IO.«__sr_whole_line?» : MethodDef where
  name := "__sr_whole_line?"
  params := ["s", "sep", "limit"]
  body := (.seq (.assign "n" (.ite (.isA (.var "sep") "Integer") (.var "sep") (.var "limit"))) (.seq (.ite (.orOp (.orOp (.orOp (.binop .eq (.var "n") (.sym "__sr_unset")) (.isA (.var "n") "NilClass")) (.binop .lt (.var "n") (.int 0))) (.binop .lt (.send (.var "s") "bytesize" []) (.var "n"))) (.ret (.bool true)) .nil) (.seq (.ite (.isA (.var "sep") "NilClass") (.ret (.bool false)) .nil) (.send (.var "s") "end_with?" [(.ite (.orOp (.isA (.var "sep") "Integer") (.binop .eq (.var "sep") (.sym "__sr_unset"))) (.str "\n") (.ite (.binop .eq (.var "sep") (.str "")) (.str "\n\n") (.var "sep")))]))))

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
  body := (.seq (.ite (.isA (.var "n") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.isA (.var "n") "String") (.raiseC "TypeError" (.str "no implicit conversion of String into Integer")) .nil) (.seq (.ite (.andOp (.isA (.var "n") "Integer") (.binop .lt (.send (.var "n") "abs" []) (.int 4611686018427387904))) .nil (.send .nil "%oom:a position of this kind" [])) (.seq (.send .self "__sr_seekable" []) (.seq (.ite (.send (.var "n") "negative?" []) (.send .nil "%oom:a system call error" []) .nil) (.send .self "__sr_move" [(.var "n")]))))))

/-- `class IO` の `def pid()` -/
def IO.«pid» : MethodDef where
  name := "pid"
  params := []
  body := (.seq (.send .self "__sr_open" []) .nil)

/-- `class IO` の `def inspect()` -/
def IO.«inspect» : MethodDef where
  name := "inspect"
  params := []
  body := (.seq (.ite (.ivar "@pipe") .nil (.ret (.ite (.ivar "@closed") (.send (.interp [(.str "#<File:"), (.call "Files__sr.shown" [(.ivar "@path")]), (.str " (closed)>")]) "%str_new" []) (.send (.interp [(.str "#<File:"), (.call "Files__sr.shown" [(.ivar "@path")]), (.str ">")]) "%str_new" [])))) (.seq (.ite (.ivar "@closed") .nil (.send .nil "%oom:the file descriptor of a pipe" [])) (.str "#<IO:(closed)>")))

/-- `class IO` -/
def «IO» : ClassDef where
  name := "IO"
  members := [.defn IO.«__sr_library», .defn IO.«initialize», .defn IO.«__sr_path», .defn IO.«__sr_taken», .defn IO.«__sr_open», .defn IO.«__sr_reading», .defn IO.«__sr_settle», .defn IO.«__sr_whole», .defn IO.«__sr_fill», .defn IO.«__sr_await», .defn IO.«__sr_as_text», .defn IO.«__sr_writing», .defn IO.«__sr_put», .defn IO.«write», .defn IO.«__sr_keeps», .defn IO.«close», .defn IO.«closed?», .defn IO.«__sr_length», .defn IO.«__sr_buffer», .defn IO.«__sr_give», .defn IO.«__sr_into», .defn IO.«read», .defn IO.«__sr_unreadable», .defn IO.«__sr_separated», .defn IO.«__sr_line», .defn IO.«__sr_paragraph», .defn IO.«__sr_bytes_line», .defn IO.«__sr_whole_line?», .defn IO.«each», .defn IO.«__sr_seekable», .defn IO.«__sr_move», .defn IO.«__sr_pos», .defn IO.«pid», .defn IO.«inspect»]
  includes := ["Enumerable"]

/-- `class File` の `def __sr_library()` -/
def File.«__sr_library» : MethodDef where
  name := "__sr_library"
  params := []
  body := .nil

/-- `class File` の `def self.open(path, mode = "r", perm = nil)` -/
def File.«self.open» : MethodDef where
  name := "open"
  params := ["path", "mode", "perm"]
  body := (.seq (.assign "f" (.call "Files__sr.open" [(.var "path"), (.var "mode"), .nil, (.var "perm")])) (.seq (.ite .blockGiven .nil (.ret (.var "f"))) (.ensure (.yield [(.var "f")]) (.send (.var "f") "close" []))))
  defaults := [(.str "r"), .nil]

/-- `class File` の `def self.read(path, n = nil, at = nil, options = nil)` -/
def File.«self.read» : MethodDef where
  name := "read"
  params := ["path", "n", "at", "options"]
  body := (.seq (.ite (.isA (.var "options") "NilClass") .nil (.send .nil "%oom:File.read with options of this kind" [])) (.call "File.__sr_read" [(.var "path"), (.var "n"), (.var "at"), .nil, (.str "r")]))
  defaults := [.nil, .nil, .nil]

/-- `class File` の `def self.__sr_read(path, n, at, encoding, mode)` -/
def File.«self.__sr_read» : MethodDef where
  name := "__sr_read"
  params := ["path", "n", "at", "encoding", "mode"]
  body := (.seq (.ite (.orOp (.isA (.var "at") "NilClass") (.isA (.var "at") "Integer")) .nil (.send .nil "%oom:reading from a place of this kind" [])) (.seq (.ite (.andOp (.var "at") (.send (.var "at") "negative?" [])) (.raiseC "ArgumentError" (.interp [(.str "negative offset "), (.var "at"), (.str " given")])) .nil) (.seq (.assign "f" (.call "Files__sr.open" [(.var "path"), (.var "mode"), (.var "encoding")])) (.seq (.ite (.var "at") (.send (.var "f") "__sr_pos" [(.var "at")]) .nil) (.seq (.assign "s" (.send (.var "f") "read" [(.var "n")])) (.seq (.send (.var "f") "close" []) (.var "s")))))))

/-- `class File` の `def self.delete(*paths)` -/
def File.«self.delete» : MethodDef where
  name := "delete"
  params := []
  body := (.seq (.sendBlock (.var "paths") "each" [] ["x"] ["x"] (.call "Files__sr.remove" [(.var "x")])) (.send (.var "paths") "size" []))
  rest := some "paths"

/-- `class File < IO` -/
def «File» : ClassDef where
  name := "File"
  members := [.defn File.«__sr_library», .writer "%frozen"]
  parent := some "IO"
  smethods := [File.«self.open», File.«self.read», File.«self.__sr_read», File.«self.delete»]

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

/-- `class Dir` -/
def «Dir» : ClassDef where
  name := "Dir"
  members := [.defn Dir.«__sr_library», .defn Dir.«initialize», .writer "%frozen"]

/-- `module Files__sr` の `def self.perm(x)` -/
def Files__sr.«self.perm» : MethodDef where
  name := "perm"
  params := ["x"]
  body := (.seq (.ite (.isA (.var "x") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion from nil to integer")) .nil) (.seq (.ite (.isA (.var "x") "String") (.raiseC "TypeError" (.str "no implicit conversion of String into Integer")) .nil) (.seq (.ite (.andOp (.andOp (.isA (.var "x") "Integer") (.binop .ge (.var "x") (.int 0))) (.binop .lt (.var "x") (.int 1024))) .nil (.send .nil "%oom:permissions of this kind" [])) (.var "x"))))

/-- `module Files__sr` の `def self.shown(s)` -/
def Files__sr.«self.shown» : MethodDef where
  name := "shown"
  params := ["s"]
  body := (.seq (.ite (.send (.var "s") "include?" [(.str "󰀀")]) (.send .nil "%oom:a path that contains a process number or the name of a temporary directory" []) .nil) (.var "s"))

/-- `module Files__sr` の `def self.string(x)` -/
def Files__sr.«self.string» : MethodDef where
  name := "string"
  params := ["x"]
  body := (.seq (.assign "s" (.send (.interp [(.var "x")]) "%str_new" [])) (.seq (.ite (.andOp (.send (.var "s") "include?" [(.str "__sr_")]) (.notOp (.isA (.var "x") "String"))) (.send .nil "%oom:the name of a class in a file" []) .nil) (.var "s")))

/-- `module Files__sr` の `def self.text(x)` -/
def Files__sr.«self.text» : MethodDef where
  name := "text"
  params := ["x"]
  body := (.seq (.ite (.andOp (.isA (.var "x") "String") (.send (.var "x") "include?" [(.str "\x00")])) (.raiseC "ArgumentError" (.str "path name contains null byte")) .nil) (.seq (.ite (.isA (.var "x") "String") (.ret (.var "x")) .nil) (.seq (.ite (.isA (.var "x") "File") (.ret (.send (.var "x") "__sr_path" [])) .nil) (.seq (.ite (.isA (.var "x") "NilClass") (.raiseC "TypeError" (.str "no implicit conversion of nil into String")) .nil) (.seq (.ite (.isA (.var "x") "Integer") (.raiseC "TypeError" (.str "no implicit conversion of Integer into String")) .nil) (.send .nil "%oom:a path that is not a String" []))))))

/-- `module Files__sr` の `def self.key(x)` -/
def Files__sr.«self.key» : MethodDef where
  name := "key"
  params := ["x"]
  body := (.seq (.assign "s" (.call "Files__sr.text" [(.var "x")])) (.seq (.ite (.orOp (.orOp (.send (.var "s") "empty?" []) (.send (.var "s") "start_with?" [(.str "~")])) (.send (.var "s") "start_with?" [(.str "|")])) (.send .nil "%oom:a path of this form" []) .nil) (.seq (.ite (.andOp (.notOp (.send (.var "s") "ascii_only?" [])) (.binop .eq (.send (.var "s") "encoding" []) (.send .nil "%conv" [(.str "%encoding"), (.str "ASCII-8BIT")]))) (.send .nil "%oom:a path of bytes" []) .nil) (.seq (.assign "parts" (.sendBlock (.send (.var "s") "%fresh" [(.str "split"), (.str "/")]) "reject" [] ["y"] ["y"] (.orOp (.send (.var "y") "empty?" []) (.binop .eq (.var "y") (.str "."))))) (.seq (.assign "top" (.ite (.send (.var "s") "start_with?" [(.str "/")]) (.str "") (.ite (.binop .eq (.send (.const "$__sr_cwd") "[]" [(.int 0)]) (.str "/")) (.str "") (.send (.const "$__sr_cwd") "[]" [(.int 0)])))) (.seq (.ite (.andOp (.send (.var "s") "start_with?" [(.str "/")]) (.binop .eq (.send (.var "parts") "[]" [(.int 0)]) (.str "󰀀cwd"))) (.seq (.assign "top" (.str ".")) (.assign "parts" (.send (.var "parts") "drop" [(.int 1)]))) .nil) (.seq (.ite (.send (.var "parts") "include?" [(.str "..")]) (.ret (.call "Files__sr.up" [(.var "top"), (.var "parts")])) .nil) (.seq (.ite (.send (.var "parts") "empty?" []) (.ret (.ite (.binop .eq (.var "top") (.str "")) (.str "/") (.var "top"))) .nil) (.send (.interp [(.var "top"), (.str "/"), (.send (.var "parts") "join" [(.str "/")])]) "%str_new" [])))))))))

/-- `module Files__sr` の `def self.up(top, parts)` -/
def Files__sr.«self.up» : MethodDef where
  name := "up"
  params := ["top", "parts"]
  body := (.seq (.assign "k" (.var "top")) (.seq (.sendBlock (.var "parts") "each" [] ["y"] ["y"] (.ite (.binop .eq (.var "y") (.str "..")) (.seq (.ite (.andOp (.send (.send (.const "$__sr_new_dirs") "[]" [(.int 0)]) "key?" [(.var "k")]) (.binop .eq (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]" [(.var "k")]) (.sym "dir"))) .nil (.send .nil "%oom:a path with .." [])) (.assign "k" (.call "Files__sr.parent" [(.var "k")]))) (.assign "k" (.send (.interp [(.var "k"), (.str "/"), (.var "y")]) "%str_new" [])))) (.var "k")))

/-- `module Files__sr` の `def self.at(x)` -/
def Files__sr.«self.at» : MethodDef where
  name := "at"
  params := ["x"]
  body := (.seq (.assign "d" (.call "Files__sr.state_of" [(.call "Files__sr.key" [(.var "x")])])) (.seq (.ite (.binop .eq (.var "d") (.sym "unknown")) (.send .nil "%oom:whether a file exists before the program writes it" []) .nil) (.seq (.ite (.orOp (.isA (.var "d") "NilClass") (.binop .eq (.var "d") (.sym "dir"))) .nil (.call "Files__sr.unslashed" [(.var "x")])) (.var "d"))))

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

/-- `module Files__sr` の `def self.state_of(k)` -/
def Files__sr.«self.state_of» : MethodDef where
  name := "state_of"
  params := ["k"]
  body := (.seq (.ite (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "key?" [(.var "k")]) (.ret (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]" [(.var "k")])) .nil) (.seq (.ite (.orOp (.orOp (.binop .eq (.var "k") (.str "/")) (.binop .eq (.var "k") (.str "."))) (.binop .eq (.var "k") (.str "/󰀀tmp"))) (.ret (.sym "dir")) .nil) (.seq (.ite (.binop .eq (.var "k") (.str "/dev/null")) (.ret (.sym "null")) .nil) (.seq (.assign "d" (.call "Files__sr.state_of" [(.call "Files__sr.parent" [(.var "k")])])) (.seq (.ite (.isA (.var "d") "NilClass") (.ret .nil) .nil) (.seq (.ite (.isA (.var "d") "FileData__sr") (.send .nil "%oom:a file inside a file" []) .nil) (.seq (.ite (.send (.send (.var "k") "[]" [(.send (.call "Files__sr.parent" [(.var "k")]) "size" []), (.send (.var "k") "size" [])]) "include?" [(.str "󰀀pid")]) (.ret .nil) .nil) (.ite (.send (.send (.const "$__sr_new_dirs") "[]" [(.int 0)]) "key?" [(.call "Files__sr.parent" [(.var "k")])]) .nil (.sym "unknown")))))))))

/-- `module Files__sr` の `def self.parent(k)` -/
def Files__sr.«self.parent» : MethodDef where
  name := "parent"
  params := ["k"]
  body := (.seq (.assign "i" (.send (.var "k") "rindex" [(.str "/")])) (.ite (.send (.var "i") "zero?" []) (.str "/") (.send (.var "k") "[]" [(.int 0), (.var "i")])))

/-- `module Files__sr` の `def self.__sr_failed(words, at, path)` -/
def Files__sr.«self.__sr_failed» : MethodDef where
  name := "__sr_failed"
  params := ["words", "at", "path"]
  body := (.seq (.assign "t" (.call "Files__sr.text" [(.var "path")])) (.seq (.ite (.send (.const "$__sr_error_texts") "[]" [(.int 0)]) (.call "Files__sr.shown" [(.var "t")]) .nil) (.send (.interp [(.var "words"), (.str " @ "), (.var "at"), (.str " - "), (.var "t")]) "%str_new" [])))

/-- `module Files__sr` の `def self.mode(m)` -/
def Files__sr.«self.mode» : MethodDef where
  name := "mode"
  params := ["m"]
  body := (.seq (.ite (.isA (.var "m") "Integer") (.ret (.call "Files__sr.flags" [(.var "m")])) .nil) (.seq (.ite (.isA (.var "m") "String") .nil (.raiseC "TypeError" (.interp [(.str "no implicit conversion of "), (.send .nil "%conv" [(.str "%class"), (.var "m")]), (.str " into String")]))) (.seq (.masgn [(.var "name"), (.var "enc")] [(.send (.var "m") "%fresh" [(.str "split"), (.str ":"), (.int 2)])]) (.seq (.ite (.isA (.var "name") "NilClass") (.assign "name" (.str "")) .nil) (.seq (.assign "b" (.send (.var "name") "[]" [(.int 0), (.int 1)])) (.seq (.assign "rest" (.orOp (.send (.var "name") "[]" [(.int 1), (.send (.var "name") "size" [])]) (.str ""))) (.seq (.ite (.andOp (.send (.arr [(.str "r"), (.str "w"), (.str "a")]) "include?" [(.var "b")]) (.send (.send (.var "rest") "delete" [(.str "+btx")]) "empty?" [])) .nil (.raiseC "ArgumentError" (.interp [(.str "invalid access mode "), (.var "m")]))) (.seq (.ite (.send (.arr [(.str ""), (.str "+"), (.str "b"), (.str "t"), (.str "+b"), (.str "b+"), (.str "+t"), (.str "t+")]) "include?" [(.var "rest")]) .nil (.send .nil "%oom:File.open with this mode" [])) (.seq (.assign "both" (.send (.var "rest") "include?" [(.str "+")])) (.arr [(.orOp (.binop .eq (.var "b") (.str "r")) (.var "both")), (.orOp (.binop .ne (.var "b") (.str "r")) (.var "both")), (.binop .eq (.var "b") (.str "w")), (.binop .eq (.var "b") (.str "a")), (.binop .ne (.var "b") (.str "r")), (.send (.var "rest") "include?" [(.str "b")]), (.var "enc")]))))))))))

/-- `module Files__sr` の `def self.flags(m)` -/
def Files__sr.«self.flags» : MethodDef where
  name := "flags"
  params := ["m"]
  body := (.seq (.ite (.andOp (.send (.send (.var "m") "&" [(.send (.send (.send (.send (.int 3) "|" [(.int 64)]) "|" [(.int 512)]) "|" [(.int 1024)]) "~" [])]) "zero?" []) (.binop .lt (.send (.var "m") "&" [(.int 3)]) (.int 3))) .nil (.send .nil "%oom:File.open with these flags" [])) (.arr [(.binop .ne (.send (.var "m") "&" [(.int 3)]) (.int 1)), (.binop .ne (.send (.var "m") "&" [(.int 3)]) (.int 0)), (.binop .ne (.send (.var "m") "&" [(.int 512)]) (.int 0)), (.binop .ne (.send (.var "m") "&" [(.int 1024)]) (.int 0)), (.binop .ne (.send (.var "m") "&" [(.int 64)]) (.int 0)), (.bool false), .nil]))

/-- `module Files__sr` の `def self.binary?(enc)` -/
def Files__sr.«self.binary?» : MethodDef where
  name := "binary?"
  params := ["enc"]
  body := (.seq (.ite (.isA (.var "enc") "NilClass") (.ret (.bool false)) .nil) (.seq (.ite (.orOp (.isA (.var "enc") "String") (.send (.send .nil "%conv" [(.str "%class_const"), (.str "Encoding")]) "===" [(.var "enc")])) .nil (.send .nil "%oom:an encoding of this kind" [])) (.seq (.assign "s" (.send (.interp [(.var "enc")]) "%fresh" [(.str "downcase")])) (.seq (.ite (.orOp (.binop .eq (.var "s") (.str "utf-8")) (.binop .eq (.var "s") (.str "utf-8:utf-8"))) (.ret (.bool false)) .nil) (.seq (.ite (.send (.arr [(.str "binary"), (.str "ascii-8bit"), (.str "binary:utf-8"), (.str "ascii-8bit:utf-8")]) "include?" [(.var "s")]) .nil (.send .nil "%oom:reading a file in this encoding" [])) (.bool true))))))

/-- `module Files__sr` の `def self.open(x, m, enc, perm = nil)` -/
def Files__sr.«self.open» : MethodDef where
  name := "open"
  params := ["x", "m", "enc", "perm"]
  body := (.seq (.assign "k" (.call "Files__sr.key" [(.var "x")])) (.seq (.assign "fresh" (.andOp (.andOp (.isA (.var "m") "String") (.send (.var "m") "start_with?" [(.str "w")])) (.binop .eq (.send (.send (.send (.var "m") "%fresh" [(.str "split"), (.str ":"), (.int 2)]) "[]" [(.int 0)]) "count" [(.str "x")]) (.int 1)))) (.seq (.ite (.var "fresh") (.assign "m" (.send (.var "m") "%fresh" [(.str "sub"), (.str "x"), (.str "")])) .nil) (.seq (.ite (.isA (.var "m") "Integer") (.seq (.assign "fresh" (.binop .eq (.send (.var "m") "&" [(.int 192)]) (.int 192))) (.assign "m" (.send (.var "m") "&" [(.send (.send (.int 128) "|" [(.int 1052672)]) "~" [])]))) .nil) (.seq (.masgn [(.var "reads"), (.var "writes"), (.var "trunc"), (.var "appends"), (.var "create"), (.var "bin"), (.var "enc2")] [(.call "Files__sr.mode" [(.var "m")])]) (.seq (.assign "bin" (.orOp (.call "Files__sr.binary?" [(.orOp (.var "enc") (.var "enc2"))]) (.andOp (.andOp (.var "bin") (.isA (.var "enc") "NilClass")) (.isA (.var "enc2") "NilClass")))) (.seq (.ite (.isA (.var "perm") "NilClass") .nil (.assign "perm" (.call "Files__sr.perm" [(.var "perm")]))) (.seq (.assign "d" (.call "Files__sr.state_of" [(.var "k")])) (.seq (.assign "first" (.andOp (.andOp (.andOp (.binop .eq (.var "d") (.sym "unknown")) (.var "trunc")) (.var "create")) (.notOp (.var "fresh")))) (.seq (.assign "d" (.ite (.var "first") .nil (.call "Files__sr.at" [(.var "x")]))) (.seq (.ite (.andOp (.var "fresh") (.var "d")) (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.isA (.var "d") "NilClass") (.call "Files__sr.unslashed" [(.var "x")]) .nil) (.seq (.ite (.binop .eq (.var "d") (.sym "null")) (.seq (.assign "d" (.new "FileData__sr" [])) (.send (.var "d") "__sr_discard" [])) .nil) (.seq (.ite (.andOp (.binop .eq (.var "d") (.sym "dir")) (.var "writes")) (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.binop .eq (.var "d") (.sym "dir")) (.seq (.assign "d" (.new "FileData__sr" [])) (.send (.var "d") "__sr_folder" [])) (.ite (.isA (.var "d") "NilClass") (.seq (.ite (.orOp (.notOp (.var "create")) (.isA (.call "Files__sr.state_of" [(.call "Files__sr.parent" [(.var "k")])]) "NilClass")) (.send .nil "%oom:a system call error" []) .nil) (.seq (.assign "d" (.new "FileData__sr" [])) (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]=" [(.var "k"), (.var "d")]))) (.ite (.andOp (.var "trunc") (.notOp (.send (.var "d") "null" []))) (.seq (.ite (.send (.var "d") "writer" []) (.send .nil "%oom:emptying a file that has writes not yet flushed" []) .nil) (.send (.var "d") "resize" [(.int 0)])) .nil))) (.seq (.assign "f" (.new "File" [(.var "d"), (.call "Files__sr.text" [(.var "x")]), (.var "reads"), (.var "writes"), (.var "appends"), (.var "bin"), (.bool false)])) (.var "f")))))))))))))))))
  defaults := [.nil]

/-- `module Files__sr` の `def self.remove(x)` -/
def Files__sr.«self.remove» : MethodDef where
  name := "remove"
  params := ["x"]
  body := (.seq (.assign "d" (.call "Files__sr.at" [(.var "x")])) (.seq (.ite (.isA (.var "d") "NilClass") (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.isA (.var "d") "FileData__sr") .nil (.send .nil "%oom:deleting something that is not a file with File.delete" [])) (.send (.send (.const "$__sr_files") "[]" [(.int 0)]) "[]=" [(.call "Files__sr.key" [(.var "x")]), .nil]))))

/-- `module Files__sr` の `def self.separator(sep, limit)` -/
def Files__sr.«self.separator» : MethodDef where
  name := "separator"
  params := ["sep", "limit"]
  body := (.seq (.ite (.andOp (.andOp (.isA (.var "sep") "Symbol") (.binop .ne (.var "sep") (.sym "__sr_unset"))) (.binop .eq (.var "limit") (.sym "__sr_unset"))) (.raiseC "TypeError" (.str "no implicit conversion of Symbol into Integer")) .nil) (.seq (.ite (.andOp (.isA (.var "sep") "Integer") (.binop .ne (.var "limit") (.sym "__sr_unset"))) (.raiseC "TypeError" (.str "no implicit conversion of Integer into String")) .nil) (.ite (.andOp (.orOp (.orOp (.orOp (.binop .eq (.var "sep") (.sym "__sr_unset")) (.isA (.var "sep") "NilClass")) (.isA (.var "sep") "String")) (.isA (.var "sep") "Integer")) (.orOp (.orOp (.binop .eq (.var "limit") (.sym "__sr_unset")) (.isA (.var "limit") "NilClass")) (.isA (.var "limit") "Integer"))) .nil (.send .nil "%oom:a line separator or a limit of this kind" []))))

/-- `module Files__sr` の `def self.dir_key(x, at)` -/
def Files__sr.«self.dir_key» : MethodDef where
  name := "dir_key"
  params := ["x", "at"]
  body := (.seq (.assign "d" (.call "Files__sr.at" [(.var "x")])) (.seq (.ite (.isA (.var "d") "NilClass") (.send .nil "%oom:a system call error" []) .nil) (.seq (.ite (.isA (.var "d") "FileData__sr") (.send .nil "%oom:a system call error" []) .nil) (.seq (.assign "k" (.call "Files__sr.key" [(.var "x")])) (.seq (.ite (.binop .eq (.var "at") (.str "chdir_path")) (.ret (.var "k")) .nil) (.seq (.ite (.orOp (.binop .ne (.var "d") (.sym "dir")) (.notOp (.send (.send (.const "$__sr_new_dirs") "[]" [(.int 0)]) "key?" [(.var "k")]))) (.send .nil "%oom:the files of a directory that the program did not make" []) .nil) (.var "k")))))))

/-- `module Files__sr` -/
def «Files__sr» : ClassDef where
  name := "Files__sr"
  members := []
  isModule := true
  smethods := [Files__sr.«self.perm», Files__sr.«self.shown», Files__sr.«self.string», Files__sr.«self.text», Files__sr.«self.key», Files__sr.«self.up», Files__sr.«self.at», Files__sr.«self.unslashed», Files__sr.«self.slashed?», Files__sr.«self.state_of», Files__sr.«self.parent», Files__sr.«self.__sr_failed», Files__sr.«self.mode», Files__sr.«self.flags», Files__sr.«self.binary?», Files__sr.«self.open», Files__sr.«self.remove», Files__sr.«self.separator», Files__sr.«self.dir_key»]

/-- `def write_log(path, fails)` -/
def «write_log» : MethodDef where
  name := "write_log"
  params := ["path", "fails"]
  body := (.seq (.assign "log" .nil) (.seq (.rescue (.callBlock "File.open" [(.var "path"), (.str "w")] ["f"] ["f"] (.seq (.assign "log" (.var "f")) (.seq (.send (.var "f") "write" [(.str "start\n")]) (.seq (.ite (.var "fails") (.raiseV (.str "stopped")) .nil) (.send (.var "f") "write" [(.str "done\n")]))))) [{ classes := ["RuntimeError"], var := none }] [.nil]) (.arr [(.send (.var "log") "closed?" []), (.call "File.read" [(.var "path")])])))

/-- `tests/programs/close_on_error.rb` のプログラム全体。 -/
def program : Program := [
  .expr (.seq (.constSet "$__sr_files" (.arr [.nil])) (.seq (.constSet "$__sr_new_dirs" (.arr [.nil])) (.seq (.constSet "$__sr_dirs" (.arr [.nil])) (.seq (.constSet "$__sr_cwd" (.arr [.nil])) (.seq (.constSet "$__sr_error_texts" (.arr [.nil])) (.send (.const "$__sr_files") "[]=" [(.int 0), (.hash [.nil])])))))),
  .expr (.send (.const "$__sr_new_dirs") "[]=" [(.int 0), (.hash [.nil])]),
  .expr (.send (.const "$__sr_dirs") "[]=" [(.int 0), (.int 0)]),
  .expr (.send (.const "$__sr_cwd") "[]=" [(.int 0), (.str ".")]),
  .expr (.send (.const "$__sr_error_texts") "[]=" [(.int 0), (.bool false)]),
  .classDef «FileData__sr»,
  .classDef «IO»,
  .classDef «File»,
  .classDef «Dir»,
  .classDef «Files__sr»,
  .defn «write_log»,
  .expr (.assign "path" (.send (.interp [(.str "/tmp/close_on_error_"), (.str "󰀀pid"), (.str ".log")]) "%str_new" [])),
  .expr (.pOut [(.call "write_log" [(.var "path"), (.bool false)])]),
  .expr (.pOut [(.call "write_log" [(.var "path"), (.bool true)])]),
  .expr (.call "File.delete" [(.var "path")])]

end SpinelSem.FromRuby.CloseOnError

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.CloseOnError.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def __sr_library()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_library_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«__sr_library».body = FileData__sr.«__sr_library» call := by
  simp only [CloseOnError.FileData__sr.«__sr_library», FileData__sr.«__sr_library», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def initialize()` を翻訳した Lean のコード。 -/
def FileData__sr.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@io" (← newObj call "StringIO" [← dispatch call (← strLit "") "%str_new" []])
  let _ ← ivarSet "@writer" .nil
  let _ ← ivarSet "@version" (← lit 0)
  let _ ← ivarSet "@null" (.bool false)
  ivarSet "@folder" (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«initialize_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«initialize».body = FileData__sr.«initialize» call := by
  simp only [CloseOnError.FileData__sr.«initialize», FileData__sr.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def null()` を翻訳した Lean のコード。 -/
def FileData__sr.«null» (call : Callee) : RubyM Value := do
  ivar "@null"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«null_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«null».body = FileData__sr.«null» call := by
  simp only [CloseOnError.FileData__sr.«null», FileData__sr.«null», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def __sr_discard()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_discard» (call : Callee) : RubyM Value := do
  ivarSet "@null" (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_discard_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«__sr_discard».body = FileData__sr.«__sr_discard» call := by
  simp only [CloseOnError.FileData__sr.«__sr_discard», FileData__sr.«__sr_discard», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def io()` を翻訳した Lean のコード。 -/
def FileData__sr.«io» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@folder").truthy then (do
      dispatch call .nil "%oom:reading a directory as a file in this way" []
    ) else (do
      pure .nil
    )
  ivar "@io"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«io_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«io».body = FileData__sr.«io» call := by
  simp only [CloseOnError.FileData__sr.«io», FileData__sr.«io», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def __sr_folder()` を翻訳した Lean のコード。 -/
def FileData__sr.«__sr_folder» (call : Callee) : RubyM Value := do
  ivarSet "@folder" (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«__sr_folder_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«__sr_folder».body = FileData__sr.«__sr_folder» call := by
  simp only [CloseOnError.FileData__sr.«__sr_folder», FileData__sr.«__sr_folder», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def folder()` を翻訳した Lean のコード。 -/
def FileData__sr.«folder» (call : Callee) : RubyM Value := do
  ivar "@folder"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«folder_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«folder».body = FileData__sr.«folder» call := by
  simp only [CloseOnError.FileData__sr.«folder», FileData__sr.«folder», denote_unfold] <;> rfl

/-- `class FileData__sr` の `def resize(n)` を翻訳した Lean のコード。 -/
def FileData__sr.«resize» (call : Callee) : RubyM Value := do
  if (← binop .gt (← var "n") (← dispatch call (← ivar "@io") "size" [])).truthy then
    let _ ← dispatch call (← ivar "@io") "seek" [← dispatch call (← ivar "@io") "size" []]
    dispatch call (← ivar "@io") "write" [← dispatch call (← binop .mul (← strLit "\x00") (← binop .sub (← var "n") (← dispatch call (← ivar "@io") "size" []))) "%str_new" []]
  else
    if (← binop .lt (← var "n") (← dispatch call (← ivar "@io") "size" [])).truthy then
      let _ ← dispatch call (← ivar "@io") "truncate" [← var "n"]
      dispatch call (← selfVal) "changed" []
    else
      pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«resize_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«resize».body = FileData__sr.«resize» call := by
  simp only [CloseOnError.FileData__sr.«resize», FileData__sr.«resize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def writer()` を翻訳した Lean のコード。 -/
def FileData__sr.«writer» (call : Callee) : RubyM Value := do
  ivar "@writer"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«writer_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«writer».body = FileData__sr.«writer» call := by
  simp only [CloseOnError.FileData__sr.«writer», FileData__sr.«writer», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def hold(h)` を翻訳した Lean のコード。 -/
def FileData__sr.«hold» (call : Callee) : RubyM Value := do
  ivarSet "@writer" (← var "h")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«hold_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«hold».body = FileData__sr.«hold» call := by
  simp only [CloseOnError.FileData__sr.«hold», FileData__sr.«hold», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def version()` を翻訳した Lean のコード。 -/
def FileData__sr.«version» (call : Callee) : RubyM Value := do
  ivar "@version"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«version_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«version».body = FileData__sr.«version» call := by
  simp only [CloseOnError.FileData__sr.«version», FileData__sr.«version», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class FileData__sr` の `def changed()` を翻訳した Lean のコード。 -/
def FileData__sr.«changed» (call : Callee) : RubyM Value := do
  ivarSet "@version" (← binop .add (← ivar "@version") (← lit 1))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem FileData__sr.«changed_eq» (call : Callee) : denote call CloseOnError.FileData__sr.«changed».body = FileData__sr.«changed» call := by
  simp only [CloseOnError.FileData__sr.«changed», FileData__sr.«changed», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_library()` を翻訳した Lean のコード。 -/
def IO.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_library_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_library».body = IO.«__sr_library» call := by
  simp only [CloseOnError.IO.«__sr_library», IO.«__sr_library», denote_unfold] <;> rfl

/-- `class IO` の `def initialize(data, path, reads, writes, appends, binary, pipe)` を翻訳した Lean のコード。 -/
def IO.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@data" (← var "data")
  let _ ← ivarSet "@path" (← (if (← isAM "String" (← var "path")).truthy then (do dispatch call (← interp [← var "path"]) "%str_new" []) else (do var "path")))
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
theorem IO.«initialize_eq» (call : Callee) : denote call CloseOnError.IO.«initialize».body = IO.«initialize» call := by
  simp only [CloseOnError.IO.«initialize», IO.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_path()` を翻訳した Lean のコード。 -/
def IO.«__sr_path» (call : Callee) : RubyM Value := do
  ivar "@path"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_path_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_path».body = IO.«__sr_path» call := by
  simp only [CloseOnError.IO.«__sr_path», IO.«__sr_path», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_taken()` を翻訳した Lean のコード。 -/
def IO.«__sr_taken» (call : Callee) : RubyM Value := do
  if (← binop .gt (← ivar "@ahead") (← ivar "@pos")).truthy then
    ivar "@ahead"
  else
    ivar "@pos"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_taken_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_taken».body = IO.«__sr_taken» call := by
  simp only [CloseOnError.IO.«__sr_taken», IO.«__sr_taken», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_open()` を翻訳した Lean のコード。 -/
def IO.«__sr_open» (call : Callee) : RubyM Value := do
  if (← ivar "@closed").truthy then
    raiseCM "IOError" (← strLit "closed stream")
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_open_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_open».body = IO.«__sr_open» call := by
  simp only [CloseOnError.IO.«__sr_open», IO.«__sr_open», denote_unfold] <;> rfl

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
  let _ ← if (← andM (do binop .gt (← ivar "@ahead") (← ivar "@pos")) (do binop .ne (← ivar "@version") (← dispatch call (← ivar "@data") "version" []))).truthy then (do
      dispatch call .nil "%oom:reading a file that was changed after a part of it was read ahead" []
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← dispatch call (← ivar "@data") "io" []) "seek" [← ivar "@pos"]
  dispatch call (← ivar "@data") "io" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_reading_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_reading».body = IO.«__sr_reading» call := by
  simp only [CloseOnError.IO.«__sr_reading», IO.«__sr_reading», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_settle()` を翻訳した Lean のコード。 -/
def IO.«__sr_settle» (call : Callee) : RubyM Value := do
  if (← dispatch call .nil "%conv" [← strLit "%same", ← dispatch call (← ivar "@data") "writer" [], ← selfVal]).truthy then
    dispatch call (← ivar "@data") "hold" [.nil]
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_settle_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_settle».body = IO.«__sr_settle» call := by
  simp only [CloseOnError.IO.«__sr_settle», IO.«__sr_settle», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_whole()` を翻訳した Lean のコード。 -/
def IO.«__sr_whole» (call : Callee) : RubyM Value := do
  let _ ← assign "io" (← dispatch call (← selfVal) "__sr_reading" [])
  let _ ← if (← andM (do ivar "@pipe") (do notM (← dispatch call (← ivar "@peer") "closed?" []))).truthy then (do
      dispatch call .nil "%oom:reading a pipe to the end before its writer is closed" []
    ) else (do
      pure .nil
    )
  var "io"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_whole_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_whole».body = IO.«__sr_whole» call := by
  simp only [CloseOnError.IO.«__sr_whole», IO.«__sr_whole», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_fill(to)` を翻訳した Lean のコード。 -/
def IO.«__sr_fill» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .le (← ivar "@ahead") (← ivar "@pos")).truthy then (do
      ivarSet "@version" (← dispatch call (← ivar "@data") "version" [])
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .lt (← ivar "@ahead") (← ivar "@pos")).truthy then (do
      ivarSet "@ahead" (← ivar "@pos")
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_await" [← var "to", ← orM (do binop .lt (← ivar "@ahead") (← var "to")) (do binop .eq (← ivar "@ahead") (← ivar "@pos"))]
  let _ ← assign "n" (← dispatch call (← dispatch call (← ivar "@data") "io" []) "size" [])
  whileM (do orM (do binop .lt (← ivar "@ahead") (← var "to")) (do andM (do binop .eq (← ivar "@ahead") (← ivar "@pos")) (do binop .lt (← ivar "@ahead") (← var "n")))) (do
    ivarSet "@ahead" (← (if (← binop .gt (← binop .add (← ivar "@ahead") (← lit 8192)) (← var "n")).truthy then (do var "n") else (do binop .add (← ivar "@ahead") (← lit 8192))))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_fill_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_fill».body = IO.«__sr_fill» call := by
  simp only [CloseOnError.IO.«__sr_fill», IO.«__sr_fill», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_await(to, more)` を翻訳した Lean のコード。 -/
def IO.«__sr_await» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_await_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_await».body = IO.«__sr_await» call := by
  simp only [CloseOnError.IO.«__sr_await», IO.«__sr_await», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_as_text(s)` を翻訳した Lean のコード。 -/
def IO.«__sr_as_text» (call : Callee) : RubyM Value := do
  if (← andM (do ivar "@binary") (do var "s")).truthy then
    dispatch call (← var "s") "b" []
  else
    var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_as_text_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_as_text».body = IO.«__sr_as_text» call := by
  simp only [CloseOnError.IO.«__sr_as_text», IO.«__sr_as_text», denote_unfold] <;> rfl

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
theorem IO.«__sr_writing_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_writing».body = IO.«__sr_writing» call := by
  simp only [CloseOnError.IO.«__sr_writing», IO.«__sr_writing», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_put(s)` を翻訳した Lean のコード。 -/
def IO.«__sr_put» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do dispatch call (← ivar "@data") "null" []) (do dispatch call (← var "s") "empty?" [])).truthy then (do
      returnM (← dispatch call (← var "s") "bytesize" [])
    ) else (do
      pure .nil
    )
  let _ ← assign "io" (← dispatch call (← ivar "@data") "io" [])
  let _ ← assign "at" (← (if (← orM (do ivar "@appends") (do ivar "@pipe")).truthy then (do dispatch call (← var "io") "size" []) else (do ivar "@pos")))
  let _ ← if (← binop .lt (← var "at") (← dispatch call (← var "io") "size" [])).truthy then (do
      dispatch call (← ivar "@data") "changed" []
    ) else (do
      if (← binop .gt (← var "at") (← dispatch call (← var "io") "size" [])).truthy then
        let _ ← dispatch call (← var "io") "seek" [← dispatch call (← var "io") "size" []]
        dispatch call (← var "io") "write" [← dispatch call (← binop .mul (← strLit "\x00") (← binop .sub (← var "at") (← dispatch call (← var "io") "size" []))) "%str_new" []]
      else
        pure .nil
    )
  let _ ← dispatch call (← var "io") "seek" [← var "at"]
  let _ ← assign "n" (← dispatch call (← var "io") "write" [← var "s"])
  let _ ← ivarSet "@pos" (← dispatch call (← var "io") "pos" [])
  let _ ← if (← andM (do ivar "@pipe") (do binop .gt (← binop .sub (← dispatch call (← var "io") "size" []) (← dispatch call (← ivar "@peer") "__sr_taken" [])) (← lit 32768))).truthy then (do
      dispatch call .nil "%oom:writing so much to a pipe that the program may stop" []
    ) else (do
      pure .nil
    )
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_put_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_put».body = IO.«__sr_put» call := by
  simp only [CloseOnError.IO.«__sr_put», IO.«__sr_put», denote_unfold] <;> rfl

/-- `class IO` の `def write(*xs)` を翻訳した Lean のコード。 -/
def IO.«write» (call : Callee) : RubyM Value := do
  let _ ← assign "xs" (← sendBlock call (← var "xs") "map" [] (blockM ["x"] ["x"] (do
    call "Files__sr.string" [← var "x"]
  )))
  let _ ← if (← andM (do binop .eq (← dispatch call (← var "xs") "size" []) (← lit 1)) (do dispatch call (← dispatch call (← var "xs") "[]" [← lit 0]) "empty?" [])).truthy then (do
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
theorem IO.«write_eq» (call : Callee) : denote call CloseOnError.IO.«write».body = IO.«write» call := by
  simp only [CloseOnError.IO.«write», IO.«write», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_keeps()` を翻訳した Lean のコード。 -/
def IO.«__sr_keeps» (call : Callee) : RubyM Value := do
  if (← andM (do ivar "@pipe") (do binop .gt (← ivar "@ahead") (← ivar "@pos"))).truthy then
    dispatch call .nil "%oom:moving in a pipe after a part of it was read ahead" []
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_keeps_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_keeps».body = IO.«__sr_keeps» call := by
  simp only [CloseOnError.IO.«__sr_keeps», IO.«__sr_keeps», denote_unfold] <;> rfl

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
theorem IO.«close_eq» (call : Callee) : denote call CloseOnError.IO.«close».body = IO.«close» call := by
  simp only [CloseOnError.IO.«close», IO.«close», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def closed?()` を翻訳した Lean のコード。 -/
def IO.«closed?» (call : Callee) : RubyM Value := do
  ivar "@closed"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«closed?_eq» (call : Callee) : denote call CloseOnError.IO.«closed?».body = IO.«closed?» call := by
  simp only [CloseOnError.IO.«closed?», IO.«closed?», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_length(n, negative)` を翻訳した Lean のコード。 -/
def IO.«__sr_length» (call : Callee) : RubyM Value := do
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
  let _ ← if (← andM (do isAM "Integer" (← var "n")) (do binop .lt (← dispatch call (← var "n") "abs" []) (← lit 4611686018427387904))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:reading with a length of this kind" []
    )
  if (← dispatch call (← var "n") "negative?" []).truthy then
    raiseCM "ArgumentError" (← interp [← var "negative"])
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_length_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_length».body = IO.«__sr_length» call := by
  simp only [CloseOnError.IO.«__sr_length», IO.«__sr_length», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_buffer(buf)` を翻訳した Lean のコード。 -/
def IO.«__sr_buffer» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "buf")).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "String" (← var "buf")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:reading into a value that is not a String" []
    )
  dispatch call (← var "buf") "replace" [← var "buf"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_buffer_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_buffer».body = IO.«__sr_buffer» call := by
  simp only [CloseOnError.IO.«__sr_buffer», IO.«__sr_buffer», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_give(s, buf)` を翻訳した Lean のコード。 -/
def IO.«__sr_give» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "buf")).truthy then (do
      returnM (← var "s")
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_into" [← var "buf", ← var "s"]
  if (← var "s").truthy then
    var "buf"
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_give_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_give».body = IO.«__sr_give» call := by
  simp only [CloseOnError.IO.«__sr_give», IO.«__sr_give», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_into(buf, s)` を翻訳した Lean のコード。 -/
def IO.«__sr_into» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "__sr_buffer" [← var "buf"]
  let _ ← assign "t" (← orM (do var "s") (do strLit ""))
  dispatch call (← var "buf") "replace" [← (if (← dispatch call (← var "t") "ascii_only?" []).truthy then (do dispatch call (← binop .add (← var "buf") (← var "t")) "byteslice" [← dispatch call (← var "buf") "bytesize" [], ← dispatch call (← var "t") "bytesize" []]) else (do dispatch call (← dispatch call (← var "t") "dup" []) "force_encoding" [← dispatch call (← var "buf") "encoding" []]))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_into_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_into».body = IO.«__sr_into» call := by
  simp only [CloseOnError.IO.«__sr_into», IO.«__sr_into», denote_unfold] <;> rfl

/-- `class IO` の `def read(n = nil, buf = nil)` を翻訳した Lean のコード。 -/
def IO.«read» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do dispatch call (← ivar "@data") "folder" []) (do isAM "NilClass" (← var "buf"))).truthy then (do
      dispatch call (← selfVal) "__sr_unreadable" [← var "n"]
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "n")).truthy then (do
      let _ ← assign "s" (← dispatch call (← dispatch call (← selfVal) "__sr_whole" []) "read" [])
      let _ ← ivarSet "@pos" (← dispatch call (← dispatch call (← ivar "@data") "io" []) "pos" [])
      let _ ← ivarSet "@ahead" (← lit 0)
      returnM (← dispatch call (← selfVal) "__sr_give" [← dispatch call (← selfVal) "__sr_as_text" [← var "s"], ← var "buf"])
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_length" [← var "n", ← dispatch call (← interp [← strLit "negative length ", ← var "n", ← strLit " given"]) "%str_new" []]
  let _ ← dispatch call (← selfVal) "__sr_buffer" [← var "buf"]
  let _ ← assign "io" (← dispatch call (← selfVal) "__sr_reading" [])
  let _ ← if (← andM (do andM (do ivar "@pipe") (do notM (← dispatch call (← ivar "@peer") "closed?" []))) (do binop .lt (← binop .sub (← dispatch call (← var "io") "size" []) (← ivar "@pos")) (← var "n"))).truthy then (do
      dispatch call .nil "%oom:reading more than a pipe has before its writer is closed" []
    ) else (do
      pure .nil
    )
  let _ ← if (← dispatch call (← var "n") "zero?" []).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_give" [← dispatch call (← strLit "") "b" [], ← var "buf"])
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_await" [← binop .add (← ivar "@pos") (← var "n"), (.bool false)]
  let _ ← if (← andM (do binop .gt (← ivar "@ahead") (← ivar "@pos")) (do binop .gt (← binop .add (← ivar "@pos") (← var "n")) (← ivar "@ahead"))).truthy then (do
      dispatch call (← selfVal) "__sr_fill" [← (if (← binop .gt (← binop .add (← ivar "@pos") (← var "n")) (← dispatch call (← var "io") "size" [])).truthy then (do dispatch call (← var "io") "size" []) else (do binop .add (← ivar "@pos") (← var "n")))]
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← dispatch call (← var "io") "read" [← var "n"])
  let _ ← ivarSet "@pos" (← dispatch call (← var "io") "pos" [])
  dispatch call (← selfVal) "__sr_give" [← var "s", ← var "buf"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«read_eq» (call : Callee) : denote call CloseOnError.IO.«read».body = IO.«read» call := by
  simp only [CloseOnError.IO.«read», IO.«read», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_unreadable(n)` を翻訳した Lean のコード。 -/
def IO.«__sr_unreadable» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "__sr_open" []
  let _ ← if (← orM (do isAM "NilClass" (← var "n")) (do andM (do isAM "Integer" (← var "n")) (do dispatch call (← var "n") "positive?" []))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:reading a directory with values of this kind" []
    )
  dispatch call .nil "%oom:a system call error" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_unreadable_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_unreadable».body = IO.«__sr_unreadable» call := by
  simp only [CloseOnError.IO.«__sr_unreadable», IO.«__sr_unreadable», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_separated(sep)` を翻訳した Lean のコード。 -/
def IO.«__sr_separated» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do notM (← isAM "String" (← var "sep"))) (do dispatch call (← var "sep") "ascii_only?" [])).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "__sr_open" []
  let _ ← assign "bytes" (← binop .eq (← dispatch call (← var "sep") "encoding" []) (← dispatch call .nil "%conv" [← strLit "%encoding", ← strLit "ASCII-8BIT"]))
  if (← binop .ne (← (if (← ivar "@binary").truthy then (do pure (.bool true)) else (do pure (.bool false)))) (← var "bytes")).truthy then
    raiseCM "ArgumentError" (← interp [← strLit "encoding mismatch: ", ← (if (← ivar "@binary").truthy then (do strLit "ASCII-8BIT") else (do strLit "UTF-8")), ← strLit " IO with ", ← (if (← var "bytes").truthy then (do strLit "ASCII-8BIT") else (do strLit "UTF-8")), ← strLit " RS"])
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_separated_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_separated».body = IO.«__sr_separated» call := by
  simp only [CloseOnError.IO.«__sr_separated», IO.«__sr_separated», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_line(sep, limit)` を翻訳した Lean のコード。 -/
def IO.«__sr_line» (call : Callee) : RubyM Value := do
  let _ ← call "Files__sr.separator" [← var "sep", ← var "limit"]
  let _ ← dispatch call (← selfVal) "__sr_separated" [← var "sep"]
  let _ ← assign "io" (← dispatch call (← selfVal) "__sr_reading" [])
  let _ ← if (← orM (do binop .eq (← var "sep") (← lit 0)) (do binop .eq (← var "limit") (← lit 0))).truthy then (do
      returnM (← dispatch call (← selfVal) "__sr_as_text" [← dispatch call (← strLit "") "%str_new" []])
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← (if (← binop .eq (← var "sep") (← strLit "")).truthy then (do dispatch call (← selfVal) "__sr_paragraph" [← var "io", ← var "limit"]) else (do (if (← ivar "@binary").truthy then (do dispatch call (← selfVal) "__sr_bytes_line" [← var "io", ← var "sep", ← var "limit"]) else (do (if (← binop .eq (← var "sep") (← symLit "__sr_unset")).truthy then (do dispatch call (← var "io") "gets" []) else (do (if (← binop .eq (← var "limit") (← symLit "__sr_unset")).truthy then (do dispatch call (← var "io") "gets" [← var "sep"]) else (do dispatch call (← var "io") "gets" [← var "sep", ← var "limit"])))))))))
  let _ ← assign "to" (← dispatch call (← var "io") "pos" [])
  let _ ← if (← andM (do andM (do andM (do ivar "@pipe") (do notM (← dispatch call (← ivar "@peer") "closed?" []))) (do binop .eq (← var "to") (← dispatch call (← var "io") "size" []))) (do orM (do isAM "NilClass" (← var "s")) (do notM (← andM (do binop .eq (← var "sep") (← symLit "__sr_unset")) (do dispatch call (← var "s") "end_with?" [← strLit "\n"]))))).truthy then (do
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
theorem IO.«__sr_line_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_line».body = IO.«__sr_line» call := by
  simp only [CloseOnError.IO.«__sr_line», IO.«__sr_line», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_paragraph(io, limit)` を翻訳した Lean のコード。 -/
def IO.«__sr_paragraph» (call : Callee) : RubyM Value := do
  let _ ← assign "s" .nil
  let _ ← whileM (do assign "x" (← dispatch call (← var "io") "gets" [])) (do
    let _ ← if (← andM (do isAM "NilClass" (← var "s")) (do binop .eq (← var "x") (← strLit "\n"))).truthy then (do
        pure .nil
      ) else (do
        assign "s" (← (if (← isAM "NilClass" (← var "s")).truthy then (do var "x") else (do dispatch call (← interp [← var "s", ← var "x"]) "%str_new" [])))
      )
    if (← andM (do notM (← isAM "NilClass" (← var "s"))) (do dispatch call (← var "s") "end_with?" [← strLit "\n\n"])).truthy then
      breakM .nil
    else
      pure .nil
  )
  let _ ← if (← andM (do andM (do andM (do isAM "Integer" (← var "limit")) (do notM (← dispatch call (← var "limit") "negative?" []))) (do notM (← isAM "NilClass" (← var "s")))) (do binop .ge (← dispatch call (← var "s") "bytesize" []) (← var "limit"))).truthy then (do
      dispatch call .nil "%oom:a limit of a paragraph" []
    ) else (do
      pure .nil
    )
  let _ ← assign "at" (← dispatch call (← var "io") "pos" [])
  let _ ← whileM (do binop .eq (← dispatch call (← var "io") "getbyte" []) (← lit 10)) (do
    assign "at" (← dispatch call (← var "io") "pos" [])
  )
  let _ ← dispatch call (← var "io") "seek" [← var "at"]
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_paragraph_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_paragraph».body = IO.«__sr_paragraph» call := by
  simp only [CloseOnError.IO.«__sr_paragraph», IO.«__sr_paragraph», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_bytes_line(io, sep, limit)` を翻訳した Lean のコード。 -/
def IO.«__sr_bytes_line» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← (if (← isAM "Integer" (← var "sep")).truthy then (do var "sep") else (do var "limit")))
  let _ ← assign "s" (← (if (← orM (do binop .eq (← var "sep") (← symLit "__sr_unset")) (do isAM "Integer" (← var "sep"))).truthy then (do dispatch call (← var "io") "gets" []) else (do dispatch call (← var "io") "gets" [← var "sep"])))
  let _ ← if (← orM (do orM (do orM (do isAM "NilClass" (← var "s")) (do notM (← isAM "Integer" (← var "n")))) (do dispatch call (← var "n") "negative?" [])) (do binop .le (← dispatch call (← var "s") "bytesize" []) (← var "n"))).truthy then (do
      returnM (← var "s")
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← var "io") "seek" [← ivar "@pos"]
  dispatch call (← var "io") "read" [← var "n"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_bytes_line_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_bytes_line».body = IO.«__sr_bytes_line» call := by
  simp only [CloseOnError.IO.«__sr_bytes_line», IO.«__sr_bytes_line», denote_unfold] <;> rfl

/-- `class IO` の `def __sr_whole_line?(s, sep, limit)` を翻訳した Lean のコード。 -/
def IO.«__sr_whole_line?» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← (if (← isAM "Integer" (← var "sep")).truthy then (do var "sep") else (do var "limit")))
  let _ ← if (← orM (do orM (do orM (do binop .eq (← var "n") (← symLit "__sr_unset")) (do isAM "NilClass" (← var "n"))) (do binop .lt (← var "n") (← lit 0))) (do binop .lt (← dispatch call (← var "s") "bytesize" []) (← var "n"))).truthy then (do
      returnM (.bool true)
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "NilClass" (← var "sep")).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  dispatch call (← var "s") "end_with?" [← (if (← orM (do isAM "Integer" (← var "sep")) (do binop .eq (← var "sep") (← symLit "__sr_unset"))).truthy then (do strLit "\n") else (do (if (← binop .eq (← var "sep") (← strLit "")).truthy then (do strLit "\n\n") else (do var "sep"))))]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_whole_line?_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_whole_line?».body = IO.«__sr_whole_line?» call := by
  simp only [CloseOnError.IO.«__sr_whole_line?», IO.«__sr_whole_line?», denote_unfold] <;> rfl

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
theorem IO.«each_eq» (call : Callee) : denote call CloseOnError.IO.«each».body = IO.«each» call := by
  simp only [CloseOnError.IO.«each», IO.«each», denote_unfold] <;> rfl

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
theorem IO.«__sr_seekable_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_seekable».body = IO.«__sr_seekable» call := by
  simp only [CloseOnError.IO.«__sr_seekable», IO.«__sr_seekable», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class IO` の `def __sr_move(n)` を翻訳した Lean のコード。 -/
def IO.«__sr_move» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@pos" (← var "n")
  ivarSet "@ahead" (← lit 0)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«__sr_move_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_move».body = IO.«__sr_move» call := by
  simp only [CloseOnError.IO.«__sr_move», IO.«__sr_move», denote_unfold] <;> rfl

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
  let _ ← if (← andM (do isAM "Integer" (← var "n")) (do binop .lt (← dispatch call (← var "n") "abs" []) (← lit 4611686018427387904))).truthy then (do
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
theorem IO.«__sr_pos_eq» (call : Callee) : denote call CloseOnError.IO.«__sr_pos».body = IO.«__sr_pos» call := by
  simp only [CloseOnError.IO.«__sr_pos», IO.«__sr_pos», denote_unfold] <;> rfl

/-- `class IO` の `def pid()` を翻訳した Lean のコード。 -/
def IO.«pid» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "__sr_open" []
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«pid_eq» (call : Callee) : denote call CloseOnError.IO.«pid».body = IO.«pid» call := by
  simp only [CloseOnError.IO.«pid», IO.«pid», denote_unfold] <;> rfl

/-- `class IO` の `def inspect()` を翻訳した Lean のコード。 -/
def IO.«inspect» (call : Callee) : RubyM Value := do
  let _ ← if (← ivar "@pipe").truthy then (do
      pure .nil
    ) else (do
      returnM (← (if (← ivar "@closed").truthy then (do dispatch call (← interp [← strLit "#<File:", ← call "Files__sr.shown" [← ivar "@path"], ← strLit " (closed)>"]) "%str_new" []) else (do dispatch call (← interp [← strLit "#<File:", ← call "Files__sr.shown" [← ivar "@path"], ← strLit ">"]) "%str_new" [])))
    )
  let _ ← if (← ivar "@closed").truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:the file descriptor of a pipe" []
    )
  strLit "#<IO:(closed)>"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem IO.«inspect_eq» (call : Callee) : denote call CloseOnError.IO.«inspect».body = IO.«inspect» call := by
  simp only [CloseOnError.IO.«inspect», IO.«inspect», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class File` の `def __sr_library()` を翻訳した Lean のコード。 -/
def File.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«__sr_library_eq» (call : Callee) : denote call CloseOnError.File.«__sr_library».body = File.«__sr_library» call := by
  simp only [CloseOnError.File.«__sr_library», File.«__sr_library», denote_unfold] <;> rfl

/-- `class File` の `def self.open(path, mode = "r", perm = nil)` を翻訳した Lean のコード。 -/
def File.«self.open» (call : Callee) : RubyM Value := do
  let _ ← assign "f" (← call "Files__sr.open" [← var "path", ← var "mode", .nil, ← var "perm"])
  let _ ← if (← blockGivenM).truthy then (do
      pure .nil
    ) else (do
      returnM (← var "f")
    )
  ensureM (do
    yieldM [← var "f"]
  ) (do
    dispatch call (← var "f") "close" []
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«self.open_eq» (call : Callee) : denote call CloseOnError.File.«self.open».body = File.«self.open» call := by
  simp only [CloseOnError.File.«self.open», File.«self.open», denote_unfold] <;> rfl

/-- `class File` の `def self.read(path, n = nil, at = nil, options = nil)` を翻訳した Lean のコード。 -/
def File.«self.read» (call : Callee) : RubyM Value := do
  let _ ← if (← isAM "NilClass" (← var "options")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:File.read with options of this kind" []
    )
  call "File.__sr_read" [← var "path", ← var "n", ← var "at", .nil, ← strLit "r"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«self.read_eq» (call : Callee) : denote call CloseOnError.File.«self.read».body = File.«self.read» call := by
  simp only [CloseOnError.File.«self.read», File.«self.read», denote_unfold] <;> rfl

/-- `class File` の `def self.__sr_read(path, n, at, encoding, mode)` を翻訳した Lean のコード。 -/
def File.«self.__sr_read» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do isAM "NilClass" (← var "at")) (do isAM "Integer" (← var "at"))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:reading from a place of this kind" []
    )
  let _ ← if (← andM (do var "at") (do dispatch call (← var "at") "negative?" [])).truthy then (do
      raiseCM "ArgumentError" (← interp [← strLit "negative offset ", ← var "at", ← strLit " given"])
    ) else (do
      pure .nil
    )
  let _ ← assign "f" (← call "Files__sr.open" [← var "path", ← var "mode", ← var "encoding"])
  let _ ← if (← var "at").truthy then (do
      dispatch call (← var "f") "__sr_pos" [← var "at"]
    ) else (do
      pure .nil
    )
  let _ ← assign "s" (← dispatch call (← var "f") "read" [← var "n"])
  let _ ← dispatch call (← var "f") "close" []
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«self.__sr_read_eq» (call : Callee) : denote call CloseOnError.File.«self.__sr_read».body = File.«self.__sr_read» call := by
  simp only [CloseOnError.File.«self.__sr_read», File.«self.__sr_read», denote_unfold] <;> rfl

/-- `class File` の `def self.delete(*paths)` を翻訳した Lean のコード。 -/
def File.«self.delete» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← var "paths") "each" [] (blockM ["x"] ["x"] (do
    call "Files__sr.remove" [← var "x"]
  ))
  dispatch call (← var "paths") "size" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem File.«self.delete_eq» (call : Callee) : denote call CloseOnError.File.«self.delete».body = File.«self.delete» call := by
  simp only [CloseOnError.File.«self.delete», File.«self.delete», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Dir` の `def __sr_library()` を翻訳した Lean のコード。 -/
def Dir.«__sr_library» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Dir.«__sr_library_eq» (call : Callee) : denote call CloseOnError.Dir.«__sr_library».body = Dir.«__sr_library» call := by
  simp only [CloseOnError.Dir.«__sr_library», Dir.«__sr_library», denote_unfold] <;> rfl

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
theorem Dir.«initialize_eq» (call : Callee) : denote call CloseOnError.Dir.«initialize».body = Dir.«initialize» call := by
  simp only [CloseOnError.Dir.«initialize», Dir.«initialize», denote_unfold] <;> rfl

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
  let _ ← if (← andM (do andM (do isAM "Integer" (← var "x")) (do binop .ge (← var "x") (← lit 0))) (do binop .lt (← var "x") (← lit 1024))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:permissions of this kind" []
    )
  var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.perm_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.perm».body = Files__sr.«self.perm» call := by
  simp only [CloseOnError.Files__sr.«self.perm», Files__sr.«self.perm», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.shown(s)` を翻訳した Lean のコード。 -/
def Files__sr.«self.shown» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← var "s") "include?" [← strLit "󰀀"]).truthy then (do
      dispatch call .nil "%oom:a path that contains a process number or the name of a temporary directory" []
    ) else (do
      pure .nil
    )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.shown_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.shown».body = Files__sr.«self.shown» call := by
  simp only [CloseOnError.Files__sr.«self.shown», Files__sr.«self.shown», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.string(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.string» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← dispatch call (← interp [← var "x"]) "%str_new" [])
  let _ ← if (← andM (do dispatch call (← var "s") "include?" [← strLit "__sr_"]) (do notM (← isAM "String" (← var "x")))).truthy then (do
      dispatch call .nil "%oom:the name of a class in a file" []
    ) else (do
      pure .nil
    )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.string_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.string».body = Files__sr.«self.string» call := by
  simp only [CloseOnError.Files__sr.«self.string», Files__sr.«self.string», denote_unfold] <;> rfl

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
theorem Files__sr.«self.text_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.text».body = Files__sr.«self.text» call := by
  simp only [CloseOnError.Files__sr.«self.text», Files__sr.«self.text», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.key(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.key» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← call "Files__sr.text" [← var "x"])
  let _ ← if (← orM (do orM (do dispatch call (← var "s") "empty?" []) (do dispatch call (← var "s") "start_with?" [← strLit "~"])) (do dispatch call (← var "s") "start_with?" [← strLit "|"])).truthy then (do
      dispatch call .nil "%oom:a path of this form" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do notM (← dispatch call (← var "s") "ascii_only?" [])) (do binop .eq (← dispatch call (← var "s") "encoding" []) (← dispatch call .nil "%conv" [← strLit "%encoding", ← strLit "ASCII-8BIT"]))).truthy then (do
      dispatch call .nil "%oom:a path of bytes" []
    ) else (do
      pure .nil
    )
  let _ ← assign "parts" (← sendBlock call (← dispatch call (← var "s") "%fresh" [← strLit "split", ← strLit "/"]) "reject" [] (blockM ["y"] ["y"] (do
    orM (do dispatch call (← var "y") "empty?" []) (do binop .eq (← var "y") (← strLit "."))
  )))
  let _ ← assign "top" (← (if (← dispatch call (← var "s") "start_with?" [← strLit "/"]).truthy then (do strLit "") else (do (if (← binop .eq (← dispatch call (← constM "$__sr_cwd") "[]" [← lit 0]) (← strLit "/")).truthy then (do strLit "") else (do dispatch call (← constM "$__sr_cwd") "[]" [← lit 0])))))
  let _ ← if (← andM (do dispatch call (← var "s") "start_with?" [← strLit "/"]) (do binop .eq (← dispatch call (← var "parts") "[]" [← lit 0]) (← strLit "󰀀cwd"))).truthy then (do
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
      returnM (← (if (← binop .eq (← var "top") (← strLit "")).truthy then (do strLit "/") else (do var "top")))
    ) else (do
      pure .nil
    )
  dispatch call (← interp [← var "top", ← strLit "/", ← dispatch call (← var "parts") "join" [← strLit "/"]]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.key_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.key».body = Files__sr.«self.key» call := by
  simp only [CloseOnError.Files__sr.«self.key», Files__sr.«self.key», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.up(top, parts)` を翻訳した Lean のコード。 -/
def Files__sr.«self.up» (call : Callee) : RubyM Value := do
  let _ ← assign "k" (← var "top")
  let _ ← sendBlock call (← var "parts") "each" [] (blockM ["y"] ["y"] (do
    if (← binop .eq (← var "y") (← strLit "..")).truthy then
      let _ ← if (← andM (do dispatch call (← dispatch call (← constM "$__sr_new_dirs") "[]" [← lit 0]) "key?" [← var "k"]) (do binop .eq (← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]" [← var "k"]) (← symLit "dir"))).truthy then (do
          pure .nil
        ) else (do
          dispatch call .nil "%oom:a path with .." []
        )
      assign "k" (← call "Files__sr.parent" [← var "k"])
    else
      assign "k" (← dispatch call (← interp [← var "k", ← strLit "/", ← var "y"]) "%str_new" [])
  ))
  var "k"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.up_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.up».body = Files__sr.«self.up» call := by
  simp only [CloseOnError.Files__sr.«self.up», Files__sr.«self.up», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.at(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.at» (call : Callee) : RubyM Value := do
  let _ ← assign "d" (← call "Files__sr.state_of" [← call "Files__sr.key" [← var "x"]])
  let _ ← if (← binop .eq (← var "d") (← symLit "unknown")).truthy then (do
      dispatch call .nil "%oom:whether a file exists before the program writes it" []
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do isAM "NilClass" (← var "d")) (do binop .eq (← var "d") (← symLit "dir"))).truthy then (do
      pure .nil
    ) else (do
      call "Files__sr.unslashed" [← var "x"]
    )
  var "d"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.at_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.at».body = Files__sr.«self.at» call := by
  simp only [CloseOnError.Files__sr.«self.at», Files__sr.«self.at», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.unslashed(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.unslashed» (call : Callee) : RubyM Value := do
  if (← call "Files__sr.slashed?" [← var "x"]).truthy then
    dispatch call .nil "%oom:a name that ends with a slash but is not a directory" []
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.unslashed_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.unslashed».body = Files__sr.«self.unslashed» call := by
  simp only [CloseOnError.Files__sr.«self.unslashed», Files__sr.«self.unslashed», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.slashed?(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.slashed?» (call : Callee) : RubyM Value := do
  orM (do dispatch call (← call "Files__sr.text" [← var "x"]) "end_with?" [← strLit "/"]) (do dispatch call (← call "Files__sr.text" [← var "x"]) "end_with?" [← strLit "/."])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.slashed?_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.slashed?».body = Files__sr.«self.slashed?» call := by
  simp only [CloseOnError.Files__sr.«self.slashed?», Files__sr.«self.slashed?», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.state_of(k)` を翻訳した Lean のコード。 -/
def Files__sr.«self.state_of» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "key?" [← var "k"]).truthy then (do
      returnM (← dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]" [← var "k"])
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do orM (do binop .eq (← var "k") (← strLit "/")) (do binop .eq (← var "k") (← strLit "."))) (do binop .eq (← var "k") (← strLit "/󰀀tmp"))).truthy then (do
      returnM (← symLit "dir")
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← var "k") (← strLit "/dev/null")).truthy then (do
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
theorem Files__sr.«self.state_of_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.state_of».body = Files__sr.«self.state_of» call := by
  simp only [CloseOnError.Files__sr.«self.state_of», Files__sr.«self.state_of», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.parent(k)` を翻訳した Lean のコード。 -/
def Files__sr.«self.parent» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← dispatch call (← var "k") "rindex" [← strLit "/"])
  if (← dispatch call (← var "i") "zero?" []).truthy then
    strLit "/"
  else
    dispatch call (← var "k") "[]" [← lit 0, ← var "i"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.parent_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.parent».body = Files__sr.«self.parent» call := by
  simp only [CloseOnError.Files__sr.«self.parent», Files__sr.«self.parent», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.__sr_failed(words, at, path)` を翻訳した Lean のコード。 -/
def Files__sr.«self.__sr_failed» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← call "Files__sr.text" [← var "path"])
  let _ ← if (← dispatch call (← constM "$__sr_error_texts") "[]" [← lit 0]).truthy then (do
      call "Files__sr.shown" [← var "t"]
    ) else (do
      pure .nil
    )
  dispatch call (← interp [← var "words", ← strLit " @ ", ← var "at", ← strLit " - ", ← var "t"]) "%str_new" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.__sr_failed_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.__sr_failed».body = Files__sr.«self.__sr_failed» call := by
  simp only [CloseOnError.Files__sr.«self.__sr_failed», Files__sr.«self.__sr_failed», denote_unfold] <;> rfl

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
      raiseCM "TypeError" (← interp [← strLit "no implicit conversion of ", ← dispatch call .nil "%conv" [← strLit "%class", ← var "m"], ← strLit " into String"])
    )
  let _ ← masgnM [(.var "name"), (.var "enc")] [← dispatch call (← var "m") "%fresh" [← strLit "split", ← strLit ":", ← lit 2]]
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
  arrLit [← orM (do binop .eq (← var "b") (← strLit "r")) (do var "both"), ← orM (do binop .ne (← var "b") (← strLit "r")) (do var "both"), ← binop .eq (← var "b") (← strLit "w"), ← binop .eq (← var "b") (← strLit "a"), ← binop .ne (← var "b") (← strLit "r"), ← dispatch call (← var "rest") "include?" [← strLit "b"], ← var "enc"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.mode_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.mode».body = Files__sr.«self.mode» call := by
  simp only [CloseOnError.Files__sr.«self.mode», Files__sr.«self.mode», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.flags(m)` を翻訳した Lean のコード。 -/
def Files__sr.«self.flags» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do dispatch call (← dispatch call (← var "m") "&" [← dispatch call (← dispatch call (← dispatch call (← dispatch call (← lit 3) "|" [← lit 64]) "|" [← lit 512]) "|" [← lit 1024]) "~" []]) "zero?" []) (do binop .lt (← dispatch call (← var "m") "&" [← lit 3]) (← lit 3))).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:File.open with these flags" []
    )
  arrLit [← binop .ne (← dispatch call (← var "m") "&" [← lit 3]) (← lit 1), ← binop .ne (← dispatch call (← var "m") "&" [← lit 3]) (← lit 0), ← binop .ne (← dispatch call (← var "m") "&" [← lit 512]) (← lit 0), ← binop .ne (← dispatch call (← var "m") "&" [← lit 1024]) (← lit 0), ← binop .ne (← dispatch call (← var "m") "&" [← lit 64]) (← lit 0), (.bool false), .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.flags_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.flags».body = Files__sr.«self.flags» call := by
  simp only [CloseOnError.Files__sr.«self.flags», Files__sr.«self.flags», denote_unfold] <;> rfl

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
  let _ ← assign "s" (← dispatch call (← interp [← var "enc"]) "%fresh" [← strLit "downcase"])
  let _ ← if (← orM (do binop .eq (← var "s") (← strLit "utf-8")) (do binop .eq (← var "s") (← strLit "utf-8:utf-8"))).truthy then (do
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
theorem Files__sr.«self.binary?_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.binary?».body = Files__sr.«self.binary?» call := by
  simp only [CloseOnError.Files__sr.«self.binary?», Files__sr.«self.binary?», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.open(x, m, enc, perm = nil)` を翻訳した Lean のコード。 -/
def Files__sr.«self.open» (call : Callee) : RubyM Value := do
  let _ ← assign "k" (← call "Files__sr.key" [← var "x"])
  let _ ← assign "fresh" (← andM (do andM (do isAM "String" (← var "m")) (do dispatch call (← var "m") "start_with?" [← strLit "w"])) (do binop .eq (← dispatch call (← dispatch call (← dispatch call (← var "m") "%fresh" [← strLit "split", ← strLit ":", ← lit 2]) "[]" [← lit 0]) "count" [← strLit "x"]) (← lit 1)))
  let _ ← if (← var "fresh").truthy then (do
      assign "m" (← dispatch call (← var "m") "%fresh" [← strLit "sub", ← strLit "x", ← strLit ""])
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "Integer" (← var "m")).truthy then (do
      let _ ← assign "fresh" (← binop .eq (← dispatch call (← var "m") "&" [← lit 192]) (← lit 192))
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
  let _ ← assign "first" (← andM (do andM (do andM (do binop .eq (← var "d") (← symLit "unknown")) (do var "trunc")) (do var "create")) (do notM (← var "fresh")))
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
  let _ ← if (← binop .eq (← var "d") (← symLit "null")).truthy then (do
      let _ ← assign "d" (← newObj call "FileData__sr" [])
      dispatch call (← var "d") "__sr_discard" []
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do binop .eq (← var "d") (← symLit "dir")) (do var "writes")).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← if (← binop .eq (← var "d") (← symLit "dir")).truthy then (do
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
        dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]=" [← var "k", ← var "d"]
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
theorem Files__sr.«self.open_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.open».body = Files__sr.«self.open» call := by
  simp only [CloseOnError.Files__sr.«self.open», Files__sr.«self.open», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.remove(x)` を翻訳した Lean のコード。 -/
def Files__sr.«self.remove» (call : Callee) : RubyM Value := do
  let _ ← assign "d" (← call "Files__sr.at" [← var "x"])
  let _ ← if (← isAM "NilClass" (← var "d")).truthy then (do
      dispatch call .nil "%oom:a system call error" []
    ) else (do
      pure .nil
    )
  let _ ← if (← isAM "FileData__sr" (← var "d")).truthy then (do
      pure .nil
    ) else (do
      dispatch call .nil "%oom:deleting something that is not a file with File.delete" []
    )
  dispatch call (← dispatch call (← constM "$__sr_files") "[]" [← lit 0]) "[]=" [← call "Files__sr.key" [← var "x"], .nil]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.remove_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.remove».body = Files__sr.«self.remove» call := by
  simp only [CloseOnError.Files__sr.«self.remove», Files__sr.«self.remove», denote_unfold] <;> rfl

/-- `module Files__sr` の `def self.separator(sep, limit)` を翻訳した Lean のコード。 -/
def Files__sr.«self.separator» (call : Callee) : RubyM Value := do
  let _ ← if (← andM (do andM (do isAM "Symbol" (← var "sep")) (do binop .ne (← var "sep") (← symLit "__sr_unset"))) (do binop .eq (← var "limit") (← symLit "__sr_unset"))).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of Symbol into Integer")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do isAM "Integer" (← var "sep")) (do binop .ne (← var "limit") (← symLit "__sr_unset"))).truthy then (do
      raiseCM "TypeError" (← strLit "no implicit conversion of Integer into String")
    ) else (do
      pure .nil
    )
  if (← andM (do orM (do orM (do orM (do binop .eq (← var "sep") (← symLit "__sr_unset")) (do isAM "NilClass" (← var "sep"))) (do isAM "String" (← var "sep"))) (do isAM "Integer" (← var "sep"))) (do orM (do orM (do binop .eq (← var "limit") (← symLit "__sr_unset")) (do isAM "NilClass" (← var "limit"))) (do isAM "Integer" (← var "limit")))).truthy then
    pure .nil
  else
    dispatch call .nil "%oom:a line separator or a limit of this kind" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.separator_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.separator».body = Files__sr.«self.separator» call := by
  simp only [CloseOnError.Files__sr.«self.separator», Files__sr.«self.separator», denote_unfold] <;> rfl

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
  let _ ← if (← binop .eq (← var "at") (← strLit "chdir_path")).truthy then (do
      returnM (← var "k")
    ) else (do
      pure .nil
    )
  let _ ← if (← orM (do binop .ne (← var "d") (← symLit "dir")) (do notM (← dispatch call (← dispatch call (← constM "$__sr_new_dirs") "[]" [← lit 0]) "key?" [← var "k"]))).truthy then (do
      dispatch call .nil "%oom:the files of a directory that the program did not make" []
    ) else (do
      pure .nil
    )
  var "k"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Files__sr.«self.dir_key_eq» (call : Callee) : denote call CloseOnError.Files__sr.«self.dir_key».body = Files__sr.«self.dir_key» call := by
  simp only [CloseOnError.Files__sr.«self.dir_key», Files__sr.«self.dir_key», denote_unfold] <;> rfl

/-- `def write_log(path, fails)` を翻訳した Lean のコード（引数はローカル変数 `path`, `fails`）。 -/
def «write_log» (call : Callee) : RubyM Value := do
  let _ ← assign "log" .nil
  let _ ← rescueM (do
    callBlockM call "File.open" [← var "path", ← strLit "w"] (blockM ["f"] ["f"] (do
      let _ ← assign "log" (← var "f")
      let _ ← dispatch call (← var "f") "write" [← strLit "start\n"]
      let _ ← if (← var "fails").truthy then (do
          raiseVM (← strLit "stopped")
        ) else (do
          pure .nil
        )
      dispatch call (← var "f") "write" [← strLit "done\n"]
    ))
  ) [{ classes := ["RuntimeError"], var := none }] [
    (do
      pure .nil
    )]
  arrLit [← dispatch call (← var "log") "closed?" [], ← call "File.read" [← var "path"]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «write_log_eq» (call : Callee) : denote call CloseOnError.«write_log».body = «write_log» call := by
  simp only [CloseOnError.«write_log», «write_log», denote_unfold] <;> rfl

end SpinelSem.FromRuby.CloseOnError.Code
