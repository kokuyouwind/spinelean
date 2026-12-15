-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/enumerable_defs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.EnumerableDefs

open SpinelSem

/-- `def __enum_tally(recv, hash = nil)` -/
def «__enum_tally» : MethodDef where
  name := "__enum_tally"
  params := ["recv", "hash"]
  body := (.seq (.call "__enum___no_false" [(.var "recv"), (.var "hash"), (.str "Hash")]) (.ite (.var "hash") (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.send (.var "hash") "[]=" [(.var "x"), (.binop .add (.send (.var "hash") "fetch" [(.var "x"), (.int 0)]) (.int 1))])) (.var "hash")) (.seq (.assign "counts" (.hash [.nil])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.send (.var "counts") "[]=" [(.var "x"), (.binop .add (.send (.var "counts") "fetch" [(.var "x"), (.int 0)]) (.int 1))])) (.var "counts")))))
  defaults := [.nil]

/-- `def __enum_partition(recv)` -/
def «__enum_partition» : MethodDef where
  name := "__enum_partition"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "yes" (.arr [])) (.seq (.assign "no" (.arr [])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.send (.ite (.yield [(.var "x")]) (.var "yes") (.var "no")) "<<" [(.var "x")])) (.arr [(.var "yes"), (.var "no")])))) (.send (.var "recv") "each" []))

/-- `def __enum_group_by(recv)` -/
def «__enum_group_by» : MethodDef where
  name := "__enum_group_by"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "groups" (.hash [.nil])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.send (.seq (.assign "%ik0" (.yield [(.var "x")])) (.orOp (.send (.var "groups") "[]" [(.var "%ik0")]) (.send (.var "groups") "[]=" [(.var "%ik0"), (.arr [])]))) "<<" [(.var "x")])) (.var "groups"))) (.send (.var "recv") "each" []))

/-- `def __enum_min_by(recv)` -/
def «__enum_min_by» : MethodDef where
  name := "__enum_min_by"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "best" .nil) (.seq (.assign "best_key" .nil) (.seq (.assign "found" (.bool false)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x", "key", "c"] (.seq (.assign "key" (.yield [(.var "x")])) (.ite (.var "found") (.seq (.assign "c" (.send (.var "key") "<=>" [(.var "best_key")])) (.seq (.ite (.isA (.var "c") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "comparison of "), (.ite (.isA (.var "key") "Integer") (.str "Integer") (.ite (.isA (.var "key") "Float") (.str "Float") (.ite (.isA (.var "key") "String") (.str "String") (.ite (.isA (.var "key") "Symbol") (.str "Symbol") (.ite (.isA (.var "key") "NilClass") (.str "NilClass") (.ite (.isA (.var "key") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "key") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "key") "Array") (.str "Array") (.ite (.isA (.var "key") "Hash") (.str "Hash") (.ite (.isA (.var "key") "Range") (.str "Range") (.ite (.isA (.var "key") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" [])))))))))))), (.str " with "), (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "best_key") "NilClass") (.binop .eq (.var "best_key") (.bool true))) (.binop .eq (.var "best_key") (.bool false))) (.isA (.var "best_key") "Numeric")) (.isA (.var "best_key") "Symbol")) (.send (.var "best_key") "inspect" []) (.ite (.isA (.var "best_key") "Integer") (.str "Integer") (.ite (.isA (.var "best_key") "Float") (.str "Float") (.ite (.isA (.var "best_key") "String") (.str "String") (.ite (.isA (.var "best_key") "Symbol") (.str "Symbol") (.ite (.isA (.var "best_key") "NilClass") (.str "NilClass") (.ite (.isA (.var "best_key") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "best_key") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "best_key") "Array") (.str "Array") (.ite (.isA (.var "best_key") "Hash") (.str "Hash") (.ite (.isA (.var "best_key") "Range") (.str "Range") (.ite (.isA (.var "best_key") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" []))))))))))))), (.str " failed")])) .nil) (.ite (.binop .lt (.var "c") (.int 0)) (.seq (.assign "best" (.var "x")) (.assign "best_key" (.var "key"))) .nil))) (.seq (.assign "best" (.var "x")) (.seq (.assign "best_key" (.var "key")) (.assign "found" (.bool true))))))) (.var "best"))))) (.send (.var "recv") "each" []))

/-- `def __enum_max_by(recv)` -/
def «__enum_max_by» : MethodDef where
  name := "__enum_max_by"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "best" .nil) (.seq (.assign "best_key" .nil) (.seq (.assign "found" (.bool false)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x", "key", "c"] (.seq (.assign "key" (.yield [(.var "x")])) (.ite (.var "found") (.seq (.assign "c" (.send (.var "key") "<=>" [(.var "best_key")])) (.seq (.ite (.isA (.var "c") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "comparison of "), (.ite (.isA (.var "key") "Integer") (.str "Integer") (.ite (.isA (.var "key") "Float") (.str "Float") (.ite (.isA (.var "key") "String") (.str "String") (.ite (.isA (.var "key") "Symbol") (.str "Symbol") (.ite (.isA (.var "key") "NilClass") (.str "NilClass") (.ite (.isA (.var "key") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "key") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "key") "Array") (.str "Array") (.ite (.isA (.var "key") "Hash") (.str "Hash") (.ite (.isA (.var "key") "Range") (.str "Range") (.ite (.isA (.var "key") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" [])))))))))))), (.str " with "), (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "best_key") "NilClass") (.binop .eq (.var "best_key") (.bool true))) (.binop .eq (.var "best_key") (.bool false))) (.isA (.var "best_key") "Numeric")) (.isA (.var "best_key") "Symbol")) (.send (.var "best_key") "inspect" []) (.ite (.isA (.var "best_key") "Integer") (.str "Integer") (.ite (.isA (.var "best_key") "Float") (.str "Float") (.ite (.isA (.var "best_key") "String") (.str "String") (.ite (.isA (.var "best_key") "Symbol") (.str "Symbol") (.ite (.isA (.var "best_key") "NilClass") (.str "NilClass") (.ite (.isA (.var "best_key") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "best_key") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "best_key") "Array") (.str "Array") (.ite (.isA (.var "best_key") "Hash") (.str "Hash") (.ite (.isA (.var "best_key") "Range") (.str "Range") (.ite (.isA (.var "best_key") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" []))))))))))))), (.str " failed")])) .nil) (.ite (.binop .gt (.var "c") (.int 0)) (.seq (.assign "best" (.var "x")) (.assign "best_key" (.var "key"))) .nil))) (.seq (.assign "best" (.var "x")) (.seq (.assign "best_key" (.var "key")) (.assign "found" (.bool true))))))) (.var "best"))))) (.send (.var "recv") "each" []))

/-- `def __enum_minmax_by(recv)` -/
def «__enum_minmax_by» : MethodDef where
  name := "__enum_minmax_by"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "min" .nil) (.seq (.assign "max" .nil) (.seq (.assign "min_key" .nil) (.seq (.assign "max_key" .nil) (.seq (.assign "found" (.bool false)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x", "key", "c"] (.seq (.assign "key" (.yield [(.var "x")])) (.ite (.var "found") (.seq (.assign "c" (.send (.var "key") "<=>" [(.var "min_key")])) (.seq (.ite (.isA (.var "c") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "comparison of "), (.ite (.isA (.var "key") "Integer") (.str "Integer") (.ite (.isA (.var "key") "Float") (.str "Float") (.ite (.isA (.var "key") "String") (.str "String") (.ite (.isA (.var "key") "Symbol") (.str "Symbol") (.ite (.isA (.var "key") "NilClass") (.str "NilClass") (.ite (.isA (.var "key") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "key") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "key") "Array") (.str "Array") (.ite (.isA (.var "key") "Hash") (.str "Hash") (.ite (.isA (.var "key") "Range") (.str "Range") (.ite (.isA (.var "key") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" [])))))))))))), (.str " with "), (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "min_key") "NilClass") (.binop .eq (.var "min_key") (.bool true))) (.binop .eq (.var "min_key") (.bool false))) (.isA (.var "min_key") "Numeric")) (.isA (.var "min_key") "Symbol")) (.send (.var "min_key") "inspect" []) (.ite (.isA (.var "min_key") "Integer") (.str "Integer") (.ite (.isA (.var "min_key") "Float") (.str "Float") (.ite (.isA (.var "min_key") "String") (.str "String") (.ite (.isA (.var "min_key") "Symbol") (.str "Symbol") (.ite (.isA (.var "min_key") "NilClass") (.str "NilClass") (.ite (.isA (.var "min_key") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "min_key") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "min_key") "Array") (.str "Array") (.ite (.isA (.var "min_key") "Hash") (.str "Hash") (.ite (.isA (.var "min_key") "Range") (.str "Range") (.ite (.isA (.var "min_key") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" []))))))))))))), (.str " failed")])) .nil) (.seq (.ite (.binop .lt (.var "c") (.int 0)) (.seq (.assign "min" (.var "x")) (.assign "min_key" (.var "key"))) .nil) (.seq (.assign "c" (.send (.var "key") "<=>" [(.var "max_key")])) (.seq (.ite (.isA (.var "c") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "comparison of "), (.ite (.isA (.var "key") "Integer") (.str "Integer") (.ite (.isA (.var "key") "Float") (.str "Float") (.ite (.isA (.var "key") "String") (.str "String") (.ite (.isA (.var "key") "Symbol") (.str "Symbol") (.ite (.isA (.var "key") "NilClass") (.str "NilClass") (.ite (.isA (.var "key") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "key") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "key") "Array") (.str "Array") (.ite (.isA (.var "key") "Hash") (.str "Hash") (.ite (.isA (.var "key") "Range") (.str "Range") (.ite (.isA (.var "key") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" [])))))))))))), (.str " with "), (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "max_key") "NilClass") (.binop .eq (.var "max_key") (.bool true))) (.binop .eq (.var "max_key") (.bool false))) (.isA (.var "max_key") "Numeric")) (.isA (.var "max_key") "Symbol")) (.send (.var "max_key") "inspect" []) (.ite (.isA (.var "max_key") "Integer") (.str "Integer") (.ite (.isA (.var "max_key") "Float") (.str "Float") (.ite (.isA (.var "max_key") "String") (.str "String") (.ite (.isA (.var "max_key") "Symbol") (.str "Symbol") (.ite (.isA (.var "max_key") "NilClass") (.str "NilClass") (.ite (.isA (.var "max_key") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "max_key") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "max_key") "Array") (.str "Array") (.ite (.isA (.var "max_key") "Hash") (.str "Hash") (.ite (.isA (.var "max_key") "Range") (.str "Range") (.ite (.isA (.var "max_key") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" []))))))))))))), (.str " failed")])) .nil) (.ite (.binop .gt (.var "c") (.int 0)) (.seq (.assign "max" (.var "x")) (.assign "max_key" (.var "key"))) .nil)))))) (.seq (.assign "min" (.var "x")) (.seq (.assign "max" (.var "x")) (.seq (.assign "min_key" (.var "key")) (.seq (.assign "max_key" (.var "key")) (.assign "found" (.bool true))))))))) (.arr [(.var "min"), (.var "max")]))))))) (.send (.var "recv") "each" []))

/-- `def __enum_minmax(recv)` -/
def «__enum_minmax» : MethodDef where
  name := "__enum_minmax"
  params := ["recv"]
  body := (.seq (.assign "min" .nil) (.seq (.assign "max" .nil) (.seq (.assign "found" (.bool false)) (.ite .blockGiven (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x", "c"] (.ite (.var "found") (.seq (.assign "c" (.yield [(.var "x"), (.var "min")])) (.seq (.ite (.isA (.var "c") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "comparison of "), (.ite (.isA (.var "min") "Integer") (.str "Integer") (.ite (.isA (.var "min") "Float") (.str "Float") (.ite (.isA (.var "min") "String") (.str "String") (.ite (.isA (.var "min") "Symbol") (.str "Symbol") (.ite (.isA (.var "min") "NilClass") (.str "NilClass") (.ite (.isA (.var "min") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "min") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "min") "Array") (.str "Array") (.ite (.isA (.var "min") "Hash") (.str "Hash") (.ite (.isA (.var "min") "Range") (.str "Range") (.ite (.isA (.var "min") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" [])))))))))))), (.str " with "), (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.binop .eq (.var "x") (.bool true))) (.binop .eq (.var "x") (.bool false))) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.send (.var "x") "inspect" []) (.ite (.isA (.var "x") "Integer") (.str "Integer") (.ite (.isA (.var "x") "Float") (.str "Float") (.ite (.isA (.var "x") "String") (.str "String") (.ite (.isA (.var "x") "Symbol") (.str "Symbol") (.ite (.isA (.var "x") "NilClass") (.str "NilClass") (.ite (.isA (.var "x") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "x") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "x") "Array") (.str "Array") (.ite (.isA (.var "x") "Hash") (.str "Hash") (.ite (.isA (.var "x") "Range") (.str "Range") (.ite (.isA (.var "x") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" []))))))))))))), (.str " failed")])) .nil) (.seq (.ite (.binop .lt (.var "c") (.int 0)) (.assign "min" (.var "x")) .nil) (.seq (.assign "c" (.yield [(.var "x"), (.var "max")])) (.seq (.ite (.isA (.var "c") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "comparison of "), (.ite (.isA (.var "max") "Integer") (.str "Integer") (.ite (.isA (.var "max") "Float") (.str "Float") (.ite (.isA (.var "max") "String") (.str "String") (.ite (.isA (.var "max") "Symbol") (.str "Symbol") (.ite (.isA (.var "max") "NilClass") (.str "NilClass") (.ite (.isA (.var "max") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "max") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "max") "Array") (.str "Array") (.ite (.isA (.var "max") "Hash") (.str "Hash") (.ite (.isA (.var "max") "Range") (.str "Range") (.ite (.isA (.var "max") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" [])))))))))))), (.str " with "), (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.binop .eq (.var "x") (.bool true))) (.binop .eq (.var "x") (.bool false))) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.send (.var "x") "inspect" []) (.ite (.isA (.var "x") "Integer") (.str "Integer") (.ite (.isA (.var "x") "Float") (.str "Float") (.ite (.isA (.var "x") "String") (.str "String") (.ite (.isA (.var "x") "Symbol") (.str "Symbol") (.ite (.isA (.var "x") "NilClass") (.str "NilClass") (.ite (.isA (.var "x") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "x") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "x") "Array") (.str "Array") (.ite (.isA (.var "x") "Hash") (.str "Hash") (.ite (.isA (.var "x") "Range") (.str "Range") (.ite (.isA (.var "x") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" []))))))))))))), (.str " failed")])) .nil) (.ite (.binop .gt (.var "c") (.int 0)) (.assign "max" (.var "x")) .nil)))))) (.seq (.assign "min" (.var "x")) (.seq (.assign "max" (.var "x")) (.assign "found" (.bool true)))))) (.arr [(.var "min"), (.var "max")])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x", "c"] (.ite (.var "found") (.seq (.assign "c" (.send (.var "x") "<=>" [(.var "min")])) (.seq (.ite (.isA (.var "c") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "comparison of "), (.ite (.isA (.var "min") "Integer") (.str "Integer") (.ite (.isA (.var "min") "Float") (.str "Float") (.ite (.isA (.var "min") "String") (.str "String") (.ite (.isA (.var "min") "Symbol") (.str "Symbol") (.ite (.isA (.var "min") "NilClass") (.str "NilClass") (.ite (.isA (.var "min") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "min") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "min") "Array") (.str "Array") (.ite (.isA (.var "min") "Hash") (.str "Hash") (.ite (.isA (.var "min") "Range") (.str "Range") (.ite (.isA (.var "min") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" [])))))))))))), (.str " with "), (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.binop .eq (.var "x") (.bool true))) (.binop .eq (.var "x") (.bool false))) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.send (.var "x") "inspect" []) (.ite (.isA (.var "x") "Integer") (.str "Integer") (.ite (.isA (.var "x") "Float") (.str "Float") (.ite (.isA (.var "x") "String") (.str "String") (.ite (.isA (.var "x") "Symbol") (.str "Symbol") (.ite (.isA (.var "x") "NilClass") (.str "NilClass") (.ite (.isA (.var "x") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "x") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "x") "Array") (.str "Array") (.ite (.isA (.var "x") "Hash") (.str "Hash") (.ite (.isA (.var "x") "Range") (.str "Range") (.ite (.isA (.var "x") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" []))))))))))))), (.str " failed")])) .nil) (.seq (.ite (.binop .lt (.var "c") (.int 0)) (.assign "min" (.var "x")) .nil) (.seq (.assign "c" (.send (.var "x") "<=>" [(.var "max")])) (.seq (.ite (.isA (.var "c") "NilClass") (.raiseC "ArgumentError" (.interp [(.str "comparison of "), (.ite (.isA (.var "max") "Integer") (.str "Integer") (.ite (.isA (.var "max") "Float") (.str "Float") (.ite (.isA (.var "max") "String") (.str "String") (.ite (.isA (.var "max") "Symbol") (.str "Symbol") (.ite (.isA (.var "max") "NilClass") (.str "NilClass") (.ite (.isA (.var "max") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "max") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "max") "Array") (.str "Array") (.ite (.isA (.var "max") "Hash") (.str "Hash") (.ite (.isA (.var "max") "Range") (.str "Range") (.ite (.isA (.var "max") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" [])))))))))))), (.str " with "), (.ite (.orOp (.orOp (.orOp (.orOp (.isA (.var "x") "NilClass") (.binop .eq (.var "x") (.bool true))) (.binop .eq (.var "x") (.bool false))) (.isA (.var "x") "Numeric")) (.isA (.var "x") "Symbol")) (.send (.var "x") "inspect" []) (.ite (.isA (.var "x") "Integer") (.str "Integer") (.ite (.isA (.var "x") "Float") (.str "Float") (.ite (.isA (.var "x") "String") (.str "String") (.ite (.isA (.var "x") "Symbol") (.str "Symbol") (.ite (.isA (.var "x") "NilClass") (.str "NilClass") (.ite (.isA (.var "x") "TrueClass") (.str "TrueClass") (.ite (.isA (.var "x") "FalseClass") (.str "FalseClass") (.ite (.isA (.var "x") "Array") (.str "Array") (.ite (.isA (.var "x") "Hash") (.str "Hash") (.ite (.isA (.var "x") "Range") (.str "Range") (.ite (.isA (.var "x") "Proc") (.str "Proc") (.call "Object#%oom:the class of a value of another class" []))))))))))))), (.str " failed")])) .nil) (.ite (.binop .gt (.var "c") (.int 0)) (.assign "max" (.var "x")) .nil)))))) (.seq (.assign "min" (.var "x")) (.seq (.assign "max" (.var "x")) (.assign "found" (.bool true)))))) (.arr [(.var "min"), (.var "max")]))))))

/-- `def __enum_filter_map(recv)` -/
def «__enum_filter_map» : MethodDef where
  name := "__enum_filter_map"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "out" (.arr [])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x", "v"] (.seq (.assign "v" (.yield [(.var "x")])) (.ite (.var "v") (.send (.var "out") "<<" [(.var "v")]) .nil))) (.var "out"))) (.send (.var "recv") "each" []))

/-- `def __enum_flat_map(recv)` -/
def «__enum_flat_map» : MethodDef where
  name := "__enum_flat_map"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "out" (.arr [])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x", "v"] (.seq (.assign "v" (.yield [(.var "x")])) (.ite (.isA (.var "v") "Array") (.send (.var "out") "concat" [(.var "v")]) (.send (.var "out") "<<" [(.var "v")])))) (.var "out"))) (.send (.var "recv") "each" []))

/-- `def __enum_count(recv)` -/
def «__enum_count» : MethodDef where
  name := "__enum_count"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.yield [(.var "x")]) (.assign "n" (.binop .add (.var "n") (.int 1))) .nil)) (.var "n"))) (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.assign "n" (.binop .add (.var "n") (.int 1)))) (.var "n"))))

/-- `def __enum_any?(recv)` -/
def «__enum_any?» : MethodDef where
  name := "__enum_any?"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "found" (.bool false)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.yield [(.var "x")]) (.seq (.assign "found" (.bool true)) (.brk .nil)) .nil)) (.var "found"))) (.seq (.assign "found" (.bool false)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.var "x") (.seq (.assign "found" (.bool true)) (.brk .nil)) .nil)) (.var "found"))))

/-- `def __enum_all?(recv)` -/
def «__enum_all?» : MethodDef where
  name := "__enum_all?"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "result" (.bool true)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.yield [(.var "x")]) .nil (.seq (.assign "result" (.bool false)) (.brk .nil)))) (.var "result"))) (.seq (.assign "result" (.bool true)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.var "x") .nil (.seq (.assign "result" (.bool false)) (.brk .nil)))) (.var "result"))))

/-- `def __enum_none?(recv)` -/
def «__enum_none?» : MethodDef where
  name := "__enum_none?"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "result" (.bool true)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.yield [(.var "x")]) (.seq (.assign "result" (.bool false)) (.brk .nil)) .nil)) (.var "result"))) (.seq (.assign "result" (.bool true)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.var "x") (.seq (.assign "result" (.bool false)) (.brk .nil)) .nil)) (.var "result"))))

/-- `def __enum_one?(recv)` -/
def «__enum_one?» : MethodDef where
  name := "__enum_one?"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.seq (.ite (.yield [(.var "x")]) (.assign "n" (.binop .add (.var "n") (.int 1))) .nil) (.ite (.binop .gt (.var "n") (.int 1)) (.brk .nil) .nil))) (.binop .eq (.var "n") (.int 1)))) (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.seq (.ite (.var "x") (.assign "n" (.binop .add (.var "n") (.int 1))) .nil) (.ite (.binop .gt (.var "n") (.int 1)) (.brk .nil) .nil))) (.binop .eq (.var "n") (.int 1)))))

/-- `def __enum_find(recv)` -/
def «__enum_find» : MethodDef where
  name := "__enum_find"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "found" .nil) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.yield [(.var "x")]) (.seq (.assign "found" (.var "x")) (.brk .nil)) .nil)) (.var "found"))) (.send (.var "recv") "each" []))

/-- `def __enum_find_index(recv)` -/
def «__enum_find_index» : MethodDef where
  name := "__enum_find_index"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "idx" .nil) (.seq (.assign "i" (.int 0)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.seq (.ite (.yield [(.var "x")]) (.seq (.assign "idx" (.var "i")) (.brk .nil)) .nil) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "idx")))) (.seq (.assign "idx" .nil) (.seq (.assign "i" (.int 0)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.seq (.ite (.var "x") (.seq (.assign "idx" (.var "i")) (.brk .nil)) .nil) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "idx")))))

/-- `def __enum_take_while(recv)` -/
def «__enum_take_while» : MethodDef where
  name := "__enum_take_while"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "out" (.arr [])) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.seq (.ite (.yield [(.var "x")]) .nil (.brk .nil)) (.send (.var "out") "<<" [(.var "x")]))) (.var "out"))) (.send (.var "recv") "each" []))

/-- `def __enum_drop_while(recv)` -/
def «__enum_drop_while» : MethodDef where
  name := "__enum_drop_while"
  params := ["recv"]
  body := (.ite .blockGiven (.seq (.assign "out" (.arr [])) (.seq (.assign "dropping" (.bool true)) (.seq (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.seq (.ite (.andOp (.var "dropping") (.notOp (.yield [(.var "x")]))) (.assign "dropping" (.bool false)) .nil) (.ite (.var "dropping") .nil (.send (.var "out") "<<" [(.var "x")])))) (.var "out")))) (.send (.var "recv") "each" []))

/-- `def __enum_grep(recv, pattern)` -/
def «__enum_grep» : MethodDef where
  name := "__enum_grep"
  params := ["recv", "pattern"]
  body := (.seq (.assign "out" (.arr [])) (.seq (.ite .blockGiven (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.send (.var "pattern") "===" [(.var "x")]) (.send (.var "out") "<<" [(.yield [(.var "x")])]) .nil)) (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.send (.var "pattern") "===" [(.var "x")]) (.send (.var "out") "<<" [(.var "x")]) .nil))) (.var "out")))

/-- `def __enum_grep_v(recv, pattern)` -/
def «__enum_grep_v» : MethodDef where
  name := "__enum_grep_v"
  params := ["recv", "pattern"]
  body := (.seq (.assign "out" (.arr [])) (.seq (.ite .blockGiven (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.send (.var "pattern") "===" [(.var "x")]) .nil (.send (.var "out") "<<" [(.yield [(.var "x")])]))) (.sendBlock (.var "recv") "each" [] ["x"] ["x"] (.ite (.send (.var "pattern") "===" [(.var "x")]) .nil (.send (.var "out") "<<" [(.var "x")])))) (.var "out")))

/-- `def __enum___no_false(recv, opt, what)` -/
def «__enum___no_false» : MethodDef where
  name := "__enum___no_false"
  params := ["recv", "opt", "what"]
  body := (.ite (.andOp (.notOp (.var "opt")) (.notOp (.isA (.var "opt") "NilClass"))) (.raiseC "TypeError" (.interp [(.str "no implicit conversion of false into "), (.var "what")])) .nil)

/-- `tests/programs/enumerable_defs.rb` のプログラム全体。 -/
def program : Program := [
  .defn «__enum_tally»,
  .defn «__enum_partition»,
  .defn «__enum_group_by»,
  .defn «__enum_min_by»,
  .defn «__enum_max_by»,
  .defn «__enum_minmax_by»,
  .defn «__enum_minmax»,
  .defn «__enum_filter_map»,
  .defn «__enum_flat_map»,
  .defn «__enum_count»,
  .defn «__enum_any?»,
  .defn «__enum_all?»,
  .defn «__enum_none?»,
  .defn «__enum_one?»,
  .defn «__enum_find»,
  .defn «__enum_find_index»,
  .defn «__enum_take_while»,
  .defn «__enum_drop_while»,
  .defn «__enum_grep»,
  .defn «__enum_grep_v»,
  .defn «__enum___no_false»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2), (.int 6)])),
  .expr (.pOut [(.callBlock "__enum_partition" [(.var "xs")] ["x"] ["x"] (.send (.var "x") "odd?" []))]),
  .expr (.pOut [(.callBlock "__enum_group_by" [(.var "xs")] ["x"] ["x"] (.binop .mod (.var "x") (.int 3)))]),
  .expr (.pOut [(.callBlock "__enum_min_by" [(.var "xs")] ["x"] ["x"] (.send (.binop .sub (.var "x") (.int 4)) "abs" []))]),
  .expr (.pOut [(.callBlock "__enum_max_by" [(.var "xs")] ["x"] ["x"] (.neg (.var "x")))]),
  .expr (.pOut [(.callBlock "__enum_minmax_by" [(.var "xs")] ["x"] ["x"] (.binop .mod (.var "x") (.int 4)))]),
  .expr (.pOut [(.call "__enum_minmax" [(.var "xs")])]),
  .expr (.pOut [(.callBlock "__enum_minmax" [(.var "xs")] ["a", "b"] ["a", "b"] (.send (.var "b") "<=>" [(.var "a")]))]),
  .expr (.pOut [(.call "__enum_minmax" [(.arr [])])]),
  .expr (.pOut [(.callBlock "__enum_filter_map" [(.var "xs")] ["x"] ["x"] (.ite (.send (.var "x") "even?" []) (.binop .mul (.var "x") (.int 10)) .nil))]),
  .expr (.pOut [(.callBlock "__enum_flat_map" [(.var "xs")] ["x"] ["x"] (.ite (.binop .gt (.var "x") (.int 4)) (.arr [(.var "x"), (.var "x")]) (.var "x")))]),
  .expr (.pOut [(.callBlock "__enum_count" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 2)))]),
  .expr (.pOut [(.call "__enum_count" [(.var "xs")])]),
  .expr (.pOut [(.callBlock "__enum_any?" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 8)))]),
  .expr (.pOut [(.callBlock "__enum_all?" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 0)))]),
  .expr (.pOut [(.callBlock "__enum_none?" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 9)))]),
  .expr (.pOut [(.callBlock "__enum_one?" [(.var "xs")] ["x"] ["x"] (.binop .eq (.var "x") (.int 4)))]),
  .expr (.pOut [(.call "__enum_any?" [(.arr [.nil, (.bool false)])])]),
  .expr (.pOut [(.callBlock "__enum_find" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 4)))]),
  .expr (.pOut [(.callBlock "__enum_find_index" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 4)))]),
  .expr (.pOut [(.callBlock "__enum_take_while" [(.var "xs")] ["x"] ["x"] (.binop .lt (.var "x") (.int 5)))]),
  .expr (.pOut [(.callBlock "__enum_drop_while" [(.var "xs")] ["x"] ["x"] (.binop .lt (.var "x") (.int 5)))]),
  .expr (.pOut [(.call "__enum_tally" [(.var "xs")])]),
  .expr (.pOut [(.call "__enum_tally" [(.var "xs"), (.hash [.nil, (.int 1), (.int 10)])])]),
  .expr (.pOut [(.call "__enum_grep" [(.var "xs"), (.range (.int 2) (.int 4) false)])]),
  .expr (.pOut [(.callBlock "__enum_grep" [(.var "xs"), (.range (.int 2) (.int 4) false)] ["x"] ["x"] (.binop .mul (.var "x") (.int 100)))]),
  .expr (.pOut [(.call "__enum_grep_v" [(.var "xs"), (.range (.int 2) (.int 4) false)])]),
  .expr (.pOut [(.callBlock "__enum_min_by" [(.arr [(.str "bb"), (.str "a"), (.str "ccc")])] ["s"] ["s"] (.send (.var "s") "length" []))]),
  .expr (.rescue (.callBlock "__enum_min_by" [(.arr [(.int 1), (.str "a")])] ["x"] ["x"] (.var "x")) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.call "__enum_minmax" [(.arr [(.int 2), (.sym "a")])]) [{ classes := ["ArgumentError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.rescue (.call "__enum_tally" [(.var "xs"), (.bool false)]) [{ classes := ["TypeError"], var := some (.var "e") }] [(.puts [(.send (.var "e") "message" [])])]),
  .expr (.pOut [(.binop .eq (.callBlock "__enum_partition" [(.var "xs")] ["x"] ["x"] (.binop .gt (.var "x") (.int 3))) (.sendBlock (.var "xs") "partition" [] ["x"] ["x"] (.binop .gt (.var "x") (.int 3))))]),
  .expr (.pOut [(.binop .eq (.callBlock "__enum_min_by" [(.var "xs")] ["x"] ["x"] (.binop .mod (.var "x") (.int 5))) (.sendBlock (.var "xs") "min_by" [] ["x"] ["x"] (.binop .mod (.var "x") (.int 5))))]),
  .expr (.pOut [(.binop .eq (.callBlock "__enum_group_by" [(.var "xs")] ["x"] ["x"] (.send (.var "x") "even?" [])) (.sendBlock (.var "xs") "group_by" [] ["x"] ["x"] (.send (.var "x") "even?" [])))])]

end SpinelSem.FromRuby.EnumerableDefs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.EnumerableDefs.Code

open SpinelSem

/-- `def __enum_tally(recv, hash = nil)` を翻訳した Lean のコード（引数はローカル変数 `recv`, `hash`）。 -/
def «__enum_tally» (call : Callee) : RubyM Value := do
  let _ ← call "__enum___no_false" [← var "recv", ← var "hash", ← strLit "Hash"]
  if (← var "hash").truthy then
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      dispatch call (← var "hash") "[]=" [← var "x", ← binop .add (← dispatch call (← var "hash") "fetch" [← var "x", ← lit 0]) (← lit 1)]
    ))
    var "hash"
  else
    let _ ← assign "counts" (← hashLit [.nil])
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      dispatch call (← var "counts") "[]=" [← var "x", ← binop .add (← dispatch call (← var "counts") "fetch" [← var "x", ← lit 0]) (← lit 1)]
    ))
    var "counts"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_tally_eq» (call : Callee) : denote call EnumerableDefs.«__enum_tally».body = «__enum_tally» call := by
  simp only [EnumerableDefs.«__enum_tally», «__enum_tally», denote_unfold] <;> rfl

/-- `def __enum_partition(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_partition» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "yes" (← arrLit [])
    let _ ← assign "no" (← arrLit [])
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      dispatch call (← (if (← yieldM [← var "x"]).truthy then (do var "yes") else (do var "no"))) "<<" [← var "x"]
    ))
    arrLit [← var "yes", ← var "no"]
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_partition_eq» (call : Callee) : denote call EnumerableDefs.«__enum_partition».body = «__enum_partition» call := by
  simp only [EnumerableDefs.«__enum_partition», «__enum_partition», denote_unfold] <;> rfl

/-- `def __enum_group_by(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_group_by» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "groups" (← hashLit [.nil])
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      dispatch call (← (do
        let _ ← assign "%ik0" (← yieldM [← var "x"])
        orM (do dispatch call (← var "groups") "[]" [← var "%ik0"]) (do dispatch call (← var "groups") "[]=" [← var "%ik0", ← arrLit []])
      )) "<<" [← var "x"]
    ))
    var "groups"
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_group_by_eq» (call : Callee) : denote call EnumerableDefs.«__enum_group_by».body = «__enum_group_by» call := by
  simp only [EnumerableDefs.«__enum_group_by», «__enum_group_by», denote_unfold] <;> rfl

/-- `def __enum_min_by(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_min_by» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "best" .nil
    let _ ← assign "best_key" .nil
    let _ ← assign "found" (.bool false)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x", "key", "c"] (do
      let _ ← assign "key" (← yieldM [← var "x"])
      if (← var "found").truthy then
        let _ ← assign "c" (← dispatch call (← var "key") "<=>" [← var "best_key"])
        let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "comparison of ", ← (if (← isAM "Integer" (← var "key")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "key")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "key")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "key")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "key")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "key")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "key")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "key")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "key")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "key")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "key")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))), ← strLit " with ", ← (if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "best_key")) (do binop .eq (← var "best_key") (.bool true))) (do binop .eq (← var "best_key") (.bool false))) (do isAM "Numeric" (← var "best_key"))) (do isAM "Symbol" (← var "best_key"))).truthy then (do dispatch call (← var "best_key") "inspect" []) else (do (if (← isAM "Integer" (← var "best_key")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "best_key")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "best_key")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "best_key")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "best_key")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "best_key")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "best_key")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "best_key")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "best_key")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "best_key")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "best_key")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))))), ← strLit " failed"])
          ) else (do
            pure .nil
          )
        if (← binop .lt (← var "c") (← lit 0)).truthy then
          let _ ← assign "best" (← var "x")
          assign "best_key" (← var "key")
        else
          pure .nil
      else
        let _ ← assign "best" (← var "x")
        let _ ← assign "best_key" (← var "key")
        assign "found" (.bool true)
    ))
    var "best"
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_min_by_eq» (call : Callee) : denote call EnumerableDefs.«__enum_min_by».body = «__enum_min_by» call := by
  simp only [EnumerableDefs.«__enum_min_by», «__enum_min_by», denote_unfold] <;> rfl

/-- `def __enum_max_by(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_max_by» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "best" .nil
    let _ ← assign "best_key" .nil
    let _ ← assign "found" (.bool false)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x", "key", "c"] (do
      let _ ← assign "key" (← yieldM [← var "x"])
      if (← var "found").truthy then
        let _ ← assign "c" (← dispatch call (← var "key") "<=>" [← var "best_key"])
        let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "comparison of ", ← (if (← isAM "Integer" (← var "key")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "key")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "key")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "key")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "key")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "key")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "key")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "key")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "key")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "key")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "key")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))), ← strLit " with ", ← (if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "best_key")) (do binop .eq (← var "best_key") (.bool true))) (do binop .eq (← var "best_key") (.bool false))) (do isAM "Numeric" (← var "best_key"))) (do isAM "Symbol" (← var "best_key"))).truthy then (do dispatch call (← var "best_key") "inspect" []) else (do (if (← isAM "Integer" (← var "best_key")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "best_key")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "best_key")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "best_key")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "best_key")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "best_key")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "best_key")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "best_key")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "best_key")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "best_key")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "best_key")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))))), ← strLit " failed"])
          ) else (do
            pure .nil
          )
        if (← binop .gt (← var "c") (← lit 0)).truthy then
          let _ ← assign "best" (← var "x")
          assign "best_key" (← var "key")
        else
          pure .nil
      else
        let _ ← assign "best" (← var "x")
        let _ ← assign "best_key" (← var "key")
        assign "found" (.bool true)
    ))
    var "best"
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_max_by_eq» (call : Callee) : denote call EnumerableDefs.«__enum_max_by».body = «__enum_max_by» call := by
  simp only [EnumerableDefs.«__enum_max_by», «__enum_max_by», denote_unfold] <;> rfl

/-- `def __enum_minmax_by(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_minmax_by» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "min" .nil
    let _ ← assign "max" .nil
    let _ ← assign "min_key" .nil
    let _ ← assign "max_key" .nil
    let _ ← assign "found" (.bool false)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x", "key", "c"] (do
      let _ ← assign "key" (← yieldM [← var "x"])
      if (← var "found").truthy then
        let _ ← assign "c" (← dispatch call (← var "key") "<=>" [← var "min_key"])
        let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "comparison of ", ← (if (← isAM "Integer" (← var "key")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "key")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "key")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "key")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "key")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "key")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "key")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "key")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "key")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "key")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "key")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))), ← strLit " with ", ← (if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "min_key")) (do binop .eq (← var "min_key") (.bool true))) (do binop .eq (← var "min_key") (.bool false))) (do isAM "Numeric" (← var "min_key"))) (do isAM "Symbol" (← var "min_key"))).truthy then (do dispatch call (← var "min_key") "inspect" []) else (do (if (← isAM "Integer" (← var "min_key")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "min_key")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "min_key")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "min_key")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "min_key")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "min_key")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "min_key")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "min_key")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "min_key")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "min_key")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "min_key")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))))), ← strLit " failed"])
          ) else (do
            pure .nil
          )
        let _ ← if (← binop .lt (← var "c") (← lit 0)).truthy then (do
            let _ ← assign "min" (← var "x")
            assign "min_key" (← var "key")
          ) else (do
            pure .nil
          )
        let _ ← assign "c" (← dispatch call (← var "key") "<=>" [← var "max_key"])
        let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "comparison of ", ← (if (← isAM "Integer" (← var "key")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "key")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "key")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "key")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "key")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "key")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "key")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "key")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "key")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "key")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "key")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))), ← strLit " with ", ← (if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "max_key")) (do binop .eq (← var "max_key") (.bool true))) (do binop .eq (← var "max_key") (.bool false))) (do isAM "Numeric" (← var "max_key"))) (do isAM "Symbol" (← var "max_key"))).truthy then (do dispatch call (← var "max_key") "inspect" []) else (do (if (← isAM "Integer" (← var "max_key")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "max_key")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "max_key")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "max_key")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "max_key")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "max_key")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "max_key")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "max_key")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "max_key")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "max_key")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "max_key")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))))), ← strLit " failed"])
          ) else (do
            pure .nil
          )
        if (← binop .gt (← var "c") (← lit 0)).truthy then
          let _ ← assign "max" (← var "x")
          assign "max_key" (← var "key")
        else
          pure .nil
      else
        let _ ← assign "min" (← var "x")
        let _ ← assign "max" (← var "x")
        let _ ← assign "min_key" (← var "key")
        let _ ← assign "max_key" (← var "key")
        assign "found" (.bool true)
    ))
    arrLit [← var "min", ← var "max"]
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_minmax_by_eq» (call : Callee) : denote call EnumerableDefs.«__enum_minmax_by».body = «__enum_minmax_by» call := by
  simp only [EnumerableDefs.«__enum_minmax_by», «__enum_minmax_by», denote_unfold] <;> rfl

/-- `def __enum_minmax(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_minmax» (call : Callee) : RubyM Value := do
  let _ ← assign "min" .nil
  let _ ← assign "max" .nil
  let _ ← assign "found" (.bool false)
  if (← blockGivenM).truthy then
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x", "c"] (do
      if (← var "found").truthy then
        let _ ← assign "c" (← yieldM [← var "x", ← var "min"])
        let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "comparison of ", ← (if (← isAM "Integer" (← var "min")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "min")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "min")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "min")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "min")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "min")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "min")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "min")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "min")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "min")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "min")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))), ← strLit " with ", ← (if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do binop .eq (← var "x") (.bool true))) (do binop .eq (← var "x") (.bool false))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do dispatch call (← var "x") "inspect" []) else (do (if (← isAM "Integer" (← var "x")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "x")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "x")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "x")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "x")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "x")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "x")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "x")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "x")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "x")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "x")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))))), ← strLit " failed"])
          ) else (do
            pure .nil
          )
        let _ ← if (← binop .lt (← var "c") (← lit 0)).truthy then (do
            assign "min" (← var "x")
          ) else (do
            pure .nil
          )
        let _ ← assign "c" (← yieldM [← var "x", ← var "max"])
        let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "comparison of ", ← (if (← isAM "Integer" (← var "max")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "max")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "max")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "max")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "max")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "max")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "max")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "max")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "max")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "max")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "max")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))), ← strLit " with ", ← (if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do binop .eq (← var "x") (.bool true))) (do binop .eq (← var "x") (.bool false))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do dispatch call (← var "x") "inspect" []) else (do (if (← isAM "Integer" (← var "x")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "x")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "x")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "x")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "x")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "x")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "x")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "x")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "x")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "x")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "x")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))))), ← strLit " failed"])
          ) else (do
            pure .nil
          )
        if (← binop .gt (← var "c") (← lit 0)).truthy then
          assign "max" (← var "x")
        else
          pure .nil
      else
        let _ ← assign "min" (← var "x")
        let _ ← assign "max" (← var "x")
        assign "found" (.bool true)
    ))
    arrLit [← var "min", ← var "max"]
  else
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x", "c"] (do
      if (← var "found").truthy then
        let _ ← assign "c" (← dispatch call (← var "x") "<=>" [← var "min"])
        let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "comparison of ", ← (if (← isAM "Integer" (← var "min")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "min")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "min")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "min")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "min")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "min")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "min")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "min")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "min")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "min")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "min")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))), ← strLit " with ", ← (if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do binop .eq (← var "x") (.bool true))) (do binop .eq (← var "x") (.bool false))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do dispatch call (← var "x") "inspect" []) else (do (if (← isAM "Integer" (← var "x")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "x")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "x")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "x")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "x")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "x")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "x")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "x")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "x")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "x")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "x")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))))), ← strLit " failed"])
          ) else (do
            pure .nil
          )
        let _ ← if (← binop .lt (← var "c") (← lit 0)).truthy then (do
            assign "min" (← var "x")
          ) else (do
            pure .nil
          )
        let _ ← assign "c" (← dispatch call (← var "x") "<=>" [← var "max"])
        let _ ← if (← isAM "NilClass" (← var "c")).truthy then (do
            raiseCM "ArgumentError" (← interp [← strLit "comparison of ", ← (if (← isAM "Integer" (← var "max")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "max")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "max")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "max")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "max")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "max")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "max")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "max")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "max")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "max")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "max")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))), ← strLit " with ", ← (if (← orM (do orM (do orM (do orM (do isAM "NilClass" (← var "x")) (do binop .eq (← var "x") (.bool true))) (do binop .eq (← var "x") (.bool false))) (do isAM "Numeric" (← var "x"))) (do isAM "Symbol" (← var "x"))).truthy then (do dispatch call (← var "x") "inspect" []) else (do (if (← isAM "Integer" (← var "x")).truthy then (do strLit "Integer") else (do (if (← isAM "Float" (← var "x")).truthy then (do strLit "Float") else (do (if (← isAM "String" (← var "x")).truthy then (do strLit "String") else (do (if (← isAM "Symbol" (← var "x")).truthy then (do strLit "Symbol") else (do (if (← isAM "NilClass" (← var "x")).truthy then (do strLit "NilClass") else (do (if (← isAM "TrueClass" (← var "x")).truthy then (do strLit "TrueClass") else (do (if (← isAM "FalseClass" (← var "x")).truthy then (do strLit "FalseClass") else (do (if (← isAM "Array" (← var "x")).truthy then (do strLit "Array") else (do (if (← isAM "Hash" (← var "x")).truthy then (do strLit "Hash") else (do (if (← isAM "Range" (← var "x")).truthy then (do strLit "Range") else (do (if (← isAM "Proc" (← var "x")).truthy then (do strLit "Proc") else (do call "Object#%oom:the class of a value of another class" [])))))))))))))))))))))))), ← strLit " failed"])
          ) else (do
            pure .nil
          )
        if (← binop .gt (← var "c") (← lit 0)).truthy then
          assign "max" (← var "x")
        else
          pure .nil
      else
        let _ ← assign "min" (← var "x")
        let _ ← assign "max" (← var "x")
        assign "found" (.bool true)
    ))
    arrLit [← var "min", ← var "max"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_minmax_eq» (call : Callee) : denote call EnumerableDefs.«__enum_minmax».body = «__enum_minmax» call := by
  simp only [EnumerableDefs.«__enum_minmax», «__enum_minmax», denote_unfold] <;> rfl

/-- `def __enum_filter_map(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_filter_map» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "out" (← arrLit [])
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x", "v"] (do
      let _ ← assign "v" (← yieldM [← var "x"])
      if (← var "v").truthy then
        dispatch call (← var "out") "<<" [← var "v"]
      else
        pure .nil
    ))
    var "out"
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_filter_map_eq» (call : Callee) : denote call EnumerableDefs.«__enum_filter_map».body = «__enum_filter_map» call := by
  simp only [EnumerableDefs.«__enum_filter_map», «__enum_filter_map», denote_unfold] <;> rfl

/-- `def __enum_flat_map(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_flat_map» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "out" (← arrLit [])
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x", "v"] (do
      let _ ← assign "v" (← yieldM [← var "x"])
      if (← isAM "Array" (← var "v")).truthy then
        dispatch call (← var "out") "concat" [← var "v"]
      else
        dispatch call (← var "out") "<<" [← var "v"]
    ))
    var "out"
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_flat_map_eq» (call : Callee) : denote call EnumerableDefs.«__enum_flat_map».body = «__enum_flat_map» call := by
  simp only [EnumerableDefs.«__enum_flat_map», «__enum_flat_map», denote_unfold] <;> rfl

/-- `def __enum_count(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_count» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "n" (← lit 0)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      if (← yieldM [← var "x"]).truthy then
        assign "n" (← binop .add (← var "n") (← lit 1))
      else
        pure .nil
    ))
    var "n"
  else
    let _ ← assign "n" (← lit 0)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      assign "n" (← binop .add (← var "n") (← lit 1))
    ))
    var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_count_eq» (call : Callee) : denote call EnumerableDefs.«__enum_count».body = «__enum_count» call := by
  simp only [EnumerableDefs.«__enum_count», «__enum_count», denote_unfold] <;> rfl

/-- `def __enum_any?(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_any?» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "found" (.bool false)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      if (← yieldM [← var "x"]).truthy then
        let _ ← assign "found" (.bool true)
        breakM .nil
      else
        pure .nil
    ))
    var "found"
  else
    let _ ← assign "found" (.bool false)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      if (← var "x").truthy then
        let _ ← assign "found" (.bool true)
        breakM .nil
      else
        pure .nil
    ))
    var "found"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_any?_eq» (call : Callee) : denote call EnumerableDefs.«__enum_any?».body = «__enum_any?» call := by
  simp only [EnumerableDefs.«__enum_any?», «__enum_any?», denote_unfold] <;> rfl

/-- `def __enum_all?(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_all?» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "result" (.bool true)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      if (← yieldM [← var "x"]).truthy then
        pure .nil
      else
        let _ ← assign "result" (.bool false)
        breakM .nil
    ))
    var "result"
  else
    let _ ← assign "result" (.bool true)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      if (← var "x").truthy then
        pure .nil
      else
        let _ ← assign "result" (.bool false)
        breakM .nil
    ))
    var "result"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_all?_eq» (call : Callee) : denote call EnumerableDefs.«__enum_all?».body = «__enum_all?» call := by
  simp only [EnumerableDefs.«__enum_all?», «__enum_all?», denote_unfold] <;> rfl

/-- `def __enum_none?(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_none?» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "result" (.bool true)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      if (← yieldM [← var "x"]).truthy then
        let _ ← assign "result" (.bool false)
        breakM .nil
      else
        pure .nil
    ))
    var "result"
  else
    let _ ← assign "result" (.bool true)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      if (← var "x").truthy then
        let _ ← assign "result" (.bool false)
        breakM .nil
      else
        pure .nil
    ))
    var "result"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_none?_eq» (call : Callee) : denote call EnumerableDefs.«__enum_none?».body = «__enum_none?» call := by
  simp only [EnumerableDefs.«__enum_none?», «__enum_none?», denote_unfold] <;> rfl

/-- `def __enum_one?(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_one?» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "n" (← lit 0)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      let _ ← if (← yieldM [← var "x"]).truthy then (do
          assign "n" (← binop .add (← var "n") (← lit 1))
        ) else (do
          pure .nil
        )
      if (← binop .gt (← var "n") (← lit 1)).truthy then
        breakM .nil
      else
        pure .nil
    ))
    binop .eq (← var "n") (← lit 1)
  else
    let _ ← assign "n" (← lit 0)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      let _ ← if (← var "x").truthy then (do
          assign "n" (← binop .add (← var "n") (← lit 1))
        ) else (do
          pure .nil
        )
      if (← binop .gt (← var "n") (← lit 1)).truthy then
        breakM .nil
      else
        pure .nil
    ))
    binop .eq (← var "n") (← lit 1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_one?_eq» (call : Callee) : denote call EnumerableDefs.«__enum_one?».body = «__enum_one?» call := by
  simp only [EnumerableDefs.«__enum_one?», «__enum_one?», denote_unfold] <;> rfl

/-- `def __enum_find(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_find» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "found" .nil
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      if (← yieldM [← var "x"]).truthy then
        let _ ← assign "found" (← var "x")
        breakM .nil
      else
        pure .nil
    ))
    var "found"
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_find_eq» (call : Callee) : denote call EnumerableDefs.«__enum_find».body = «__enum_find» call := by
  simp only [EnumerableDefs.«__enum_find», «__enum_find», denote_unfold] <;> rfl

/-- `def __enum_find_index(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_find_index» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "idx" .nil
    let _ ← assign "i" (← lit 0)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      let _ ← if (← yieldM [← var "x"]).truthy then (do
          let _ ← assign "idx" (← var "i")
          breakM .nil
        ) else (do
          pure .nil
        )
      assign "i" (← binop .add (← var "i") (← lit 1))
    ))
    var "idx"
  else
    let _ ← assign "idx" .nil
    let _ ← assign "i" (← lit 0)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      let _ ← if (← var "x").truthy then (do
          let _ ← assign "idx" (← var "i")
          breakM .nil
        ) else (do
          pure .nil
        )
      assign "i" (← binop .add (← var "i") (← lit 1))
    ))
    var "idx"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_find_index_eq» (call : Callee) : denote call EnumerableDefs.«__enum_find_index».body = «__enum_find_index» call := by
  simp only [EnumerableDefs.«__enum_find_index», «__enum_find_index», denote_unfold] <;> rfl

/-- `def __enum_take_while(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_take_while» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "out" (← arrLit [])
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      let _ ← if (← yieldM [← var "x"]).truthy then (do
          pure .nil
        ) else (do
          breakM .nil
        )
      dispatch call (← var "out") "<<" [← var "x"]
    ))
    var "out"
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_take_while_eq» (call : Callee) : denote call EnumerableDefs.«__enum_take_while».body = «__enum_take_while» call := by
  simp only [EnumerableDefs.«__enum_take_while», «__enum_take_while», denote_unfold] <;> rfl

/-- `def __enum_drop_while(recv)` を翻訳した Lean のコード（引数はローカル変数 `recv`）。 -/
def «__enum_drop_while» (call : Callee) : RubyM Value := do
  if (← blockGivenM).truthy then
    let _ ← assign "out" (← arrLit [])
    let _ ← assign "dropping" (.bool true)
    let _ ← sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
      let _ ← if (← andM (do var "dropping") (do notM (← yieldM [← var "x"]))).truthy then (do
          assign "dropping" (.bool false)
        ) else (do
          pure .nil
        )
      if (← var "dropping").truthy then
        pure .nil
      else
        dispatch call (← var "out") "<<" [← var "x"]
    ))
    var "out"
  else
    dispatch call (← var "recv") "each" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_drop_while_eq» (call : Callee) : denote call EnumerableDefs.«__enum_drop_while».body = «__enum_drop_while» call := by
  simp only [EnumerableDefs.«__enum_drop_while», «__enum_drop_while», denote_unfold] <;> rfl

/-- `def __enum_grep(recv, pattern)` を翻訳した Lean のコード（引数はローカル変数 `recv`, `pattern`）。 -/
def «__enum_grep» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← arrLit [])
  let _ ← if (← blockGivenM).truthy then (do
      sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
        if (← dispatch call (← var "pattern") "===" [← var "x"]).truthy then
          dispatch call (← var "out") "<<" [← yieldM [← var "x"]]
        else
          pure .nil
      ))
    ) else (do
      sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
        if (← dispatch call (← var "pattern") "===" [← var "x"]).truthy then
          dispatch call (← var "out") "<<" [← var "x"]
        else
          pure .nil
      ))
    )
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_grep_eq» (call : Callee) : denote call EnumerableDefs.«__enum_grep».body = «__enum_grep» call := by
  simp only [EnumerableDefs.«__enum_grep», «__enum_grep», denote_unfold] <;> rfl

/-- `def __enum_grep_v(recv, pattern)` を翻訳した Lean のコード（引数はローカル変数 `recv`, `pattern`）。 -/
def «__enum_grep_v» (call : Callee) : RubyM Value := do
  let _ ← assign "out" (← arrLit [])
  let _ ← if (← blockGivenM).truthy then (do
      sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
        if (← dispatch call (← var "pattern") "===" [← var "x"]).truthy then
          pure .nil
        else
          dispatch call (← var "out") "<<" [← yieldM [← var "x"]]
      ))
    ) else (do
      sendBlock call (← var "recv") "each" [] (blockM ["x"] ["x"] (do
        if (← dispatch call (← var "pattern") "===" [← var "x"]).truthy then
          pure .nil
        else
          dispatch call (← var "out") "<<" [← var "x"]
      ))
    )
  var "out"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum_grep_v_eq» (call : Callee) : denote call EnumerableDefs.«__enum_grep_v».body = «__enum_grep_v» call := by
  simp only [EnumerableDefs.«__enum_grep_v», «__enum_grep_v», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `def __enum___no_false(recv, opt, what)` を翻訳した Lean のコード（引数はローカル変数 `recv`, `opt`, `what`）。 -/
def «__enum___no_false» (call : Callee) : RubyM Value := do
  if (← andM (do notM (← var "opt")) (do notM (← isAM "NilClass" (← var "opt")))).truthy then
    raiseCM "TypeError" (← interp [← strLit "no implicit conversion of false into ", ← var "what"])
  else
    pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «__enum___no_false_eq» (call : Callee) : denote call EnumerableDefs.«__enum___no_false».body = «__enum___no_false» call := by
  simp only [EnumerableDefs.«__enum___no_false», «__enum___no_false», denote_unfold] <;> rfl

end SpinelSem.FromRuby.EnumerableDefs.Code
