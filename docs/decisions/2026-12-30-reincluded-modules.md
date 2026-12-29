# 上のクラスが混ぜたモジュールを、もう1度 include する形（2026-12-30）

上のクラスがもう include したモジュールは、下のクラスで include しても入らない。逆に、下のクラスが先に include したモジュールを上のクラスが
後から include すると、両方に入る。どちらも前から違う値になっていたので、読む側で直す。`Eval.lean` と定理の主張は変えない。

| 形 | 前 | いま |
| --- | --- | --- |
| `class P; def size = 7; include L; end` の後の `class N < P; include L; alias_method :old, :size; end` | `N.new.old` が L のメソッド | P のメソッド（7）。CRuby と同じ |
| `class N < P; include L; end` の後の `class P; include L; end` | `N.new.size` が P のメソッド | 読まない（CRuby では L のメソッド） |

- `source_rewrite_top_names.rb`（`InheritedAliasPass`）: 上のクラスが前に混ぜたモジュールを、別名の行き先を探すときに飛ばす。上のクラスが後で
  混ぜるか、混ぜたモジュールが文面で決まらなければ、書き換えない
- `source_rewrite_namespaces.rb`（`ReopenPass`）: 間の下のクラスに include があれば、include を含む開き直しを前の定義に移さない
- `ast.rb`（`check_include_order`）: 後から混ぜる形を断る。意味論は include の並びをクラスごとに1つだけ持ち、混ぜた順を持たない

確かめているのは `harness/hook_body_check.rb`（`mixins`）と `tests/programs/reincluded_module_alias.rb`。
