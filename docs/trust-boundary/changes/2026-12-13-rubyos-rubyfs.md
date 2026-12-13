# initialize の中の self のメソッドの呼び出し

docs/decisions/2026-12-13-rubyos-rubyfs.md

## 主張の変更

変えていない。

## 意味論の範囲

- `evalSelf`: initialize の中の `self` は、`ctorKey` がヒープの番地 `.ref c a` を持つなら、それを返す（これまでは意味論の対象外）。
  Data のように値で持つクラスはこれまでどおり対象外。tests/programs/init_self_call.rb
- 外部のプログラムの写しと、その定理（tests/programs/rubyos_rubyfs*.rb、Specs/RubyosRubyfs）は、ユーザーの判断で外した
