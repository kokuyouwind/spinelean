# alias のあとで元の名前を定義し直す（docs/decisions/2026-12-07-alias-gvar.md）: 写した名前は前の本体のまま。
# 写した本体の中の呼び出しは呼ぶときに名前で探すので、再帰は定義し直した新しい本体を呼ぶ。
# トップレベルで同じことをすると Spinel は古い本体を呼ぶ（spinel_bug_alias_redefined_recursion.rb）
class Counter
  def label
    "old"
  end
  alias old_label label

  def label
    "new"
  end

  def countdown(k)
    k == 0 ? 0 : k + countdown(k - 1)
  end
  alias down countdown

  def countdown(k)
    -1
  end
end

c = Counter.new
p c.label
p c.old_label
p c.down(3)
p c.countdown(3)
