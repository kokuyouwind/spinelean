# 組み込みの値のインスタンス変数を、名前で読み書きする。捕まえない例外の message も
# docs/decisions/2026-12-28-core-reopen-rest.md
class Array
  def tag = @tag

  def tag=(value)
    @tag = value
  end

  def tagged? = defined?(@tag)
end

class KeyError
  def message = "no #{key.inspect}"
end

a = [1, 2]
p a.tagged?, a.instance_variables
a.tag = :x
p a.tagged?, a.tag, a.instance_variables, a.instance_variable_get(:@tag)
a.instance_variable_set(:@note, "n")
p a.instance_variable_get(:@note), a.instance_variable_defined?(:@none), [1, 2].instance_variables

{ a: 1 }.fetch(:c)
