# known-diff: Spinel では、同じ中身の文字列リテラルは同じオブジェクトなので、内側の catch が受け取る
# 文字列の札も同一性で選ぶ。`%w[red red]` の2つは別のオブジェクト
words = %w[red red]
r = catch(words[0]) do
  catch(words[1]) { throw words[0], :first }
  :second
end
p r
