# known-diff: spinel-static-class
# lean-out-of-model: spinel
# 段階3: 定義する前のクラスの new は CRuby では NameError。Spinel はクラスをコンパイル時に解決するので動く
# （reports/2026-11-30-class-before-definition.md）。意味論は Spinel モードでは対象外にする
puts 1
x = Later.new
class Later
end
