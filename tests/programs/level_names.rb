# 本体に書いた文で表を作るモジュール。`@names = []` と `register` の呼び出しは、モジュールの定義と一緒に上から動く。
# docs/decisions/2026-12-24-module-body.md。仕様は lean/SpinelSem/Specs/LevelNames.lean
module LevelNames
  @names = []

  def self.register(name)
    @names << name
    @names.size - 1
  end

  register(:low)
  register(:mid)

  def self.name_of(level)
    @names[level]
  end

  register(:high)
end

p LevelNames.name_of(0)
p LevelNames.register(:peak)
p LevelNames.name_of(3)
p LevelNames.name_of(9)
