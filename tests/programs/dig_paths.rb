# Array・Hash の dig（キーを2つ以上）。docs/decisions/2026-12-12-dig.md

# 設定の入れ子から値を取り出す。途中になければ nil
def setting(config, section, key)
  config.dig(section, key)
end

config = { db: { host: "localhost", ports: [5432, 5433] }, cache: { ttl: 60 } }
p setting(config, :db, :host), setting(config, :cache, :ttl), setting(config, :log, :level)
p config.dig(:db, :ports, 1), config.dig(:db, :ports, 5)

grid = [[1, 2, 3], [4, 5, 6]]
p grid.dig(1, 2), grid.dig(0, -1), grid.dig(2, 0)

rows = [{ name: "a", tags: [:x, :y] }, { name: "b", tags: [] }]
p rows.dig(0, :tags, 1), rows.dig(1, :tags, 0)

# 途中の値が dig を持たなければ TypeError
begin
  p({ flag: true }.dig(:flag, 0))
rescue TypeError => e
  puts e.message
end
