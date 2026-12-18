# パターンマッチを使うメソッドの仕様の例（lean/SpinelSem/Specs/PatternArea.lean）

# 図形 [:circle, r]・[:rect, w, h] の面積（円は 3 * r * r で近似する）。ほかは 0
def area(shape)
  case shape
  in [:circle, r] then 3 * r * r
  in [:rect, w, h] then w * h
  else 0
  end
end

# 点 {x:, y:} の象限（軸の上は 0）
def quadrant(pt)
  case pt
  in {x: 0, y: _} | {x: _, y: 0} then 0
  in {x:, y:} if x > 0 then y > 0 ? 1 : 4
  in {x:, y:} then y > 0 ? 2 : 3
  end
end

p area([:circle, 2])
p area([:rect, 3, 4])
p area([:tri, 1])
p area(5)
p quadrant({x: 1, y: 2})
p quadrant({x: -1, y: 2})
p quadrant({x: -1, y: -2})
p quadrant({x: 3, y: -2})
p quadrant({x: 0, y: 5})
