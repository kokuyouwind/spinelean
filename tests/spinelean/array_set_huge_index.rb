# 配列を長くしすぎる添字は、意味論の対象外にする
xs = [1]
puts xs.size
xs[2**25] = 2
puts xs.size
