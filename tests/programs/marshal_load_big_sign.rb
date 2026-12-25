# Marshal の大きい整数の符号のバイトは、"-" のほかをすべて正と読む
["+", "-", "F", "\x00", "\xFF"].each do |sign|
  p Marshal.load("\x04\bl".b + sign.b + "\a\x00\x00\x00@".b)
end
