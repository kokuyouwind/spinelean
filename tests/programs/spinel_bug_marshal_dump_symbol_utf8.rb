# ASCII でない Symbol の Marshal.dump は、CRuby では `I:` とエンコーディング（`E` が true）をつける。
# Spinel はエンコーディングをつけない（CRuby で読み戻すと ASCII-8BIT の Symbol になる）。
p Marshal.dump(:"é")
p Marshal.dump([:"é", :"é"])
