# 任意の標準入力と環境変数で起動したときの定理のひな形（bin/spinelean add --input）の確認用
# input: {"env": {"DEBUG": ""}, "stdin": "a\n"}
puts ENV.key?("DEBUG")
