def prices(names, table) = names.map(&table)

menu = { "tea" => 120, "milk" => 80 }
p prices(["milk", "tea", "milk"], menu)
p prices(["tea", "beer"], menu)
p prices([], menu)
