def mat_mul(a, b)
  n = a.length
  c = []
  i = 0
  while i < n
    row = []
    j = 0
    while j < n
      s = 0
      k = 0
      while k < n
        s += a[i][k] * b[k][j]
        k += 1
      end
      row.push(s)
      j += 1
    end
    c.push(row)
    i += 1
  end
  c
end
p mat_mul([[1, 2], [3, 4]], [[5, 6], [7, 8]])
