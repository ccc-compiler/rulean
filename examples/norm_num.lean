-- `norm_num` currently closes closed Nat equalities by kernel computation.

theorem norm_num_add : 73 + 24 = 97 := by norm_num

theorem norm_num_mul : 12 * 13 = 156 := by norm_num

theorem norm_num_pow : 2 ^ 10 = 1024 := by norm_num
