import OMAReductions.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1

open OMA.S_opg_strange_series

namespace OMA.SSH1

lemma fo (n : ℕ) (h : n % 2 = 1) (h1 : n ≠ 1) : f n = 3 * n + 1 := by
  unfold f; rw [if_neg h1, if_pos h]

lemma fe (n : ℕ) (h : n % 2 = 0) : f n = n / 2 := by
  unfold f; rw [if_neg (by omega), if_neg (by omega)]

lemma it327 (q : ℕ) : f^[18] (1024 * q + 327) = 6561 * q + 2105 := by
  have a0 : f (1024 * q + 327) = 3072 * q + 982 := by rw [fo _ (by omega) (by omega)]; ring
  have a1 : f (3072 * q + 982) = 1536 * q + 491 := by rw [fe _ (by omega)]; omega
  have a2 : f (1536 * q + 491) = 4608 * q + 1474 := by rw [fo _ (by omega) (by omega)]; ring
  have a3 : f (4608 * q + 1474) = 2304 * q + 737 := by rw [fe _ (by omega)]; omega
  have a4 : f (2304 * q + 737) = 6912 * q + 2212 := by rw [fo _ (by omega) (by omega)]; ring
  have a5 : f (6912 * q + 2212) = 3456 * q + 1106 := by rw [fe _ (by omega)]; omega
  have a6 : f (3456 * q + 1106) = 1728 * q + 553 := by rw [fe _ (by omega)]; omega
  have a7 : f (1728 * q + 553) = 5184 * q + 1660 := by rw [fo _ (by omega) (by omega)]; ring
  have a8 : f (5184 * q + 1660) = 2592 * q + 830 := by rw [fe _ (by omega)]; omega
  have a9 : f (2592 * q + 830) = 1296 * q + 415 := by rw [fe _ (by omega)]; omega
  have a10 : f (1296 * q + 415) = 3888 * q + 1246 := by rw [fo _ (by omega) (by omega)]; ring
  have a11 : f (3888 * q + 1246) = 1944 * q + 623 := by rw [fe _ (by omega)]; omega
  have a12 : f (1944 * q + 623) = 5832 * q + 1870 := by rw [fo _ (by omega) (by omega)]; ring
  have a13 : f (5832 * q + 1870) = 2916 * q + 935 := by rw [fe _ (by omega)]; omega
  have a14 : f (2916 * q + 935) = 8748 * q + 2806 := by rw [fo _ (by omega) (by omega)]; ring
  have a15 : f (8748 * q + 2806) = 4374 * q + 1403 := by rw [fe _ (by omega)]; omega
  have a16 : f (4374 * q + 1403) = 13122 * q + 4210 := by rw [fo _ (by omega) (by omega)]; ring
  have a17 : f (13122 * q + 4210) = 6561 * q + 2105 := by rw [fe _ (by omega)]; omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]

lemma it359 (q : ℕ) : f^[18] (1024 * q + 359) = 6561 * q + 2308 := by
  have b0 : f (1024 * q + 359) = 3072 * q + 1078 := by rw [fo _ (by omega) (by omega)]; ring
  have b1 : f (3072 * q + 1078) = 1536 * q + 539 := by rw [fe _ (by omega)]; omega
  have b2 : f (1536 * q + 539) = 4608 * q + 1618 := by rw [fo _ (by omega) (by omega)]; ring
  have b3 : f (4608 * q + 1618) = 2304 * q + 809 := by rw [fe _ (by omega)]; omega
  have b4 : f (2304 * q + 809) = 6912 * q + 2428 := by rw [fo _ (by omega) (by omega)]; ring
  have b5 : f (6912 * q + 2428) = 3456 * q + 1214 := by rw [fe _ (by omega)]; omega
  have b6 : f (3456 * q + 1214) = 1728 * q + 607 := by rw [fe _ (by omega)]; omega
  have b7 : f (1728 * q + 607) = 5184 * q + 1822 := by rw [fo _ (by omega) (by omega)]; ring
  have b8 : f (5184 * q + 1822) = 2592 * q + 911 := by rw [fe _ (by omega)]; omega
  have b9 : f (2592 * q + 911) = 7776 * q + 2734 := by rw [fo _ (by omega) (by omega)]; ring
  have b10 : f (7776 * q + 2734) = 3888 * q + 1367 := by rw [fe _ (by omega)]; omega
  have b11 : f (3888 * q + 1367) = 11664 * q + 4102 := by rw [fo _ (by omega) (by omega)]; ring
  have b12 : f (11664 * q + 4102) = 5832 * q + 2051 := by rw [fe _ (by omega)]; omega
  have b13 : f (5832 * q + 2051) = 17496 * q + 6154 := by rw [fo _ (by omega) (by omega)]; ring
  have b14 : f (17496 * q + 6154) = 8748 * q + 3077 := by rw [fe _ (by omega)]; omega
  have b15 : f (8748 * q + 3077) = 26244 * q + 9232 := by rw [fo _ (by omega) (by omega)]; ring
  have b16 : f (26244 * q + 9232) = 13122 * q + 4616 := by rw [fe _ (by omega)]; omega
  have b17 : f (13122 * q + 4616) = 6561 * q + 2308 := by rw [fe _ (by omega)]; omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17]

lemma it487 (q : ℕ) : f^[17] (1024 * q + 487) = 2187 * q + 1043 := by
  have c0 : f (1024 * q + 487) = 3072 * q + 1462 := by rw [fo _ (by omega) (by omega)]; ring
  have c1 : f (3072 * q + 1462) = 1536 * q + 731 := by rw [fe _ (by omega)]; omega
  have c2 : f (1536 * q + 731) = 4608 * q + 2194 := by rw [fo _ (by omega) (by omega)]; ring
  have c3 : f (4608 * q + 2194) = 2304 * q + 1097 := by rw [fe _ (by omega)]; omega
  have c4 : f (2304 * q + 1097) = 6912 * q + 3292 := by rw [fo _ (by omega) (by omega)]; ring
  have c5 : f (6912 * q + 3292) = 3456 * q + 1646 := by rw [fe _ (by omega)]; omega
  have c6 : f (3456 * q + 1646) = 1728 * q + 823 := by rw [fe _ (by omega)]; omega
  have c7 : f (1728 * q + 823) = 5184 * q + 2470 := by rw [fo _ (by omega) (by omega)]; ring
  have c8 : f (5184 * q + 2470) = 2592 * q + 1235 := by rw [fe _ (by omega)]; omega
  have c9 : f (2592 * q + 1235) = 7776 * q + 3706 := by rw [fo _ (by omega) (by omega)]; ring
  have c10 : f (7776 * q + 3706) = 3888 * q + 1853 := by rw [fe _ (by omega)]; omega
  have c11 : f (3888 * q + 1853) = 11664 * q + 5560 := by rw [fo _ (by omega) (by omega)]; ring
  have c12 : f (11664 * q + 5560) = 5832 * q + 2780 := by rw [fe _ (by omega)]; omega
  have c13 : f (5832 * q + 2780) = 2916 * q + 1390 := by rw [fe _ (by omega)]; omega
  have c14 : f (2916 * q + 1390) = 1458 * q + 695 := by rw [fe _ (by omega)]; omega
  have c15 : f (1458 * q + 695) = 4374 * q + 2086 := by rw [fo _ (by omega) (by omega)]; ring
  have c16 : f (4374 * q + 2086) = 2187 * q + 1043 := by rw [fe _ (by omega)]; omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]

end OMA.SSH1

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨h1, h2, h3⟩ n hn h7 hmem
  have hq : n = 1024 * (n / 1024) + n % 1024 := (Nat.div_add_mod n 1024).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hr | hr | hr
  · obtain ⟨k, hk⟩ := h1 (n / 1024)
    refine ⟨k + 18, ?_⟩
    rw [Function.iterate_add_apply, hq, hr, OMA.SSH1.it327]
    omega
  · obtain ⟨k, hk⟩ := h2 (n / 1024)
    refine ⟨k + 18, ?_⟩
    rw [Function.iterate_add_apply, hq, hr, OMA.SSH1.it359]
    omega
  · obtain ⟨k, hk⟩ := h3 (n / 1024)
    refine ⟨k + 17, ?_⟩
    rw [Function.iterate_add_apply, hq, hr, OMA.SSH1.it487]
    omega
