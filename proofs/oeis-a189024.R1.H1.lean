import OMAReductions.R_oeis_a189024_R1

-- Step oeis-a189024.R1.H1: hypothesis H1 of reduction oeis-a189024.R1
-- Credit: @edward

private def chainOk (lo : ℕ) (ps : List (ℕ × ℕ)) (hi : ℕ) : Bool :=
  match ps with
  | [] => hi < lo
  | (p, hi') :: rest =>
    decide (lo ≤ hi' ∧ p ≤ lo ∧ 1 ≤ p ∧ (hi' - p) * (hi' - p) < hi') &&
      chainOk (hi' + 1) rest hi

private lemma chainOk_sound (lo : ℕ) (ps : List (ℕ × ℕ)) (hi : ℕ)
    (hok : chainOk lo ps hi = true)
    (hpAll : ∀ x ∈ ps, x.1.Prime)
    (n : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n := by
  induction ps generalizing lo with
  | nil =>
    simp only [chainOk, decide_eq_true_eq] at hok
    omega
  | cons hd tl ih =>
    rcases hd with ⟨p, hi'⟩
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hle1, hle2, hp1, hsq⟩, hrest⟩
    have hp : p.Prime := hpAll (p, hi') (by simp)
    by_cases hn : n ≤ hi'
    · refine ⟨p, hp, ?_, by omega⟩
      have hnsq : (n - p) ^ 2 < n := by
        by_cases hnp : n = p
        · subst hnp
          simpa using hp.pos
        · have hk : 1 ≤ n - p := by omega
          have hleK : n - p ≤ hi' - p := by omega
          have h1 : (n - p) * (n - p - 1) ≤ (hi' - p) * (hi' - p - 1) :=
            Nat.mul_le_mul hleK (by omega)
          set k := n - p
          set K := hi' - p
          have hK1 : 1 ≤ K := by omega
          have hk_sq : k * k = k * (k - 1) + k := by
            calc k * k = k * (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
              _ = k * (k - 1) + k := by ring
          have hK_sq : K * K = K * (K - 1) + K := by
            calc K * K = K * (K - 1 + 1) := by rw [Nat.sub_add_cancel hK1]
              _ = K * (K - 1) + K := by ring
          have hhi_eq : hi' = p + K := by omega
          have hn_eq : n = p + k := by omega
          rw [sq]
          omega
      have hsqR : ((n - p : ℕ) : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast hnsq
      have hlt : ((n - p : ℕ) : ℝ) < Real.sqrt (n : ℝ) := Real.lt_sqrt_of_sq_lt hsqR
      rw [Nat.cast_sub (by omega)] at hlt
      linarith
    · exact ih (hi' + 1) hrest (fun x hx => hpAll x (by simp [hx])) (by omega)

private def c1 : List (ℕ × ℕ) :=
  [ (127, 138), (139, 151), (151, 163), (163, 176), (173, 186), (181, 194), (193, 207),
    (199, 213), (211, 226), (227, 242), (241, 257), (257, 273), (271, 287), (283, 300),
    (293, 310), (311, 329), (317, 335), (331, 349), (349, 368) ]

private def c2 : List (ℕ × ℕ) :=
  [ (367, 386), (383, 403), (401, 421), (421, 442), (443, 464), (463, 485), (479, 501),
    (499, 521), (521, 544), (541, 564), (563, 587), (587, 611), (607, 632), (631, 656),
    (653, 679), (677, 703), (701, 727), (727, 754) ]

private def c3 : List (ℕ × ℕ) :=
  [ (751, 778), (773, 801), (797, 825), (823, 852), (853, 882), (883, 913), (911, 941),
    (941, 972), (971, 1002), (997, 1029), (1021, 1053), (1051, 1083), (1069, 1102),
    (1103, 1136), (1129, 1163), (1163, 1197), (1193, 1228), (1229, 1264) ]

private def c4 : List (ℕ × ℕ) :=
  [ (1259, 1294), (1291, 1327), (1327, 1363), (1361, 1398), (1399, 1436), (1433, 1471),
    (1471, 1509), (1499, 1538), (1531, 1570), (1571, 1611), (1609, 1649), (1637, 1677),
    (1669, 1710), (1709, 1750), (1747, 1789), (1789, 1831), (1831, 1874), (1873, 1916),
    (1913, 1957) ]

private def c5 : List (ℕ × ℕ) :=
  [ (1951, 1995), (1993, 2038), (2039, 2084), (2083, 2129), (2129, 2175), (2161, 2207),
    (2207, 2254), (2251, 2298), (2297, 2345), (2341, 2389), (2389, 2438), (2437, 2486),
    (2477, 2527), (2521, 2571), (2557, 2608), (2609, 2660), (2659, 2711), (2711, 2763),
    (2753, 2805) ]

private def c6 : List (ℕ × ℕ) :=
  [ (2803, 2856), (2857, 2910), (2909, 2963), (2963, 3017), (3011, 3066), (3067, 3122),
    (3121, 3177), (3169, 3225), (3221, 3278), (3271, 3328), (3329, 3387), (3373, 3431),
    (3413, 3471), (3469, 3528), (3529, 3588), (3583, 3643), (3643, 3703), (3701, 3762),
    (3761, 3822) ]

private def c7 : List (ℕ × ℕ) :=
  [ (3823, 3885), (3881, 3943), (3943, 4006), (4007, 4070), (4057, 4121), (4111, 4175),
    (4159, 4223), (4219, 4284), (4283, 4348), (4349, 4415), (4409, 4475), (4463, 4530),
    (4523, 4590), (4591, 4659), (4657, 4725), (4723, 4792), (4793, 4862), (4861, 4931),
    (4931, 5000) ]

private lemma c1_ok : chainOk 127 c1 368 = true := by decide
private lemma c2_ok : chainOk 369 c2 754 = true := by decide
private lemma c3_ok : chainOk 755 c3 1264 = true := by decide
private lemma c4_ok : chainOk 1265 c4 1957 = true := by decide
private lemma c5_ok : chainOk 1958 c5 2805 = true := by decide
private lemma c6_ok : chainOk 2806 c6 3822 = true := by decide
private lemma c7_ok : chainOk 3823 c7 5000 = true := by decide

private lemma c1_primes : ∀ x ∈ c1, x.1.Prime := by
  intro x hx; simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma c2_primes : ∀ x ∈ c2, x.1.Prime := by
  intro x hx; simp only [c2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma c3_primes : ∀ x ∈ c3, x.1.Prime := by
  intro x hx; simp only [c3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma c4_primes : ∀ x ∈ c4, x.1.Prime := by
  intro x hx; simp only [c4, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma c5_primes : ∀ x ∈ c5, x.1.Prime := by
  intro x hx; simp only [c5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma c6_primes : ∀ x ∈ c6, x.1.Prime := by
  intro x hx; simp only [c6, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma c7_primes : ∀ x ∈ c7, x.1.Prime := by
  intro x hx; simp only [c7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem OMA.solution : OMA.R_oeis_a189024_R1.H1 := by
  intro n hn1 hn2
  by_cases h1 : n ≤ 368
  · exact chainOk_sound 127 c1 368 c1_ok c1_primes n (by omega) h1
  · by_cases h2 : n ≤ 754
    · exact chainOk_sound 369 c2 754 c2_ok c2_primes n (by omega) h2
    · by_cases h3 : n ≤ 1264
      · exact chainOk_sound 755 c3 1264 c3_ok c3_primes n (by omega) h3
      · by_cases h4 : n ≤ 1957
        · exact chainOk_sound 1265 c4 1957 c4_ok c4_primes n (by omega) h4
        · by_cases h5 : n ≤ 2805
          · exact chainOk_sound 1958 c5 2805 c5_ok c5_primes n (by omega) h5
          · by_cases h6 : n ≤ 3822
            · exact chainOk_sound 2806 c6 3822 c6_ok c6_primes n (by omega) h6
            · exact chainOk_sound 3823 c7 5000 c7_ok c7_primes n (by omega) hn2
