import OMAStatements.S_arxiv_2309_09918

namespace OMA.S_arxiv_2309_09918

private lemma cf2 (a b : ℤ) (hb : (b : ℚ) ≠ 0) :
    cf [a, b] = ((a : ℚ) * b + 1) / b := by
  simp only [cf]
  field_simp

private lemma cf3 (a b c : ℤ) (hc : (c : ℚ) ≠ 0) (hbc : (b : ℚ) * c + 1 ≠ 0) :
    cf [a, b, c] = ((a : ℚ) * (b * c + 1) + c) / (b * c + 1) := by
  have h1 : (b : ℚ) + 1 / c = (b * c + 1) / c := by field_simp
  simp only [cf]
  rw [h1]
  field_simp

private lemma cf4 (a b c d : ℤ) (hd : (d : ℚ) ≠ 0) (hcd : (c : ℚ) * d + 1 ≠ 0)
    (hbcd : (b : ℚ) * (c * d + 1) + d ≠ 0) :
    cf [a, b, c, d] = ((a : ℚ) * (b * (c * d + 1) + d) + (c * d + 1)) /
      (b * (c * d + 1) + d) := by
  have h1 : (c : ℚ) + 1 / d = (c * d + 1) / d := by field_simp
  have h2 : (b : ℚ) + 1 / ((c * d + 1) / d) = (b * (c * d + 1) + d) / (c * d + 1) := by
    field_simp
  simp only [cf]
  rw [h1, h2]
  field_simp

private lemma cf5 (a b c d e : ℤ) (he : (e : ℚ) ≠ 0) (hde : (d : ℚ) * e + 1 ≠ 0)
    (hcde : (c : ℚ) * (d * e + 1) + e ≠ 0)
    (hbcde : (b : ℚ) * (c * (d * e + 1) + e) + (d * e + 1) ≠ 0) :
    cf [a, b, c, d, e] =
      ((a : ℚ) * (b * (c * (d * e + 1) + e) + (d * e + 1)) + (c * (d * e + 1) + e)) /
      (b * (c * (d * e + 1) + e) + (d * e + 1)) := by
  have h1 : (d : ℚ) + 1 / e = (d * e + 1) / e := by field_simp
  have h2 : (c : ℚ) + 1 / ((d * e + 1) / e) = (c * (d * e + 1) + e) / (d * e + 1) := by
    field_simp
  have h3 : (b : ℚ) + 1 / ((c * (d * e + 1) + e) / (d * e + 1)) =
      (b * (c * (d * e + 1) + e) + (d * e + 1)) / (c * (d * e + 1) + e) := by
    field_simp
  simp only [cf]
  rw [h1, h2, h3]
  field_simp

private lemma w_main : ∀ w v u : ℤ, ((w = 1 ∧ u = -1 ∧ 2 ≤ |v|) ∨ (2 ≤ w ∧ 2 ≤ |u| ∧ 1 ≤ |v|)) →
    (0 < v → 0 < u → cf [2 * w, v, 2 * u] = cf [2 * w, v, 2 * u] ∧
      ∀ x ∈ [2 * w, v, 2 * u], 0 < x) ∧
    (v = 1 → u ≤ -2 → cf [2 * w, v, 2 * u] = cf [2 * w + 1, -2 * u - 1] ∧
      ∀ x ∈ [2 * w + 1, -2 * u - 1], 0 < x) ∧
    (2 ≤ v → u = -1 → cf [2 * w, v, 2 * u] = cf [2, v - 1, 2] ∧
      ∀ x ∈ [2, v - 1, 2], 0 < x) ∧
    (2 ≤ v → u ≤ -2 → cf [2 * w, v, 2 * u] = cf [2 * w, v - 1, 1, -2 * u - 1] ∧
      ∀ x ∈ [2 * w, v - 1, 1, -2 * u - 1], 0 < x) ∧
    (v = -1 → 2 ≤ u → cf [2 * w, v, 2 * u] = cf [2 * w - 2, 1, 2 * u - 2] ∧
      ∀ x ∈ [2 * w - 2, 1, 2 * u - 2], 0 < x) ∧
    (v = -2 → 2 ≤ u → cf [2 * w, v, 2 * u] = cf [2 * w - 1, 2, 2 * u - 1] ∧
      ∀ x ∈ [2 * w - 1, 2, 2 * u - 1], 0 < x) ∧
    (v ≤ -3 → 2 ≤ u → cf [2 * w, v, 2 * u] = cf [2 * w - 1, 1, -v - 2, 1, 2 * u - 1] ∧
      ∀ x ∈ [2 * w - 1, 1, -v - 2, 1, 2 * u - 1], 0 < x) ∧
    (v = -1 → u ≤ -2 → cf [2 * w, v, 2 * u] = cf [2 * w - 1, -2 * u + 1] ∧
      ∀ x ∈ [2 * w - 1, -2 * u + 1], 0 < x) ∧
    (v ≤ -2 → u = -1 → cf [2 * w, v, 2 * u] = cf [1, 1, -v - 1, 2] ∧
      ∀ x ∈ [1, 1, -v - 1, 2], 0 < x) ∧
    (v ≤ -2 → u ≤ -2 → cf [2 * w, v, 2 * u] = cf [2 * w - 1, 1, -v - 1, -2 * u] ∧
      ∀ x ∈ [2 * w - 1, 1, -v - 1, -2 * u], 0 < x) := by
  intro w v u hcond
  have hw1 : 1 ≤ w := by rcases hcond with ⟨rfl, _, _⟩ | ⟨hw, _, _⟩ <;> omega
  have hw_of_u_ne : u ≠ -1 → 2 ≤ w := by
    intro hu; rcases hcond with ⟨_, rfl, _⟩ | ⟨hw, _, _⟩
    · exact absurd rfl hu
    · exact hw
  have hw_of_u_eq : u = -1 → w = 1 := by
    intro hu; rcases hcond with ⟨hw, _, _⟩ | ⟨_, habs, _⟩
    · exact hw
    · subst hu; norm_num at habs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hu
    refine ⟨rfl, ?_⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    have hw2 : 2 ≤ w := hw_of_u_ne (by omega)
    have huq : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3, cf2] <;> push_cast
      · rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      · linarith
      · linarith
      · linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · intro hv hu
    have hw : w = 1 := hw_of_u_eq hu
    subst hw; subst hu
    have hvq : (2 : ℚ) ≤ v := by exact_mod_cast hv
    refine ⟨?_, ?_⟩
    · rw [cf3, cf3] <;> push_cast
      · rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      · linarith
      · linarith
      · linarith
      · linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hw_of_u_ne (by omega)
    have hvq : (2 : ℚ) ≤ v := by exact_mod_cast hv
    have huq : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3, cf4] <;> push_cast
      · rw [div_eq_div_iff (by nlinarith) (by nlinarith)]; ring
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    have hw2 : 2 ≤ w := hw_of_u_ne (by omega)
    have huq : (2 : ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3, cf3] <;> push_cast
      · rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      · linarith
      · linarith
      · linarith
      · linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    have hw2 : 2 ≤ w := hw_of_u_ne (by omega)
    have huq : (2 : ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3, cf3] <;> push_cast
      · rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      · linarith
      · linarith
      · linarith
      · linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hw_of_u_ne (by omega)
    have hvq : (v : ℚ) ≤ -3 := by exact_mod_cast hv
    have huq : (2 : ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3, cf5] <;> push_cast
      · rw [div_eq_div_iff (by nlinarith) (by nlinarith)]; ring
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    have hw2 : 2 ≤ w := hw_of_u_ne (by omega)
    have huq : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3, cf2] <;> push_cast
      · rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      · linarith
      · linarith
      · linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · intro hv hu
    have hw : w = 1 := hw_of_u_eq hu
    subst hw; subst hu
    have hvq : (v : ℚ) ≤ -2 := by exact_mod_cast hv
    refine ⟨?_, ?_⟩
    · rw [cf3, cf4] <;> push_cast
      · rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hw_of_u_ne (by omega)
    have hvq : (v : ℚ) ≤ -2 := by exact_mod_cast hv
    have huq : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3, cf4] <;> push_cast
      · rw [div_eq_div_iff (by nlinarith) (by nlinarith)]; ring
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega

end OMA.S_arxiv_2309_09918

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main := OMA.S_arxiv_2309_09918.w_main
