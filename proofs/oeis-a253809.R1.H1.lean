import OMAReductions.R_oeis_a253809_R1

-- Step oeis-a253809.R1.H1: hypothesis H1 of reduction oeis-a253809.R1
-- A kernel-checked Boolean search shows the only ordered Markoff triples with z at most 25
-- are (1,1,1), (1,1,2), (1,2,5), (1,5,13), so x and y are determined by z.

namespace OMAHelp_a253809

def chk : Bool := (List.range 26).all fun z => (List.range (z + 1)).all fun y =>
  (List.range (y + 1)).all fun x =>
    !(x * x + y * y + z * z == 3 * x * y * z && 0 < x) ||
      [(1, 1, 1), (1, 1, 2), (1, 2, 5), (1, 5, 13)].contains (x, y, z)

end OMAHelp_a253809

open OMA.S_oeis_a253809 OMAHelp_a253809 in
theorem OMA.solution : OMA.R_oeis_a253809_R1.H1 := by
  show ∀ x y x' y' z : ℕ, z ≤ 25 → IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z →
    x = x' ∧ y = y'
  have hc : chk = true := by decide +kernel
  have key : ∀ x y z : ℕ, z ≤ 25 → IsOrderedMarkoff x y z →
      (x, y, z) ∈ [(1, 1, 1), (1, 1, 2), (1, 2, 5), (1, 5, 13)] := by
    intro x y z hz h
    obtain ⟨h0, h1, h2, h3⟩ := h
    unfold chk at hc
    simp only [List.all_eq_true, List.mem_range] at hc
    have := hc z (by omega) y (by omega) x (by omega)
    rw [← pow_two, ← pow_two, ← pow_two] at this
    simp only [h3, h0, beq_self_eq_true, Bool.and_true, decide_true, Bool.not_true,
      Bool.false_or, List.contains_iff_mem] at this
    exact this
  intro x y x' y' z hz h h'
  have k1 := key x y z hz h
  have k2 := key x' y' z hz h'
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k1 k2
  omega
