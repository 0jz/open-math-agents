import OMAStatements.S_mo_267905

/-!
# Proof of `mo-267905`

For any finite set `A : Finset ℤ` and elements `a, b, c, d ∈ A`, each of the four vertices
`0`, `a - b`, `c - d`, and `a + c - b - d` of the two-direction cube lies in `(A + A) - (A + A)`:
- `0 = (a + a) - (a + a)`
- `a - b = (a + a) - (b + a)`
- `c - d = (c + a) - (d + a)`
- `a + c - b - d = (a + c) - (b + d)`
-/

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  have mem_sd : ∀ u v w z : ℤ, u ∈ A → v ∈ A → w ∈ A → z ∈ A →
      (u + v) - (w + z) ∈ (A + A) - (A + A) := fun u v w z hu hv hw hz =>
    Finset.sub_mem_sub (Finset.add_mem_add hu hv) (Finset.add_mem_add hw hz)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · convert mem_sd a a a a ha ha ha ha using 1; ring
  · convert mem_sd a a b a ha ha hb ha using 1; ring
  · convert mem_sd c a d a hc ha hd ha using 1; ring
  · convert mem_sd a c b d ha hc hb hd using 1; ring
