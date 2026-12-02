import OMAStatements.S_mo_389353
import Mathlib

theorem OMA.W251.aux.{u} : type_of% @OMA.S_mo_389353.main.{u} := by
  intro X _ _ f V _ hL _ z hz N hN r hr ε _ hV
  rintro ⟨n, y, h0, hn, hy⟩
  have hx : f (f^[N] z) ≠ f^[N] z := by
    intro h
    apply hz
    have h2 : f^[N] (f z) = f^[N] z := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact h
    exact (f.injective.iterate N) h2
  have hab := hL _ hx
  have hb : V (f^[N] z) ∉ V '' {p : X | f p = p} := by
    intro hc
    exact hN N le_rfl _ hc (by simp)
  have ha : V (f (f^[N] z)) ∉ V '' {p : X | f p = p} := by
    intro hc
    have := hN (N + 1) (Nat.le_succ N) _ hc
    rw [Function.iterate_succ_apply'] at this
    exact this (by simp)
  obtain ⟨hra, hra'⟩ := hr _ ha
  obtain ⟨hrb, -⟩ := hr _ hb
  have h4 := min_le_right (min (r (V (f (f^[N] z)))) (r (V (f^[N] z))))
              ((V (f^[N] z) - V (f (f^[N] z))) / 2)
  have h4' := min_le_left (min (r (V (f (f^[N] z)))) (r (V (f^[N] z))))
              ((V (f^[N] z) - V (f (f^[N] z))) / 2)
  have h5 := min_le_left (r (V (f (f^[N] z)))) (r (V (f^[N] z)))
  have key : ∀ i : ℕ, i ≤ n → V (y (i + 1)) < V (f (f^[N] z)) +
      min (min (r (V (f (f^[N] z)))) (r (V (f^[N] z))))
              ((V (f^[N] z) - V (f (f^[N] z))) / 2) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h2 := hV _ _ (hy 0 (by omega))
      rw [h0] at h2
      have h3 := (abs_lt.mp h2).1
      linarith
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hV _ _ (hy (i + 1) (by omega))
      have h3 := (abs_lt.mp h2).1
      have h6 := hra' (y (i + 1)) (by linarith)
      linarith
  have h1 := key n le_rfl
  rw [hn] at h1
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_389353.main := OMA.W251.aux
