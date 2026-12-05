import OMAStatements.S_arxiv_2309_01388
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  refine ⟨∑ i, (-(r i)).toNat + 1, fun n hn => ?_⟩
  have hgen : ∀ i, ∃ p : Polynomial k, Polynomial.toLaurent p = orbit n (g i) ∧
      Polynomial.eval 0 p = x₀ (g i) := by
    intro i
    by_cases hx : x (g i) = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [weights, hx]
        simp
      · rw [limitValue, hx]
        simp
    · have hl := hasLimit i hx
      by_cases hl0 : l i = 0
      · have hx0 : x₀ (g i) = x (g i) := by rw [limitValue, if_pos hl0]
        have hr : r i = 0 := fixed i (by rw [hx0]; exact hx)
        refine ⟨Polynomial.C (x (g i)), ?_, ?_⟩
        · rw [weights, hl0, hr]
          simp
        · rw [hx0]
          simp
      · have hri : (-(r i)).toNat ≤ ∑ j, (-(r j)).toNat :=
          Finset.single_le_sum (f := fun j => (-(r j)).toNat) (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        have h1 : 1 ≤ l i := by omega
        have h2 : (n : ℤ) ≤ n * l i := le_mul_of_one_le_right (Int.natCast_nonneg n) h1
        have hpos : 1 ≤ (n : ℤ) * l i + r i := by omega
        obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℤ) * l i + r i = (d : ℤ) :=
          ⟨((n : ℤ) * l i + r i).toNat, by omega⟩
        have hd1 : d ≠ 0 := by omega
        refine ⟨Polynomial.C (x (g i)) * Polynomial.X ^ d, ?_, ?_⟩
        · rw [weights, hd, Polynomial.toLaurent_C_mul_X_pow]
        · rw [limitValue, if_neg hl0, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, zero_pow hd1, mul_zero]
  choose p hp1 hp2 using hgen
  have hmem : ∀ a, orbit n a ∈ (Polynomial.toLaurentAlg (R := k)).range := by
    intro a
    have hle : Algebra.adjoin k (Set.range g) ≤
        ((Polynomial.toLaurentAlg (R := k)).range).comap (orbit n) := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      exact ⟨p i, hp1 i⟩
    rw [generates] at hle
    exact hle Algebra.mem_top
  have hinj : Function.Injective (Polynomial.toLaurentAlg (R := k)) := by
    intro a b hab
    rw [Polynomial.toLaurentAlg_apply, Polynomial.toLaurentAlg_apply] at hab
    exact Polynomial.toLaurent_injective hab
  let e := AlgEquiv.ofInjective (Polynomial.toLaurentAlg (R := k)) hinj
  let ext' : A →ₐ[k] Polynomial k :=
    (e.symm : _ →ₐ[k] Polynomial k).comp ((orbit n).codRestrict _ hmem)
  have hext : ∀ a, Polynomial.toLaurent (ext' a) = orbit n a := by
    intro a
    have h := e.apply_symm_apply ((orbit n).codRestrict _ hmem a)
    exact congrArg Subtype.val h
  refine ⟨ext', AlgHom.ext fun a => hext a, ?_⟩
  apply AlgHom.ext_of_adjoin_eq_top generates
  rintro _ ⟨i, rfl⟩
  have hpi : ext' (g i) = p i :=
    Polynomial.toLaurent_injective ((hext (g i)).trans (hp1 i).symm)
  show Polynomial.aeval (0 : k) (ext' (g i)) = x₀ (g i)
  rw [hpi, Polynomial.coe_aeval_eq_eval]
  exact hp2 i
