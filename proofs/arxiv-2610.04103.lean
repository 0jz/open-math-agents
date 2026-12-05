import OMAStatements.S_arxiv_2610_04103
import Mathlib

open OMA.S_arxiv_2610_04103

theorem OMA.aux_exp_2610 (z s : ℂ) (h : Complex.exp z * (1 - Complex.exp (-s)) = 1) :
    Complex.exp z ≠ 0 ∧ Complex.exp z ≠ 1 ∧
    Complex.exp (ipi - z + s) = 1 / (1 - Complex.exp z) ∧
    Complex.exp (-s) = 1 - 1 / Complex.exp z := by
  have hz := Complex.exp_ne_zero z
  have hs := Complex.exp_ne_zero s
  have h1 : Complex.exp z ≠ 1 := by
    intro h1
    rw [h1, one_mul] at h
    exact Complex.exp_ne_zero (-s) (by linear_combination -h)
  have h5 : 1 - Complex.exp (-s) = 1 / Complex.exp z := by
    rw [eq_div_iff hz]
    linear_combination h
  have h4 : Complex.exp (-s) = 1 - 1 / Complex.exp z := by
    linear_combination (-1 : ℂ) * h5
  refine ⟨hz, h1, ?_, h4⟩
  have h1' : (1 : ℂ) - Complex.exp z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  rw [Complex.exp_neg] at h
  have h2 : Complex.exp z * (1 - (Complex.exp s)⁻¹) * Complex.exp s =
      Complex.exp z * (Complex.exp s - 1) := by
    rw [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hs]
  have hE : Complex.exp z * (Complex.exp s - 1) = Complex.exp s := by
    rw [← h2, h, one_mul]
  have hipi : Complex.exp ipi = -1 := Complex.exp_pi_mul_I
  rw [Complex.exp_add, Complex.exp_sub, hipi, div_mul_eq_mul_div, div_eq_div_iff hz h1']
  linear_combination hE

theorem OMA.aux_exp2_2610 (z w : ℂ) (hz : Complex.exp z ≠ 0)
    (h : Complex.exp w = 1 - 1 / Complex.exp z) :
    Complex.exp z * (1 - Complex.exp (-(-w))) = 1 := by
  rw [neg_neg, h]
  have e : Complex.exp z * (1 - (1 - 1 / Complex.exp z)) = Complex.exp z * (1 / Complex.exp z) := by
    ring
  rw [e, mul_one_div_cancel hz]

theorem OMA.aux_2610 {n : ℕ} {F : Type} [AddCommGroup F] [Module ℂ F]
    (G H J : Vec n →ₗ[ℂ] Vec n) (Φ : F ≃ₗ[ℂ] homogeneous G H J) (k a b : Vec n)
    (hab : (G - H) a - (J - H) b + H (fun _ => ipi) = k) :
    Set.BijOn (fun x => liftTriple (a + (Φ x).val.1) (b + (Φ x).val.2))
      {x | ∀ i, Complex.exp ((a + (Φ x).val.1) i) *
        (1 - Complex.exp (-((b + (Φ x).val.2) i))) = 1}
      (lifts G H J k) := by
  have hker : ∀ x : F, (G - H) (Φ x).val.1 - (J - H) (Φ x).val.2 = 0 := by
    intro x
    have h := (Φ x).property
    have h' : ((G - H).coprod (-(J - H))) (Φ x).val = 0 := h
    rw [LinearMap.coprod_apply, LinearMap.neg_apply] at h'
    rw [sub_eq_add_neg]
    exact h'
  have hlin : ∀ Z S : Vec n, G Z + H ((fun _ => ipi) - Z + S) + J (-S) =
      (G - H) Z - (J - H) S + H (fun _ => ipi) := by
    intro Z S
    simp only [map_add, map_sub, map_neg, LinearMap.sub_apply]
    abel
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · show (a + (Φ x).val.1) + ((fun _ => ipi) - (a + (Φ x).val.1) + (b + (Φ x).val.2)) +
        -(b + (Φ x).val.2) = fun _ => ipi
      abel
    · show G (a + (Φ x).val.1) + H ((fun _ => ipi) - (a + (Φ x).val.1) + (b + (Φ x).val.2)) +
        J (-(b + (Φ x).val.2)) = k
      rw [hlin, ← hab]
      simp only [map_add]
      linear_combination hker x
    · intro i
      exact OMA.aux_exp_2610 _ _ (hx i)
  · intro x _ y _ hxy
    simp only [liftTriple, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    have e1 : (Φ x).val.1 = (Φ y).val.1 := add_left_cancel h1
    have e2 : (Φ x).val.2 = (Φ y).val.2 := add_left_cancel (neg_injective h3)
    exact Φ.injective (Subtype.ext (Prod.ext e1 e2))
  · rintro ⟨Z, Z', Z''⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hZ' : Z' = (fun _ => ipi) - Z + -Z'' := by
      rw [← h1]
      abel
    have hφ : (Z - a, -Z'' - b) ∈ homogeneous G H J := by
      show ((G - H).coprod (-(J - H))) (Z - a, -Z'' - b) = 0
      rw [LinearMap.coprod_apply, LinearMap.neg_apply]
      have e := hlin Z (-Z'')
      rw [← hZ', neg_neg, h2, ← hab] at e
      simp only [map_sub]
      linear_combination -e
    obtain ⟨x, hx⟩ : ∃ x, Φ x = ⟨(Z - a, -Z'' - b), hφ⟩ := ⟨Φ.symm _, Φ.apply_symm_apply _⟩
    have hx1 : (Φ x).val.1 = Z - a := by rw [hx]
    have hx2 : (Φ x).val.2 = -Z'' - b := by rw [hx]
    have ea : a + (Z - a) = Z := by abel
    have eb : b + (-Z'' - b) = -Z'' := by abel
    refine ⟨x, ?_, ?_⟩
    · intro i
      rw [hx1, hx2, ea, eb]
      exact OMA.aux_exp2_2610 (Z i) (Z'' i) (h3 i).1 (h3 i).2.2.2
    · show liftTriple (a + (Φ x).val.1) (b + (Φ x).val.2) = (Z, Z', Z'')
      rw [hx1, hx2, ea, eb]
      unfold liftTriple
      rw [neg_neg, ← hZ']

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103.main := by
  intro n F _ _ G H J Φ κ u p₀ r₀ q r A B e η a b hη he
  refine OMA.aux_2610 G H J Φ _ a b ?_
  have hc : (fun _ : Fin (n + 1) => ipi) = ipi • (fun _ : Fin (n + 1) => (1 : ℂ)) := by
    funext i
    simp
  have hH : H (fun _ => ipi) = ipi • H (fun _ => (1 : ℂ)) := by
    rw [hc, LinearMap.map_smul]
  have ha : A a - B b = ipi • η + u • e := by
    rw [← hη, ← he]
    simp only [a, b, map_add, map_smul, smul_sub]
    abel
  show A a - B b + H (fun _ => ipi) = ipi • (fun i => (κ i : ℂ)) + u • e
  rw [ha, hH]
  simp only [η, smul_sub]
  abel
