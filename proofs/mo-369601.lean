import OMAStatements.S_mo_369601
import Mathlib

def OMA.a4 : Fin 4 → Fin 4 := ![0, 0, 1, 1]
def OMA.b4 : Fin 4 → Fin 4 := ![0, 1, 1, 2]

def OMA.Fz (g : Equiv.Perm (Fin 4)) : ℤ :=
  ∑ r ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => ∀ i, OMA.a4 (g i) = OMA.a4 i),
    ∑ c ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => ∀ i, OMA.b4 (g i) = OMA.b4 i),
      if r * c = g then ((Equiv.Perm.sign c : ℤˣ) : ℤ) else 0

theorem OMA.Fz_g0 : OMA.Fz (Equiv.swap 0 2 * Equiv.swap 1 3) = 0 := by decide +kernel

theorem OMA.Fz_sq : ∑ h : Equiv.Perm (Fin 4),
    OMA.Fz h * OMA.Fz (h⁻¹ * (Equiv.swap 0 2 * Equiv.swap 1 3)) = 1 := by decide +kernel

theorem OMA.coeff_young_gen {n : ℕ} (a b : Fin n → Fin n) (g : Equiv.Perm (Fin n)) :
    (OMA.S_mo_369601.young a b).coeff g =
      ((∑ r ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => ∀ i, a (g i) = a i),
        ∑ c ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => ∀ i, b (g i) = b i),
          if r * c = g then ((Equiv.Perm.sign c : ℤˣ) : ℤ) else 0 : ℤ) : ℚ) := by
  unfold OMA.S_mo_369601.young
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, one_mul]
  push_cast
  exact Finset.sum_comm

theorem OMA.coeff_young_aux (g : Equiv.Perm (Fin 4)) :
    (OMA.S_mo_369601.young OMA.a4 OMA.b4).coeff g = ((OMA.Fz g : ℤ) : ℚ) :=
  OMA.coeff_young_gen OMA.a4 OMA.b4 g

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369601.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 4 (by norm_num) OMA.a4 OMA.b4 (by decide)
  have h1 := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 4)) =>
    x.coeff (Equiv.swap 0 2 * Equiv.swap 1 3)) hc
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at h1
  simp only [OMA.coeff_young_aux] at h1
  rw [OMA.Fz_g0] at h1
  have h2 : (∑ h : Equiv.Perm (Fin 4), ((OMA.Fz h : ℤ) : ℚ) *
      ((OMA.Fz (h⁻¹ * (Equiv.swap 0 2 * Equiv.swap 1 3)) : ℤ) : ℚ)) = 1 := by
    have h3 := congrArg (Int.cast : ℤ → ℚ) OMA.Fz_sq
    push_cast at h3
    exact h3
  rw [h2] at h1
  norm_num at h1
