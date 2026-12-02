import OMAStatements.S_mo_180011
import Mathlib

namespace OMA.W243

abbrev SL3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def a : SL3 := ⟨!![0, -1; 1, 0], by decide⟩

def b : SL3 := ⟨!![1, 1; 0, 1], by decide⟩

theorem gen : ∀ g : SL3, ∃ i : Fin 4, ∃ j k : Fin 3,
    g = a ^ (i : ℕ) * b ^ (j : ℕ) * a * b ^ (k : ℕ) := by
  decide +kernel

def Kp (g : SL3) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 + (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 1 = 0 ∨
    g = 1 ∨ g = -1

instance : DecidablePred Kp := fun g => by unfold Kp; infer_instance

theorem Kmul : ∀ g h : SL3, Kp g → Kp h → Kp (g * h) := by decide +kernel

theorem Kinv : ∀ g : SL3, Kp g → Kp g⁻¹ := by decide +kernel

theorem Kcenter : ∀ z : SL3, (∀ g : SL3, g * z = z * g) → Kp z := by decide +kernel

def K : Subgroup SL3 where
  carrier := {g | Kp g}
  one_mem' := Or.inr (Or.inl rfl)
  mul_mem' := fun hx hy => Kmul _ _ hx hy
  inv_mem' := fun hx => Kinv _ hx

theorem a_sq : ∀ g : SL3, g * a ^ 2 = a ^ 2 * g := by decide +kernel
theorem a_nc : ¬ ∀ g : SL3, g * a = a * g := by decide +kernel
theorem b_cube : b ^ 3 = 1 := by decide +kernel
theorem b_nc : ¬ ∀ g : SL3, g * b = b * g := by decide +kernel
theorem Ka : Kp a := by decide +kernel
theorem Kb : ¬ Kp b := by decide +kernel
theorem Kbab : Kp (b * a * b⁻¹) := by decide +kernel
theorem Kbab' : Kp (b⁻¹ * a * b) := by decide +kernel

end OMA.W243

open OMA.W243 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180011.main) := by
  intro h
  let π : SL3 →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3) :=
    QuotientGroup.mk' (Subgroup.center SL3)
  have hπ : ∀ g, π g = 1 ↔ g ∈ Subgroup.center SL3 := fun g => QuotientGroup.eq_one_iff g
  have hA : orderOf (π a) = 2 := by
    apply orderOf_eq_prime
    · rw [← map_pow, hπ, Subgroup.mem_center_iff]; exact a_sq
    · rw [Ne, hπ, Subgroup.mem_center_iff]; exact a_nc
  have hB : orderOf (π b) = 3 := by
    apply orderOf_eq_prime
    · rw [← map_pow, b_cube, map_one]
    · rw [Ne, hπ, Subgroup.mem_center_iff]; exact b_nc
  have h2 : Subgroup.closure ({π a, π b} : Set _) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL3) x
    obtain ⟨i, j, k, rfl⟩ := gen g
    have ha : π a ∈ Subgroup.closure ({π a, π b} : Set _) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hb : π b ∈ Subgroup.closure ({π a, π b} : Set _) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    show π _ ∈ _
    simp only [map_mul, map_pow]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.pow_mem _ ha _) (Subgroup.pow_mem _ hb _)) ha) (Subgroup.pow_mem _ hb _)
  have h3 := (h (ZMod 3) (π a) (π b) hA hB).mpr h2
  have hle : Subgroup.closure ({π a, π b * π a * (π b)⁻¹, (π b)⁻¹ * π a * π b} : Set _) ≤
      K.map π := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨a, Ka, rfl⟩
    · exact ⟨b * a * b⁻¹, Kbab, by simp⟩
    · exact ⟨b⁻¹ * a * b, Kbab', by simp⟩
  rw [h3] at hle
  obtain ⟨k, hk, hkb⟩ := hle (Subgroup.mem_top (π b))
  have hz : k⁻¹ * b ∈ Subgroup.center SL3 := by
    rw [← hπ, map_mul, map_inv, hkb, inv_mul_cancel]
  have hKz : Kp (k⁻¹ * b) := Kcenter _ (Subgroup.mem_center_iff.mp hz)
  have : Kp (k * (k⁻¹ * b)) := Kmul _ _ hk hKz
  rw [mul_inv_cancel_left] at this
  exact Kb this

