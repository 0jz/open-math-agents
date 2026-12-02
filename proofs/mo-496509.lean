import OMAStatements.S_mo_496509
import Mathlib

namespace OMA.P279b

theorem h10 : (1 : ZMod 2) ≠ 0 := by decide

theorem z01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

def e (z : ZMod 2) : ℚ := if z = 0 then 1 else -1

theorem e_add (u v : ZMod 2) : e (u + v) = e u * e v := by
  rcases z01 u with rfl | rfl <;> rcases z01 v with rfl | rfl <;> norm_num [e] <;> decide

theorem e_zero : e 0 = 1 := by simp [e]


theorem ind_eq (z : ZMod 2) : (if z = 0 then (0 : ℚ) else 1) = (1 - e z) / 2 := by
  rcases z01 z with rfl | rfl <;> simp [e]

theorem e_inj (u v : ZMod 2) (h : e u = e v) : u = v := by
  rcases z01 u with rfl | rfl <;> rcases z01 v with rfl | rfl <;> first | rfl | (simp [e] at h; norm_num at h)

open Classical in
theorem sm_cast {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (f : V →ₗ[ZMod 2] ZMod 2) :
    ((OMA.S_mo_496509.signedMultiplicity l b f : ℤ) : ℚ) =
      ∑ i ∈ Finset.univ.filter (fun j => l j = f), e (b i) := by
  classical
  unfold OMA.S_mo_496509.signedMultiplicity
  push_cast
  apply Finset.sum_congr (by ext; simp)
  intro i _
  split_ifs <;> simp_all [e]

open Classical in
theorem sm_out {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (f : V →ₗ[ZMod 2] ZMod 2)
    (hf : ∀ i, l i ≠ f) : OMA.S_mo_496509.signedMultiplicity l b f = 0 := by
  classical
  unfold OMA.S_mo_496509.signedMultiplicity
  apply Finset.sum_eq_zero
  intro i hi
  simp at hi
  exact absurd hi (hf i)

open Classical in
theorem repr {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2)
    (T : Finset (V →ₗ[ZMod 2] ZMod 2)) (hT : ∀ i, l i ∈ T) (x : V) :
    ((OMA.S_mo_496509.weight l b x : ℤ) : ℚ) =
      ((m : ℚ) - ∑ f ∈ T, ((OMA.S_mo_496509.signedMultiplicity l b f : ℤ) : ℚ) * e (f x)) / 2 := by
  classical
  unfold OMA.S_mo_496509.weight
  push_cast
  simp only [ind_eq, sm_cast]
  have h1 : ∑ i : Fin m, (1 - e (l i x + b i)) / 2 =
      ((m : ℚ) - ∑ i : Fin m, e (b i) * e (l i x)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp [e_add, mul_comm]
  rw [h1]
  congr 2
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := l) (fun i _ => hT i)]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter] at hi
  rw [hi.2]

end OMA.P279b

open OMA.P279b in
theorem OMA.solution : type_of% @OMA.S_mo_496509.main := by
  classical
  intro V _ _ _ m l₀ l₁ b₀ b₁
  let T : Finset (V →ₗ[ZMod 2] ZMod 2) := Finset.univ.image l₀ ∪ Finset.univ.image l₁
  have hT0 : ∀ i, l₀ i ∈ T := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hT1 : ∀ i, l₁ i ∈ T := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  constructor
  · intro hw f
    by_cases hfT : f ∈ T
    · -- linear independence of characters
      let φ : (V →ₗ[ZMod 2] ZMod 2) → (Multiplicative V →* ℚ) := fun g =>
        { toFun := fun x => e (g (Multiplicative.toAdd x))
          map_one' := by simp [e_zero]
          map_mul' := by intro x y; simp [e_add] }
      have hφ : Function.Injective φ := by
        intro g g' h
        apply LinearMap.ext
        intro x
        apply e_inj
        have := DFunLike.congr_fun h (Multiplicative.ofAdd x)
        simpa [φ] using this
      have hli := (linearIndependent_monoidHom (Multiplicative V) ℚ).comp φ hφ
      have key := linearIndependent_iff'.mp hli T
        (fun g => ((OMA.S_mo_496509.signedMultiplicity l₀ b₀ g : ℤ) : ℚ) -
          ((OMA.S_mo_496509.signedMultiplicity l₁ b₁ g : ℤ) : ℚ)) (by
          funext x
          have h := hw (Multiplicative.toAdd x)
          have h' := congrArg (fun z : ℤ => (z : ℚ)) h
          rw [repr l₀ b₀ T hT0, repr l₁ b₁ T hT1] at h'
          simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
            Pi.zero_apply]
          have : ∑ g ∈ T, ((OMA.S_mo_496509.signedMultiplicity l₀ b₀ g : ℤ) : ℚ) * e (g (Multiplicative.toAdd x)) =
              ∑ g ∈ T, ((OMA.S_mo_496509.signedMultiplicity l₁ b₁ g : ℤ) : ℚ) * e (g (Multiplicative.toAdd x)) := by
            linarith
          rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
          rw [← this]
          apply Finset.sum_congr rfl
          intro g _
          simp [φ, sub_mul]) f hfT
      have : ((OMA.S_mo_496509.signedMultiplicity l₀ b₀ f : ℤ) : ℚ) =
          ((OMA.S_mo_496509.signedMultiplicity l₁ b₁ f : ℤ) : ℚ) := by
        simpa [sub_eq_zero] using key
      exact_mod_cast this
    · rw [sm_out l₀ b₀ f (fun i h => hfT (h ▸ hT0 i)), sm_out l₁ b₁ f (fun i h => hfT (h ▸ hT1 i))]
  · intro hs x
    have h0 := repr l₀ b₀ T hT0 x
    have h1 := repr l₁ b₁ T hT1 x
    simp only [hs] at h0
    exact_mod_cast h0.trans h1.symm

