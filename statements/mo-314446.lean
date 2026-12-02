import Mathlib
/-! # Induced homomorphism on cohomology of symmetric group 3
https://mathoverflow.net/questions/314446

Use the homogeneous resolution on the contractible free simplicial S₃-set ES₃, also a free resolution upon restriction to A₃. Thus restriction simply forgets part of the equivariance. -/
namespace OMA.S_mo_314446
abbrev G := Equiv.Perm (Fin 3)
abbrev C (n : ℕ) := (Fin (n+1) → G) → ℤ
def shift {n : ℕ} (g : G) (f : C n) : C n := fun x => f (fun j => g * x j)
def invC {n : ℕ} (H : Subgroup G) (f : C n) := ∀ g ∈ H, shift g f = f
def d {n : ℕ} (f : C n) : C (n+1) := fun x => ∑ i : Fin (n+2), (-1 : ℤ)^i.val * f (x ∘ i.succAbove)
def cycles (H : Subgroup G) (n : ℕ) : AddSubgroup (C n) where
  carrier := {f | invC H f ∧ d f = 0}
  zero_mem' := ⟨fun _ _ => rfl, funext fun x => by simp [d]⟩
  add_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    exact ⟨fun g hg => congrArg₂ (· + ·) (ha g hg) (hb g hg), funext fun x => by simpa [d, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) (congrFun da x) (congrFun db x)⟩
  neg_mem' := by
    rintro a ⟨ha, da⟩
    exact ⟨fun g hg => congrArg Neg.neg (ha g hg), funext fun x => by simpa [d] using congrArg Neg.neg (congrFun da x)⟩
def boundaries (H : Subgroup G) (n : ℕ) : AddSubgroup (cycles H (n+1)) where
  carrier := {a | ∃ b : C n, invC H b ∧ d b = a.val}
  zero_mem' := ⟨0, fun _ _ => rfl, funext fun x => by simp [d]⟩
  add_mem' := by
    rintro a b ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨u+v, fun g hg => congrArg₂ (· + ·) (hu g hg) (hv g hg), funext fun x => by simpa [d, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) (congrFun eu x) (congrFun ev x)⟩
  neg_mem' := by
    rintro a ⟨u, hu, eu⟩
    exact ⟨-u, fun g hg => congrArg Neg.neg (hu g hg), funext fun x => by simpa [d] using congrArg Neg.neg (congrFun eu x)⟩
noncomputable abbrev Coh (H : Subgroup G) (n : ℕ) := cycles H (n+1) ⧸ boundaries H n
/-- Given the stated computation of the source group, some class restricts nontrivially. Here n+1 is the cohomological degree. -/
theorem main : ∀ k n : ℕ, 0 < k → n+1 = 4*k → Nonempty (Coh ⊤ n ≃+ ZMod 6) → ∃ a : cycles ⊤ (n+1), ¬ ∃ b : C n, invC (alternatingGroup (Fin 3)) b ∧ d b = a.val := by sorry
end OMA.S_mo_314446
