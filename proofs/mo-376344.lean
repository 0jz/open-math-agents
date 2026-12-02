import OMAStatements.S_mo_376344
import Mathlib

namespace OMA.W256H

structure Hz where
  a : ℤ
  b : ℤ
  c : ℤ

lemma hz_ext (p q : Hz) (h1 : p.a = q.a) (h2 : p.b = q.b) (h3 : p.c = q.c) : p = q := by
  cases p; cases q; simp only at h1 h2 h3; subst h1 h2 h3; rfl

instance : Mul Hz := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c + p.a * q.b⟩⟩
instance : One Hz := ⟨⟨0, 0, 0⟩⟩
instance : Inv Hz := ⟨fun p => ⟨-p.a, -p.b, -p.c + p.a * p.b⟩⟩

@[simp] lemma mul_a (p q : Hz) : (p * q).a = p.a + q.a := rfl
@[simp] lemma mul_b (p q : Hz) : (p * q).b = p.b + q.b := rfl
@[simp] lemma mul_c (p q : Hz) : (p * q).c = p.c + q.c + p.a * q.b := rfl
@[simp] lemma one_a : (1 : Hz).a = 0 := rfl
@[simp] lemma one_b : (1 : Hz).b = 0 := rfl
@[simp] lemma one_c : (1 : Hz).c = 0 := rfl
@[simp] lemma inv_a (p : Hz) : (p⁻¹).a = -p.a := rfl
@[simp] lemma inv_b (p : Hz) : (p⁻¹).b = -p.b := rfl
@[simp] lemma inv_c (p : Hz) : (p⁻¹).c = -p.c + p.a * p.b := rfl

instance : Group Hz where
  mul_assoc p q r := by refine hz_ext _ _ ?_ ?_ ?_ <;> simp <;> ring
  one_mul p := by refine hz_ext _ _ ?_ ?_ ?_ <;> simp
  mul_one p := by refine hz_ext _ _ ?_ ?_ ?_ <;> simp
  inv_mul_cancel p := by refine hz_ext _ _ ?_ ?_ ?_ <;> simp <;> ring

def psi {G : Type*} (f : G → Hz) (w : Fin 2 → G) : ℤ :=
  2 * (f (w 0)).a * (f (w 1)).c + ((f (w 0)).a ^ 2 - (f (w 0)).a) * (f (w 1)).b


universe v

@[simp] lemma down_mul (p q : ULift.{v} Hz) : (p * q).down = p.down * q.down := rfl
@[simp] lemma down_inv (p : ULift.{v} Hz) : (p⁻¹).down = (p.down)⁻¹ := rfl

theorem key : ¬ OMA.S_mo_376344.ActsTrivially (Subgroup.center (ULift.{v} Hz)) (⟨⟨1, 0, 0⟩⟩ : ULift.{v} Hz) := by
  intro h
  let G := ULift.{v} Hz
  let Φ : OMA.S_mo_376344.Chains G 2 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (psi ULift.down)
  let x : G := ⟨⟨1, 0, 0⟩⟩
  let y : G := ⟨⟨0, 1, 0⟩⟩
  let k : G := ⟨⟨0, 0, 1⟩⟩
  have hm : ∀ p q : G, (p * q).down = p.down * q.down := fun _ _ => rfl
  have hi : ∀ p : G, (p⁻¹).down = (p.down)⁻¹ := fun _ => rfl
  have hk : k ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply ULift.ext
    refine hz_ext _ _ ?_ ?_ ?_ <;> simp [k, hm] <;> ring
  have hbd : ∀ t, Φ (OMA.S_mo_376344.barBoundary G 2 t) = 0 := by
    intro t
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add t1 t2 h1 h2 => simp [h1, h2]
    | single w r =>
      simp [OMA.S_mo_376344.barBoundary, Φ, Fin.sum_univ_three, psi, Finsupp.linearCombination_single,
        Fin.contractNth, hm]
      ring
  have hK : ∀ s ∈ OMA.S_mo_376344.subgroupChains (Subgroup.center G) 2, Φ s = 0 := by
    intro s hs
    rw [OMA.S_mo_376344.subgroupChains, Finsupp.mem_supported] at hs
    simp only [Φ, Finsupp.linearCombination_apply]
    apply Finset.sum_eq_zero
    intro w hw
    have h0 := hs hw 0
    rw [Subgroup.mem_center_iff] at h0
    have := congrArg (fun p : G => p.down.c) (h0 y)
    simp [y, hm] at this
    simp [psi, this]
  let z : OMA.S_mo_376344.Chains G 2 := Finsupp.single ![x, y] 1 - Finsupp.single ![y, x] 1 -
    Finsupp.single ![k, y * x] 1
  have e1 : k * (y * x) = x * y := by
    apply ULift.ext; refine hz_ext _ _ ?_ ?_ ?_ <;> simp [k, x, y, hm]
  have hz : OMA.S_mo_376344.barBoundary G 1 z ∈ OMA.S_mo_376344.subgroupChains (Subgroup.center G) 1 := by
    have hb : ∀ a b : G, OMA.S_mo_376344.barBoundary G 1 (Finsupp.single ![a, b] 1) =
        Finsupp.single ![b] 1 - Finsupp.single ![a * b] 1 + Finsupp.single ![a] 1 := by
      intro a b
      have t1 : (fun _ : Fin 1 => b) = ![b] := by
        funext i; fin_cases i; rfl
      have t2 : Fin.contractNth 0 (fun x1 x2 => x1 * x2) (![a, b] : Fin 2 → G) = ![a * b] := by
        funext i; fin_cases i; rfl
      have t3 : Fin.contractNth 1 (fun x1 x2 => x1 * x2) (![a, b] : Fin 2 → G) = ![a] := by
        funext i; fin_cases i; rfl
      simp [OMA.S_mo_376344.barBoundary, Fin.sum_univ_two, t2, t3]
      rw [t1]
      abel
    have : OMA.S_mo_376344.barBoundary G 1 z = -Finsupp.single ![k] 1 := by
      simp only [z, map_sub, hb, e1]
      abel
    rw [this]
    apply Submodule.neg_mem
    apply Finsupp.single_mem_supported
    intro i
    fin_cases i
    exact hk
  obtain ⟨r, ⟨t, rfl⟩, s, hs, hrs⟩ := Submodule.mem_sup.1 (h.2 1 z hz)
  have := congrArg Φ hrs
  rw [map_add, hbd, hK s hs] at this
  simp [z, Φ, OMA.S_mo_376344.conjugation, psi, x, y, k, hm, hi] at this

end OMA.W256H

open OMA.W256H in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376344.main) := by
  intro h
  apply key (h _ _ _ ?_)
  intro t ht
  rw [Subgroup.mem_center_iff] at ht
  exact ht _
