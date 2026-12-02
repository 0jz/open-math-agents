import OMAStatements.S_mo_348612
import Mathlib
open OMA.S_mo_348612
private abbrev G := Equiv.Perm (Fin 3)
private abbrev A := MonoidAlgebra ℂ G
private abbrev x : G := Equiv.swap 0 1
private abbrev y : G := Equiv.swap 1 2
private abbrev z : G := Equiv.swap 2 0
private lemma casesG (g : G) : g = 1 ∨ g = σ ∨ g = σ*σ ∨ g = x ∨ g = y ∨ g = z := by revert g; decide
private lemma crit (f : A) : e σ * f = f * e σ ↔ f.coeff x = f.coeff y ∧ f.coeff y = f.coeff z := by
  have h : e σ * f = f * e σ ↔ ∀ g : G, f.coeff (σ⁻¹*g) = f.coeff (g*σ⁻¹) := by
    constructor
    · intro H g; simpa [e,MonoidAlgebra.coeff_single_mul_apply,MonoidAlgebra.coeff_mul_single_apply] using congrArg (fun a : A => a.coeff g) H
    · intro H; apply MonoidAlgebra.ext; ext g; simpa [e,MonoidAlgebra.coeff_single_mul_apply,MonoidAlgebra.coeff_mul_single_apply] using H g
  rw [h]; constructor
  · intro H; constructor
    · simpa only [inv_mul_cancel_left, show σ*x*σ⁻¹ = y by decide] using H (σ*x)
    · simpa only [inv_mul_cancel_left, show σ*y*σ⁻¹ = z by decide] using H (σ*y)
  · intro H g; rcases casesG g with rfl|rfl|rfl|rfl|rfl|rfl <;> first | solve | congr 1 <;> decide | convert H.1 using 1 <;> congr 1 <;> decide | convert H.2 using 1 <;> congr 1 <;> decide | convert H.1.trans H.2 using 1 <;> congr 1 <;> decide | convert H.1.symm using 1 <;> congr 1 <;> decide | convert H.2.symm using 1 <;> congr 1 <;> decide | convert (H.1.trans H.2).symm using 1 <;> congr 1 <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  constructor
  · intro f; rw [crit]; constructor
    · rintro ⟨h,k⟩
      let S := Submodule.span ℂ {e 1, e σ, e (σ*σ), t}
      have M (a : A) (ha : a ∈ ({e 1, e σ, e (σ*σ), t} : Set A)) (c : ℂ) : c • a ∈ S := S.smul_mem c (Submodule.subset_span ha)
      have E : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ*σ) • e (σ*σ) + f.coeff x • t := by
        apply MonoidAlgebra.ext; ext g; rcases casesG g with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) [t,e,MonoidAlgebra.coeff_single,Finsupp.single_apply,h,k]
      rw [E]; exact S.add_mem (S.add_mem (S.add_mem (M _ (by simp) _) (M _ (by simp) _)) (M _ (by simp) _)) (M _ (by simp) _)
    · intro H; induction H using Submodule.span_induction with
      | mem a ha => rcases ha with rfl|rfl|rfl|ha <;> try obtain rfl := Set.mem_singleton_iff.mp ha
                    all_goals simp (disch := decide) [e,t,MonoidAlgebra.coeff_single,Finsupp.single_apply]
      | zero => simp
      | add a b ha hb ia ib => simp_all
      | smul c a ha ia => simp_all
  · rw [Fintype.linearIndependent_iff]; intro c H i
    have h (g : G) := congrArg (fun a : A => a.coeff g) H
    fin_cases i
    · simpa (disch := decide) [Fin.sum_univ_four,t,e,Finsupp.single_apply] using h 1
    · simpa (disch := decide) [Fin.sum_univ_four,t,e,Finsupp.single_apply] using h σ
    · simpa (disch := decide) [Fin.sum_univ_four,t,e,Finsupp.single_apply] using h (σ*σ)
    · simpa (disch := decide) [Fin.sum_univ_four,t,e,Finsupp.single_apply] using h x
