import OMAStatements.S_mo_112458
import Mathlib

open Polynomial OMA.S_mo_112458

private lemma changed_degree {p : ℕ} [Fact p.Prime] {f : ℚ_[p][X]} {s : ℚ_[p]} {n : ℕ}
    (_hn : 1 ≤ n) (hs : s ≠ 0) (hf : IsObviousChange p f (C s * X ^ n)) : f.natDegree = n := by
  obtain ⟨a,b,c,d,ha,hc,rfl⟩ := hf
  have hlin : (C a * X + C b).natDegree = 1 := by simp [natDegree_add_C, ha]
  rw [natDegree_add_C, natDegree_C_mul hc, natDegree_comp, hlin, natDegree_C_mul hs, natDegree_X_pow, mul_one]

private lemma cubeUnit (u : ℤ_[2]) (hu : ‖u‖ = 1) : ∃ z : ℤ_[2], z^3 = u := by
  have hmap := (PadicInt.isUnit_iff.mpr hu).map (PadicInt.toZMod (p := 2))
  have hm : PadicInt.toZMod u = 1 := by
    have hn := hmap.ne_zero
    revert hn
    generalize PadicInt.toZMod u = v
    decide +revert
  have hk : 1-u ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
    change PadicInt.toZMod (1-u) = 0
    simp [hm]
  rw [PadicInt.ker_toZMod] at hk
  have hlt : ‖1-u‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) (fun e => hk (PadicInt.isUnit_iff.mpr e))
  have h3 : ‖(3 : ℤ_[2])‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    by_contra hc
    have hc' : (3 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := hc
    rw [← PadicInt.ker_toZMod] at hc'
    change PadicInt.toZMod (3 : ℤ_[2]) = 0 at hc'
    rw [map_ofNat] at hc'
    exact (by decide : (3 : ZMod 2) ≠ 0) hc'
  let F : ℤ_[2][X] := X^3 - C u
  have hh : ‖aeval (1 : ℤ_[2]) F‖ < ‖aeval (1 : ℤ_[2]) (derivative F)‖ ^ 2 := by
    simpa [F, derivative_sub, derivative_pow, h3] using hlt
  obtain ⟨z,hz,-⟩ := hensels_lemma hh
  exact ⟨z, sub_eq_zero.mp (by simpa [F] using hz)⟩

private lemma cubeFactor (y : ℚ_[2]) (hy : y ≠ 0) : ∃ i : Fin 3, ∃ z : ℚ_[2], (2 : ℚ_[2]) ^ (i : ℕ) * z ^ 3 = y := by
  let k := y.valuation
  let u := y / (2 : ℚ_[2]) ^ k
  have hnu : ‖u‖ = 1 := by
    have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
    rw [show u = _ from rfl, norm_div, norm_zpow, h2, Padic.norm_eq_zpow_neg_valuation hy]
    simp [k, zpow_neg, zpow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)]
  obtain ⟨w, hw⟩ := cubeUnit ⟨u,hnu.le⟩ hnu
  have he : (w : ℚ_[2])^3 = u := congrArg Subtype.val hw
  let i : Fin 3 := ⟨(k % 3).toNat, by omega⟩
  refine ⟨i, (2 : ℚ_[2])^(k / 3) * w, ?_⟩
  rw [mul_pow, he, ← zpow_natCast, ← zpow_natCast ((2 : ℚ_[2]) ^ _), ← zpow_mul, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
  have hi : ((i : ℕ) : ℤ) + k / 3 * (3 : ℕ) = k := by dsimp [i]; omega
  rw [hi]
  dsimp [u]
  field_simp

private lemma minimal_sub {K : Type*} [Field K] {T : Finset K[X]} (h : IsCover K T) :
    ∃ D ⊆ T, IsMinimalCover K D := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hm : ∀ D ⊂ T, ¬IsCover K D
    · exact ⟨T, Finset.Subset.rfl, h, hm⟩
    · push Not at hm
      obtain ⟨D,hD,hc⟩ := hm
      obtain ⟨E,hE,he⟩ := ih D hD hc
      exact ⟨E, hE.trans hD.subset, he⟩

private noncomputable def monoP (k d : ℕ) : ℚ_[2][X] := C ((2 : ℚ_[2])^k) * X^d

private lemma monoVal {k d : ℕ} {x : ℚ_[2]} (hx : x ≠ 0) :
    ((monoP k d).eval x).valuation = k + (d : ℤ) * x.valuation := by
  simp only [monoP, eval_mul, eval_C, eval_pow, eval_X]
  rw [Padic.valuation_mul (pow_ne_zero _ (by norm_num : (2:ℚ_[2]) ≠ 0)) (pow_ne_zero _ hx), Padic.valuation_pow, Padic.valuation_pow]
  have hv : (2 : ℚ_[2]).valuation = 1 := Padic.valuation_p (p := 2)
  simp [hv]

private noncomputable def familyP : Finset ℚ_[2][X] := by
  classical
  exact {monoP 1 3, monoP 2 3, monoP 0 9, monoP 3 9, monoP 6 9}

private lemma coverP : IsCover ℚ_[2] familyP := by
  intro y
  by_cases hy : y = 0
  · exact ⟨monoP 1 3, by simp [familyP], 0, by simp [monoP,hy]⟩
  obtain ⟨i,z,hz⟩ := cubeFactor y hy
  fin_cases i
  · have hzy : z ^ 3 = y := by simpa using hz
    have hzn : z ≠ 0 := fun e => hy (by simp [← hzy,e])
    obtain ⟨j,w,hw⟩ := cubeFactor z hzn
    rw [← hzy, ← hw]
    fin_cases j
    · exact ⟨monoP 0 9, by simp [familyP], w, by norm_num [monoP]; ring⟩
    · exact ⟨monoP 3 9, by simp [familyP], w, by norm_num [monoP]; ring⟩
    · exact ⟨monoP 6 9, by simp [familyP], w, by norm_num [monoP]; ring⟩
  · exact ⟨monoP 1 3, by simp [familyP], z, by simpa [monoP] using hz⟩
  · exact ⟨monoP 2 3, by simp [familyP], z, by simpa [monoP] using hz⟩

private lemma forcedDegree {t : ℕ} {f : ℚ_[2][X]} (hf : f ∈ familyP) {x : ℚ_[2]}
    (hx : f.eval x = (2:ℚ_[2])^t) :
    (t = 0 → f.natDegree = 9) ∧ (t = 1 → f.natDegree = 3) := by
  have hv := congrArg Padic.valuation hx
  rw [Padic.valuation_pow, show (2 : ℚ_[2]).valuation = 1 from Padic.valuation_p (p := 2), mul_one] at hv
  classical
  simp only [familyP, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;> have hxn : x ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero t (by norm_num : (2 : ℚ_[2]) ≠ 0)) (by simpa [monoP] using hx.symm)
  all_goals
    rw [monoVal hxn] at hv
    norm_num [monoP, natDegree_C_mul] at * <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112458.main) := by
  obtain ⟨D,hD,hm⟩ := minimal_sub coverP
  intro h
  obtain ⟨n,hn,S,hS,hf,-⟩ := h 2 D hm
  have hd (t : ℕ) : (t = 0 → n = 9) ∧ (t = 1 → n = 3) := by
    obtain ⟨f,hfD,x,hx⟩ := hm.1 ((2:ℚ_[2]) ^ t)
    obtain ⟨s,hs,hh⟩ := hf f hfD
    have hfd := changed_degree hn (hS.1 s hs) hh
    simpa [← hfd] using forcedDegree (hD hfD) hx
  have h0 := (hd 0).1 rfl
  have h1 := (hd 1).2 rfl
  omega
