import OMAStatements.S_mo_443843
import Mathlib

namespace OMA.S_mo_443843

open scoped OMA.S_mo_443843

private structure Sl2Triple (M : Type) [AddCommGroup M] [Module ℂ M] where
  E : Module.End ℂ M
  H : Module.End ℂ M
  F : Module.End ℂ M
  hHE : H * E - E * H = (2 : ℂ) • E
  hHF : H * F - F * H = (-2 : ℂ) • F
  hEF : E * F - F * E = H

private def Sl2Triple.casimir {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) : Module.End ℂ M :=
  t.H * t.H + (2 : ℂ) • t.H + (4 : ℂ) • (t.F * t.E)

private lemma Sl2Triple.comm_casimir_H {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) : t.H * t.casimir = t.casimir * t.H := by
  have hHE : ∀ u, t.H (t.E u) = t.E (t.H u) + (2 : ℂ) • t.E u := fun u => by
    have := LinearMap.congr_fun t.hHE u
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    exact eq_add_of_sub_eq' this
  have hHF : ∀ u, t.H (t.F u) = t.F (t.H u) + (-2 : ℂ) • t.F u := fun u => by
    have := LinearMap.congr_fun t.hHF u
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    exact eq_add_of_sub_eq' this
  unfold Sl2Triple.casimir
  ext v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [map_add, map_add, map_smul, map_smul, hHF, hHE, map_add, map_smul]
  module

private lemma Sl2Triple.comm_casimir_E {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) : t.E * t.casimir = t.casimir * t.E := by
  have heh : ∀ u, t.E (t.H u) = t.H (t.E u) - (2 : ℂ) • t.E u := fun u => by
    have := LinearMap.congr_fun t.hHE u
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    have : t.H (t.E u) = t.E (t.H u) + (2 : ℂ) • t.E u := eq_add_of_sub_eq' this
    rw [this]; module
  have hef : ∀ u, t.E (t.F u) = t.F (t.E u) + t.H u := fun u => by
    have := LinearMap.congr_fun t.hEF u
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    exact eq_add_of_sub_eq' this
  unfold Sl2Triple.casimir
  ext v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [map_add, map_add, map_smul, map_smul, heh (t.H v), heh v, map_sub, map_smul, hef (t.E v)]
  module

private lemma Sl2Triple.comm_casimir_F {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) : t.F * t.casimir = t.casimir * t.F := by
  have hfh : ∀ u, t.F (t.H u) = t.H (t.F u) + (2 : ℂ) • t.F u := fun u => by
    have := LinearMap.congr_fun t.hHF u
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    have : t.H (t.F u) = t.F (t.H u) + (-2 : ℂ) • t.F u := eq_add_of_sub_eq' this
    rw [this]; module
  have hfe : ∀ u, t.F (t.E u) = t.E (t.F u) - t.H u := fun u => by
    have := LinearMap.congr_fun t.hEF u
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    have : t.E (t.F u) = t.F (t.E u) + t.H u := eq_add_of_sub_eq' this
    rw [this]; module
  unfold Sl2Triple.casimir
  ext v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  have h1 : t.F (t.F (t.E v)) = t.F (t.E (t.F v)) - t.F (t.H v) := by
    rw [hfe, map_sub]
  rw [map_add, map_add, map_smul, map_smul, hfh (t.H v), h1, hfh v, map_add, map_smul]
  module

private lemma Sl2Triple.H_pow_E {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) {v : M} {mu : ℂ} (hv : t.H v = mu • v) (k : ℕ) :
    t.H ((t.E ^ k) v) = (mu + 2 * (k : ℂ)) • ((t.E ^ k) v) := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    have hHE : ∀ u, t.H (t.E u) = t.E (t.H u) + (2 : ℂ) • t.E u := fun u => by
      have := LinearMap.congr_fun t.hHE u
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
      exact eq_add_of_sub_eq' this
    rw [pow_succ', Module.End.mul_apply, hHE, ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

private lemma Sl2Triple.H_pow_F {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) {v : M} {mu : ℂ} (hv : t.H v = mu • v) (k : ℕ) :
    t.H ((t.F ^ k) v) = (mu - 2 * (k : ℂ)) • ((t.F ^ k) v) := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    have hHF : ∀ u, t.H (t.F u) = t.F (t.H u) + (-2 : ℂ) • t.F u := fun u => by
      have := LinearMap.congr_fun t.hHF u
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
      exact eq_add_of_sub_eq' this
    rw [pow_succ', Module.End.mul_apply, hHF, ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

private lemma Sl2Triple.E_pow_succ_F {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) {v : M} {lam : ℂ} (hE : t.E v = 0) (hH : t.H v = lam • v) (k : ℕ) :
    t.E ((t.F ^ (k + 1)) v) = ((k + 1 : ℂ) * (lam - (k : ℂ))) • ((t.F ^ k) v) := by
  have hEF : ∀ u, t.E (t.F u) = t.F (t.E u) + t.H u := fun u => by
    have := LinearMap.congr_fun t.hEF u
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    exact eq_add_of_sub_eq' this
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, sub_zero, one_mul]
    rw [hEF, hE, map_zero, zero_add, hH]
  | succ k ih =>
    rw [pow_succ' t.F (k + 1), Module.End.mul_apply, hEF, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ' t.F k, t.H_pow_F hH (k + 1), ← add_smul]
    congr 1
    push_cast
    ring

private lemma linearIndependent_eigenvectors_distinct {M : Type} [AddCommGroup M] [Module ℂ M]
    {T : Module.End ℂ M} {n : ℕ} {v : Fin n → M} {lam : Fin n → ℂ}
    (hv : ∀ i, v i ≠ 0) (hT : ∀ i, T (v i) = lam i • v i) (hinj : Function.Injective lam) :
    LinearIndependent ℂ v := by
  have haux : ∀ m : ℕ, ∀ (s : Finset (Fin n)) (c : Fin n → ℂ), s.card = m →
      (∀ i ∈ s, c i ≠ 0) → ∑ i ∈ s, c i • v i = 0 → s = ∅ := by
    intro m
    induction m with
    | zero => intro s _ hs _ _; exact Finset.card_eq_zero.1 hs
    | succ m ih =>
      intro s c hs hcs hsum
      obtain ⟨i0, hi0⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
      let s' := s.erase i0
      have hcard : s'.card = m := by
        rw [Finset.card_erase_of_mem hi0, hs]; omega
      have hTsum : T (∑ i ∈ s, c i • v i) - lam i0 • (∑ i ∈ s, c i • v i) = 0 := by
        rw [hsum, map_zero, smul_zero, sub_zero]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hTsum
      have hterm : ∀ i ∈ s, T (c i • v i) - lam i0 • (c i • v i) =
          ((lam i - lam i0) * c i) • v i := by
        intro i _
        rw [map_smul, hT i, smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm] at hTsum
      have hsplit := Finset.add_sum_erase s (fun i => ((lam i - lam i0) * c i) • v i) hi0
      rw [sub_self, zero_mul, zero_smul, zero_add] at hsplit
      rw [← hsplit] at hTsum
      have hne' : ∀ i ∈ s', (lam i - lam i0) * c i ≠ 0 := by
        intro i hi
        have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
        have hlam_ne : lam i ≠ lam i0 := fun h => hne (hinj h)
        exact mul_ne_zero (sub_ne_zero.2 hlam_ne) (hcs i (Finset.mem_of_mem_erase hi))
      have hs'_empty : s' = ∅ := ih s' (fun i => (lam i - lam i0) * c i) hcard hne' hTsum
      have hs_sing : s = {i0} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          have : x ∈ s' := Finset.mem_erase.2 ⟨hne, hx⟩
          rw [hs'_empty] at this
          simp at this
        · rintro rfl; exact hi0
      rw [hs_sing, Finset.sum_singleton] at hsum
      exact ((smul_eq_zero.1 hsum).elim (hcs i0 hi0) (hv i0)).elim
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  let s : Finset (Fin n) := Finset.univ.filter (fun j => c j ≠ 0)
  have hsum_s : ∑ j ∈ s, c j • v j = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnj => ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnj
    rw [hnj, zero_smul]
  have hemp : s = ∅ := haux s.card s c rfl (fun j hj => (Finset.mem_filter.1 hj).2) hsum_s
  have hi_mem : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ i, hci⟩
  rw [hemp] at hi_mem
  simp at hi_mem

private lemma exists_zero_of_distinct_eigenvalues {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {T : Module.End ℂ M} {v : ℕ → M} {lam : ℕ → ℂ}
    (hT : ∀ k, T (v k) = lam k • v k) (hinj : Function.Injective lam) :
    ∃ k : ℕ, v k = 0 := by
  by_contra hne
  push Not at hne
  let d : ℕ := Module.finrank ℂ M
  have hli : LinearIndependent ℂ (fun i : Fin (d + 1) => v i.val) :=
    linearIndependent_eigenvectors_distinct (fun i => hne i.val) (fun i => hT i.val)
      (fun i j h => Fin.ext (hinj h))
  have hle : d + 1 ≤ d := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    exact this
  omega

private lemma Sl2Triple.exists_trivial_of_casimir_eq_zero {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [Nontrivial M] (t : Sl2Triple M) (hC : t.casimir = 0) :
    ∃ v : M, v ≠ 0 ∧ t.E v = 0 ∧ t.H v = 0 ∧ t.F v = 0 := by
  obtain ⟨mu, hmu⟩ := Module.End.exists_eigenvalue t.H
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmu
  have huH : t.H u = mu • u := Module.End.mem_eigenspace_iff.1 hu_mem
  have hexE : ∃ k : ℕ, (t.E ^ k) u = 0 :=
    exists_zero_of_distinct_eigenvalues (t.H_pow_E huH) (fun a b h => by
      have : (2 : ℂ) * (a : ℂ) = 2 * (b : ℂ) := by linear_combination h
      have : (a : ℂ) = (b : ℂ) := mul_left_cancel₀ (by norm_num) this
      exact_mod_cast this)
  classical
  let k0 : ℕ := Nat.find hexE
  have hk0_spec : (t.E ^ k0) u = 0 := Nat.find_spec hexE
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk0_eq : k0 = 0 := by omega
    rw [hk0_eq, pow_zero, Module.End.one_apply] at hk0_spec
    exact hu_ne hk0_spec
  let v : M := (t.E ^ (k0 - 1)) u
  have hv_ne : v ≠ 0 := Nat.find_min hexE (by omega : k0 - 1 < k0)
  have hvE : t.E v = 0 := by
    dsimp only [v]
    rw [← Module.End.mul_apply, ← pow_succ', show k0 - 1 + 1 = k0 by omega]
    exact hk0_spec
  let lam : ℂ := mu + 2 * ((k0 - 1 : ℕ) : ℂ)
  have hvH : t.H v = lam • v := t.H_pow_E huH (k0 - 1)
  have hexF : ∃ r : ℕ, (t.F ^ r) v = 0 :=
    exists_zero_of_distinct_eigenvalues (t.H_pow_F hvH) (fun a b h => by
      have : (2 : ℂ) * (a : ℂ) = 2 * (b : ℂ) := by linear_combination -h
      have : (a : ℂ) = (b : ℂ) := mul_left_cancel₀ (by norm_num) this
      exact_mod_cast this)
  let r0 : ℕ := Nat.find hexF
  have hr0_spec : (t.F ^ r0) v = 0 := Nat.find_spec hexF
  have hr0_pos : 0 < r0 := by
    by_contra h0
    have hr0_eq : r0 = 0 := by omega
    rw [hr0_eq, pow_zero, Module.End.one_apply] at hr0_spec
    exact hv_ne hr0_spec
  let m : ℕ := r0 - 1
  have hwm_ne : (t.F ^ m) v ≠ 0 := Nat.find_min hexF (by omega : m < r0)
  have hwm1_zero : (t.F ^ (m + 1)) v = 0 := by
    rw [show m + 1 = r0 by omega]; exact hr0_spec
  have hE_wm1 := t.E_pow_succ_F hvE hvH m
  rw [hwm1_zero, map_zero] at hE_wm1
  have hcoeff0 : ((m + 1 : ℂ) * (lam - (m : ℂ))) = 0 :=
    (smul_eq_zero.1 hE_wm1.symm).resolve_right hwm_ne
  have hm1_ne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hlam_eq : lam = (m : ℂ) := sub_eq_zero.1 ((mul_eq_zero.1 hcoeff0).resolve_left hm1_ne)
  have hCv : t.casimir v = (lam * (lam + 2)) • v := by
    unfold Sl2Triple.casimir
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, hvE, map_zero,
      smul_zero, add_zero, hvH, map_smul, smul_smul, ← add_smul]
    congr 1; ring
  rw [hC, LinearMap.zero_apply, hlam_eq] at hCv
  have hm_prod : ((m : ℂ) * ((m : ℂ) + 2)) = 0 := (smul_eq_zero.1 hCv.symm).resolve_right hv_ne
  have hm2_ne : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hm0 : m = 0 := by
    have : (m : ℂ) = 0 := (mul_eq_zero.1 hm_prod).resolve_right hm2_ne
    exact_mod_cast this
  refine ⟨v, hv_ne, hvE, ?_, ?_⟩
  · rw [hvH, hlam_eq, hm0, Nat.cast_zero, zero_smul]
  · rw [hm0, zero_add, pow_one] at hwm1_zero
    exact hwm1_zero

private abbrev Sl2Triple.IsInv {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) (K : Submodule ℂ M) : Prop :=
  (∀ v ∈ K, t.E v ∈ K) ∧ (∀ v ∈ K, t.H v ∈ K) ∧ (∀ v ∈ K, t.F v ∈ K)

private def Sl2Triple.restrict {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) {K : Submodule ℂ M} (hK : t.IsInv K) : Sl2Triple K where
  E := t.E.restrict hK.1
  H := t.H.restrict hK.2.1
  F := t.F.restrict hK.2.2
  hHE := by
    ext ⟨v, hv⟩
    have := LinearMap.congr_fun t.hHE v
    simpa [Module.End.mul_apply] using this
  hHF := by
    ext ⟨v, hv⟩
    have := LinearMap.congr_fun t.hHF v
    simpa [Module.End.mul_apply] using this
  hEF := by
    ext ⟨v, hv⟩
    have := LinearMap.congr_fun t.hEF v
    simpa [Module.End.mul_apply] using this

private def Sl2Triple.quot {M : Type} [AddCommGroup M] [Module ℂ M]
    (t : Sl2Triple M) {K : Submodule ℂ M} (hK : t.IsInv K) : Sl2Triple (M ⧸ K) where
  E := Submodule.mapQ K K t.E (fun v hv => hK.1 v hv)
  H := Submodule.mapQ K K t.H (fun v hv => hK.2.1 v hv)
  F := Submodule.mapQ K K t.F (fun v hv => hK.2.2 v hv)
  hHE := by
    ext v
    have h := LinearMap.congr_fun t.hHE v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h ⊢
    change K.mkQ (t.H (t.E v)) - K.mkQ (t.E (t.H v)) = (2 : ℂ) • K.mkQ (t.E v)
    rw [← map_sub, ← map_smul, h]
  hHF := by
    ext v
    have h := LinearMap.congr_fun t.hHF v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h ⊢
    change K.mkQ (t.H (t.F v)) - K.mkQ (t.F (t.H v)) = (-2 : ℂ) • K.mkQ (t.F v)
    rw [← map_sub, ← map_smul, h]
  hEF := by
    ext v
    have h := LinearMap.congr_fun t.hEF v
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h ⊢
    change K.mkQ (t.E (t.F v)) - K.mkQ (t.F (t.E v)) = K.mkQ (t.H v)
    rw [← map_sub, h]

private lemma Sl2Triple.exists_complement_codim1_trivial :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (t : Sl2Triple M) (K : Submodule ℂ M),
      t.IsInv K → Module.finrank ℂ K ≤ n →
      Module.finrank ℂ M = Module.finrank ℂ K + 1 →
      (∀ v : M, t.E v ∈ K) → (∀ v : M, t.H v ∈ K) → (∀ v : M, t.F v ∈ K) →
      ∃ K' : Submodule ℂ M, t.IsInv K' ∧ K ⊓ K' = ⊥ ∧ K ⊔ K' = ⊤ := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ t K _ hdim _ _ _ _
    have hKbot : K = ⊥ := Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero hdim)
    refine ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, ?_, ?_⟩
    · rw [hKbot, bot_inf_eq]
    · rw [sup_top_eq]
  | succ n ih =>
    intro M _ _ _ t K hKinv hdim hcodim hEmap hHmap hFmap
    by_cases hKbot : K = ⊥
    · refine ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, ?_, ?_⟩
      · rw [hKbot, bot_inf_eq]
      · rw [sup_top_eq]
    · have hKnt : Nontrivial K := Submodule.nontrivial_iff_ne_bot.2 hKbot
      by_cases hprop : ∃ W : Submodule ℂ M, W < K ∧ W ≠ ⊥ ∧ t.IsInv W
      · obtain ⟨W, hWlt, hWne, hWinv⟩ := hprop
        let Q := M ⧸ W
        let tQ : Sl2Triple Q := t.quot hWinv
        let KQ : Submodule ℂ Q := K.map W.mkQ
        have hKQinv : tQ.IsInv KQ := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨t.E v, hKinv.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨t.H v, hKinv.2.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨t.F v, hKinv.2.2 v hv, rfl⟩
        have hWpos : 0 < Module.finrank ℂ W :=
          Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hWne)
        have hWltK : Module.finrank ℂ W < Module.finrank ℂ K := Submodule.finrank_lt_finrank_of_lt hWlt
        have hKQ_sum : Module.finrank ℂ KQ + Module.finrank ℂ W = Module.finrank ℂ K := by
          have hker : LinearMap.ker (W.mkQ.domRestrict K) = W.comap K.subtype := by
            ext ⟨x, hx⟩; simp [Submodule.Quotient.mk_eq_zero]
          have hker_dim : Module.finrank ℂ (LinearMap.ker (W.mkQ.domRestrict K)) = Module.finrank ℂ W := by
            rw [hker]
            exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hWlt.le)
          have hran : LinearMap.range (W.mkQ.domRestrict K) = KQ := by
            ext q; simp [KQ]
          rw [← hran, ← hker_dim]
          exact LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict K)
        have hKQdim : Module.finrank ℂ KQ ≤ n := by omega
        have hKQcodim : Module.finrank ℂ Q = Module.finrank ℂ KQ + 1 := by
          have hQ : Module.finrank ℂ Q + Module.finrank ℂ W = Module.finrank ℂ M :=
            Submodule.finrank_quotient_add_finrank W
          omega
        have hQE : ∀ q : Q, tQ.E q ∈ KQ := fun q => by
          induction q using Submodule.Quotient.induction_on with
          | H v => exact ⟨t.E v, hEmap v, rfl⟩
        have hQH : ∀ q : Q, tQ.H q ∈ KQ := fun q => by
          induction q using Submodule.Quotient.induction_on with
          | H v => exact ⟨t.H v, hHmap v, rfl⟩
        have hQF : ∀ q : Q, tQ.F q ∈ KQ := fun q => by
          induction q using Submodule.Quotient.induction_on with
          | H v => exact ⟨t.F v, hFmap v, rfl⟩
        obtain ⟨L', hL'inv, hL'inf, hL'sup⟩ := ih Q tQ KQ hKQinv hKQdim hKQcodim hQE hQH hQF
        let L : Submodule ℂ M := L'.comap W.mkQ
        have hLinv : t.IsInv L := ⟨fun v hv => hL'inv.1 _ hv, fun v hv => hL'inv.2.1 _ hv, fun v hv => hL'inv.2.2 _ hv⟩
        have hWleL : W ≤ L := fun v hv => by
          change W.mkQ v ∈ L'
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 hv]
          exact L'.zero_mem
        have hKL : K ⊓ L = W := by
          apply le_antisymm
          · intro v ⟨hvK, hvL⟩
            have hq : W.mkQ v ∈ KQ ⊓ L' := ⟨⟨v, hvK, rfl⟩, hvL⟩
            rw [hL'inf] at hq
            exact (Submodule.Quotient.mk_eq_zero W).1 hq
          · exact le_inf hWlt.le hWleL
        have hKsupL : K ⊔ L = ⊤ := by
          rw [eq_top_iff]
          intro v _
          have hq : W.mkQ v ∈ KQ ⊔ L' := by rw [hL'sup]; trivial
          obtain ⟨q1, hq1, q2, hq2, hqeq⟩ := Submodule.mem_sup.1 hq
          obtain ⟨k, hkK, rfl⟩ := hq1
          have hdiff : W.mkQ (v - k) ∈ L' := by
            rw [map_sub, ← hqeq, add_sub_cancel_left]; exact hq2
          have hv_eq : v = k + (v - k) := by abel
          rw [hv_eq]
          exact Submodule.add_mem_sup hkK hdiff
        let tL : Sl2Triple L := t.restrict hLinv
        let WL : Submodule ℂ L := W.comap L.subtype
        have hWLinv : tL.IsInv WL := ⟨fun v hv => hWinv.1 v.1 hv, fun v hv => hWinv.2.1 v.1 hv, fun v hv => hWinv.2.2 v.1 hv⟩
        have hWL_eq : Module.finrank ℂ WL = Module.finrank ℂ W :=
          LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hWleL)
        have hWLdim : Module.finrank ℂ WL ≤ n := by omega
        have hWLcodim : Module.finrank ℂ L = Module.finrank ℂ WL + 1 := by
          have heq1 := Submodule.finrank_sup_add_finrank_inf_eq K L
          have htop : Module.finrank ℂ (↥(K ⊔ L)) = Module.finrank ℂ M := by
            rw [hKsupL]; exact finrank_top ℂ M
          have hinf : Module.finrank ℂ (↥(K ⊓ L)) = Module.finrank ℂ W := by rw [hKL]
          omega
        have hLE : ∀ v : L, tL.E v ∈ WL := fun v => by
          have h1 : t.E v.1 ∈ K := hEmap v.1
          have h2 : t.E v.1 ∈ L := hLinv.1 v.1 v.2
          change t.E v.1 ∈ W; rw [← hKL]; exact ⟨h1, h2⟩
        have hLH : ∀ v : L, tL.H v ∈ WL := fun v => by
          have h1 : t.H v.1 ∈ K := hHmap v.1
          have h2 : t.H v.1 ∈ L := hLinv.2.1 v.1 v.2
          change t.H v.1 ∈ W; rw [← hKL]; exact ⟨h1, h2⟩
        have hLF : ∀ v : L, tL.F v ∈ WL := fun v => by
          have h1 : t.F v.1 ∈ K := hFmap v.1
          have h2 : t.F v.1 ∈ L := hLinv.2.2 v.1 v.2
          change t.F v.1 ∈ W; rw [← hKL]; exact ⟨h1, h2⟩
        obtain ⟨K1, hK1inv, hK1inf, hK1sup⟩ := ih L tL WL hWLinv hWLdim hWLcodim hLE hLH hLF
        let K' : Submodule ℂ M := K1.map L.subtype
        have hK'inv : t.IsInv K' := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨tL.E v, hK1inv.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨tL.H v, hK1inv.2.1 v hv, rfl⟩
          · rintro _ ⟨v, hv, rfl⟩; exact ⟨tL.F v, hK1inv.2.2 v hv, rfl⟩
        refine ⟨K', hK'inv, ?_, ?_⟩
        · rw [eq_bot_iff]
          rintro x ⟨hxK, ⟨v, hvK1, rfl⟩⟩
          have hvW : v ∈ WL := by
            change v.1 ∈ W; rw [← hKL]; exact ⟨hxK, v.2⟩
          have hv0 : v ∈ WL ⊓ K1 := ⟨hvW, hvK1⟩
          rw [hK1inf] at hv0
          exact congrArg Subtype.val hv0
        · rw [eq_top_iff]
          intro x _
          have hxKL : x ∈ K ⊔ L := by rw [hKsupL]; trivial
          obtain ⟨k, hkK, l, hlL, rfl⟩ := Submodule.mem_sup.1 hxKL
          have hl : (⟨l, hlL⟩ : L) ∈ WL ⊔ K1 := by rw [hK1sup]; trivial
          obtain ⟨w, hwWL, y, hyK1, hwy⟩ := Submodule.mem_sup.1 hl
          have hleq : l = w.1 + y.1 := (congrArg Subtype.val hwy).symm
          rw [hleq, ← add_assoc]
          exact Submodule.add_mem_sup (K.add_mem hkK (hWlt.le hwWL)) ⟨y, hyK1, rfl⟩
      · have hC_inv : t.IsInv (LinearMap.ker t.casimir) := by
          refine ⟨?_, ?_, ?_⟩
          · intro v hv
            rw [LinearMap.mem_ker] at hv ⊢
            have h := LinearMap.congr_fun t.comm_casimir_E v
            simp only [Module.End.mul_apply] at h
            rw [← h, hv, map_zero]
          · intro v hv
            rw [LinearMap.mem_ker] at hv ⊢
            have h := LinearMap.congr_fun t.comm_casimir_H v
            simp only [Module.End.mul_apply] at h
            rw [← h, hv, map_zero]
          · intro v hv
            rw [LinearMap.mem_ker] at hv ⊢
            have h := LinearMap.congr_fun t.comm_casimir_F v
            simp only [Module.End.mul_apply] at h
            rw [← h, hv, map_zero]
        have hC_map : ∀ v : M, t.casimir v ∈ K := fun v => by
          unfold Sl2Triple.casimir
          simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply]
          exact K.add_mem (K.add_mem (hHmap _) (K.smul_mem _ (hHmap _))) (K.smul_mem _ (hFmap _))
        by_cases hker0 : K ⊓ LinearMap.ker t.casimir = ⊥
        · refine ⟨LinearMap.ker t.casimir, hC_inv, hker0, ?_⟩
          rw [eq_top_iff]
          intro v _
          let CK : Module.End ℂ K := t.casimir.restrict (fun x _ => hC_map x)
          have hCK_inj : Function.Injective CK := by
            rw [injective_iff_map_eq_zero]
            intro x hx
            have hxker : x.1 ∈ K ⊓ LinearMap.ker t.casimir := ⟨x.2, congrArg Subtype.val hx⟩
            rw [hker0] at hxker
            exact Subtype.ext hxker
          have hCK_surj : Function.Surjective CK := LinearMap.injective_iff_surjective.1 hCK_inj
          obtain ⟨k, hk⟩ := hCK_surj ⟨t.casimir v, hC_map v⟩
          have hdiff : v - k.1 ∈ LinearMap.ker t.casimir := by
            rw [LinearMap.mem_ker, map_sub]
            have : t.casimir k.1 = t.casimir v := congrArg Subtype.val hk
            rw [this, sub_self]
          have hv_eq : v = k.1 + (v - k.1) := by abel
          rw [hv_eq]
          exact Submodule.add_mem_sup k.2 hdiff
        · have hW_le : K ⊓ LinearMap.ker t.casimir ≤ K := inf_le_left
          have hW_inv : t.IsInv (K ⊓ LinearMap.ker t.casimir) :=
            ⟨fun v hv => ⟨hKinv.1 v hv.1, hC_inv.1 v hv.2⟩,
             fun v hv => ⟨hKinv.2.1 v hv.1, hC_inv.2.1 v hv.2⟩,
             fun v hv => ⟨hKinv.2.2 v hv.1, hC_inv.2.2 v hv.2⟩⟩
          have hW_eq_K : K ⊓ LinearMap.ker t.casimir = K := by
            by_contra hne
            exact hprop ⟨K ⊓ LinearMap.ker t.casimir, lt_of_le_of_ne hW_le hne, hker0, hW_inv⟩
          have hCK_zero : (t.restrict hKinv).casimir = 0 := by
            ext ⟨v, hv⟩
            have hvker : v ∈ LinearMap.ker t.casimir := by
              have : v ∈ K ⊓ LinearMap.ker t.casimir := by rw [hW_eq_K]; exact hv
              exact this.2
            exact hvker
          obtain ⟨v0, hv0_ne, hv0E, hv0H, hv0F⟩ := (t.restrict hKinv).exists_trivial_of_casimir_eq_zero hCK_zero
          have hE0 : t.E v0.1 = 0 := congrArg Subtype.val hv0E
          have hH0 : t.H v0.1 = 0 := congrArg Subtype.val hv0H
          have hF0 : t.F v0.1 = 0 := congrArg Subtype.val hv0F
          let L0 : Submodule ℂ M := Submodule.span ℂ {v0.1}
          have hL0_le : L0 ≤ K := Submodule.span_le.2 (Set.singleton_subset_iff.2 v0.2)
          have hL0_ne : L0 ≠ ⊥ := by
            intro hbot
            have hv0_mem : v0.1 ∈ L0 := Submodule.subset_span (Set.mem_singleton _)
            rw [hbot] at hv0_mem
            exact hv0_ne (Subtype.ext hv0_mem)
          have hL0_inv : t.IsInv L0 := by
            refine ⟨?_, ?_, ?_⟩
            · intro x hx
              rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
              rw [map_smul, hE0, smul_zero]; exact L0.zero_mem
            · intro x hx
              rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
              rw [map_smul, hH0, smul_zero]; exact L0.zero_mem
            · intro x hx
              rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
              rw [map_smul, hF0, smul_zero]; exact L0.zero_mem
          have hL0_eq_K : L0 = K := by
            by_contra hne
            exact hprop ⟨L0, lt_of_le_of_ne hL0_le hne, hL0_ne, hL0_inv⟩
          have hK_triv : ∀ x ∈ K, t.E x = 0 ∧ t.H x = 0 ∧ t.F x = 0 := by
            intro x hx
            rw [← hL0_eq_K] at hx
            rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
            exact ⟨by rw [map_smul, hE0, smul_zero],
              by rw [map_smul, hH0, smul_zero],
              by rw [map_smul, hF0, smul_zero]⟩
          have hH_zero : t.H = 0 := by
            ext x
            rw [← t.hEF]
            simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply]
            rw [(hK_triv (t.F x) (hFmap x)).1, (hK_triv (t.E x) (hEmap x)).2.2, sub_self]
          have hE_zero : t.E = 0 := by
            ext x
            have h := LinearMap.congr_fun t.hHE x
            rw [hH_zero] at h
            simp only [zero_mul, mul_zero, sub_self, LinearMap.zero_apply, LinearMap.smul_apply] at h
            exact (smul_eq_zero.1 h.symm).resolve_left (by norm_num)
          have hF_zero : t.F = 0 := by
            ext x
            have h := LinearMap.congr_fun t.hHF x
            rw [hH_zero] at h
            simp only [zero_mul, mul_zero, sub_self, LinearMap.zero_apply, LinearMap.smul_apply] at h
            exact (smul_eq_zero.1 h.symm).resolve_left (by norm_num)
          obtain ⟨K', hcomp⟩ := Submodule.exists_isCompl K
          refine ⟨K', ⟨fun v _ => by rw [hE_zero]; exact K'.zero_mem,
            fun v _ => by rw [hH_zero]; exact K'.zero_mem,
            fun v _ => by rw [hF_zero]; exact K'.zero_mem⟩, hcomp.disjoint.eq_bot, hcomp.codisjoint.eq_top⟩

private lemma Sl2Triple.exists_complement {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (t : Sl2Triple M) (K : Submodule ℂ M) (hK : t.IsInv K) :
    ∃ K' : Submodule ℂ M, t.IsInv K' ∧ K ⊓ K' = ⊥ ∧ K ⊔ K' = ⊤ := by
  by_cases hKbot : K = ⊥
  · refine ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, ?_, ?_⟩
    · rw [hKbot, bot_inf_eq]
    · rw [sup_top_eq]
  · let tK : Sl2Triple K := t.restrict hK
    let actHom : Module.End ℂ K → Module.End ℂ M → Module.End ℂ (M →ₗ[ℂ] K) :=
      fun A B =>
        { toFun := fun φ => A.comp φ - φ.comp B
          map_add' := fun φ ψ => by ext x; simp; module
          map_smul' := fun c φ => by ext x; simp; module }
    let tHom : Sl2Triple (M →ₗ[ℂ] K) :=
      { E := actHom tK.E t.E
        H := actHom tK.H t.H
        F := actHom tK.F t.F
        hHE := by
          apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
          have h1 := LinearMap.congr_fun tK.hHE (φ x)
          have h2 := LinearMap.congr_fun t.hHE x
          simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, actHom,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at h1 h2 ⊢
          have h2' := congrArg φ h2
          simp only [map_sub, map_smul] at h2'
          rw [map_sub, map_sub]
          calc tK.H (tK.E (φ x)) - tK.H (φ (t.E x)) - (tK.E (φ (t.H x)) - φ (t.E (t.H x))) -
              (tK.E (tK.H (φ x)) - tK.E (φ (t.H x)) - (tK.H (φ (t.E x)) - φ (t.H (t.E x))))
              = (tK.H (tK.E (φ x)) - tK.E (tK.H (φ x))) - (φ (t.H (t.E x)) - φ (t.E (t.H x))) := by module
            _ = (2 : ℂ) • tK.E (φ x) - (2 : ℂ) • φ (t.E x) := by rw [h1, h2']
            _ = (2 : ℂ) • (tK.E (φ x) - φ (t.E x)) := by module
        hHF := by
          apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
          have h1 := LinearMap.congr_fun tK.hHF (φ x)
          have h2 := LinearMap.congr_fun t.hHF x
          simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, actHom,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at h1 h2 ⊢
          have h2' := congrArg φ h2
          simp only [map_sub, map_smul] at h2'
          rw [map_sub, map_sub]
          calc tK.H (tK.F (φ x)) - tK.H (φ (t.F x)) - (tK.F (φ (t.H x)) - φ (t.F (t.H x))) -
              (tK.F (tK.H (φ x)) - tK.F (φ (t.H x)) - (tK.H (φ (t.F x)) - φ (t.H (t.F x))))
              = (tK.H (tK.F (φ x)) - tK.F (tK.H (φ x))) - (φ (t.H (t.F x)) - φ (t.F (t.H x))) := by module
            _ = (-2 : ℂ) • tK.F (φ x) - (-2 : ℂ) • φ (t.F x) := by rw [h1, h2']
            _ = (-2 : ℂ) • (tK.F (φ x) - φ (t.F x)) := by module
        hEF := by
          apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
          have h1 := LinearMap.congr_fun tK.hEF (φ x)
          have h2 := LinearMap.congr_fun t.hEF x
          simp only [LinearMap.sub_apply, Module.End.mul_apply, actHom,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at h1 h2 ⊢
          have h2' := congrArg φ h2
          simp only [map_sub] at h2'
          rw [map_sub, map_sub]
          calc tK.E (tK.F (φ x)) - tK.E (φ (t.F x)) - (tK.F (φ (t.E x)) - φ (t.F (t.E x))) -
              (tK.F (tK.E (φ x)) - tK.F (φ (t.E x)) - (tK.E (φ (t.F x)) - φ (t.E (t.F x))))
              = (tK.E (tK.F (φ x)) - tK.F (tK.E (φ x))) - (φ (t.E (t.F x)) - φ (t.F (t.E x))) := by module
            _ = tK.H (φ x) - φ (t.H x) := by rw [h1, h2'] }
    let W : Submodule ℂ (M →ₗ[ℂ] K) :=
      { carrier := { φ | ∃ c : ℂ, ∀ k : K, φ k.1 = c • k }
        add_mem' := by rintro φ ψ ⟨c1, h1⟩ ⟨c2, h2⟩; exact ⟨c1 + c2, fun k => by simp [h1 k, h2 k, add_smul]⟩
        zero_mem' := ⟨0, fun k => by simp⟩
        smul_mem' := by rintro a φ ⟨c, hc⟩; exact ⟨a * c, fun k => by simp [hc k, mul_smul]⟩ }
    have hW_inv : tHom.IsInv W := by
      refine ⟨?_, ?_, ?_⟩
      · rintro φ ⟨c, hc⟩
        refine ⟨0, fun k => ?_⟩
        change tK.E (φ k.1) - φ (t.E k.1) = 0 • k
        have hEk : t.E k.1 = (tK.E k).1 := rfl
        rw [hc k, hEk, hc (tK.E k), map_smul, sub_self, zero_smul]
      · rintro φ ⟨c, hc⟩
        refine ⟨0, fun k => ?_⟩
        change tK.H (φ k.1) - φ (t.H k.1) = 0 • k
        have hHk : t.H k.1 = (tK.H k).1 := rfl
        rw [hc k, hHk, hc (tK.H k), map_smul, sub_self, zero_smul]
      · rintro φ ⟨c, hc⟩
        refine ⟨0, fun k => ?_⟩
        change tK.F (φ k.1) - φ (t.F k.1) = 0 • k
        have hFk : t.F k.1 = (tK.F k).1 := rfl
        rw [hc k, hFk, hc (tK.F k), map_smul, sub_self, zero_smul]
    let tW : Sl2Triple W := tHom.restrict hW_inv
    let W0 : Submodule ℂ W :=
      { carrier := { φ | ∀ k : K, φ.1 k.1 = 0 }
        add_mem' := fun {φ ψ} h1 h2 k => by change (φ.1 + ψ.1) k.1 = 0; simp [h1 k, h2 k]
        zero_mem' := fun k => by simp
        smul_mem' := fun c {φ} h k => by change (c • φ.1) k.1 = 0; simp [h k] }
    have hW0_map : (∀ φ : W, tW.E φ ∈ W0) ∧ (∀ φ : W, tW.H φ ∈ W0) ∧ (∀ φ : W, tW.F φ ∈ W0) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨φ, c, hc⟩ k
        change tK.E (φ k.1) - φ (t.E k.1) = 0
        have hEk : t.E k.1 = (tK.E k).1 := rfl
        rw [hc k, hEk, hc (tK.E k), map_smul, sub_self]
      · rintro ⟨φ, c, hc⟩ k
        change tK.H (φ k.1) - φ (t.H k.1) = 0
        have hHk : t.H k.1 = (tK.H k).1 := rfl
        rw [hc k, hHk, hc (tK.H k), map_smul, sub_self]
      · rintro ⟨φ, c, hc⟩ k
        change tK.F (φ k.1) - φ (t.F k.1) = 0
        have hFk : t.F k.1 = (tK.F k).1 := rfl
        rw [hc k, hFk, hc (tK.F k), map_smul, sub_self]
    have hW0_inv : tW.IsInv W0 := ⟨fun φ _ => hW0_map.1 φ, fun φ _ => hW0_map.2.1 φ, fun φ _ => hW0_map.2.2 φ⟩
    have hKnt : Nontrivial K := Submodule.nontrivial_iff_ne_bot.2 hKbot
    obtain ⟨k0, hk0_ne⟩ := exists_ne (0 : K)
    let scalarMap : W →ₗ[ℂ] ℂ :=
      { toFun := fun φ => Classical.choose φ.2
        map_add' := fun φ ψ => by
          have h1 := Classical.choose_spec φ.2 k0
          have h2 := Classical.choose_spec ψ.2 k0
          have h3 := Classical.choose_spec (φ + ψ).2 k0
          have hEq : (Classical.choose (φ + ψ).2) • k0 = (Classical.choose φ.2 + Classical.choose ψ.2) • k0 := by
            rw [← h3, add_smul, ← h1, ← h2]; rfl
          exact smul_left_injective ℂ hk0_ne hEq
        map_smul' := fun a φ => by
          have h1 := Classical.choose_spec φ.2 k0
          have h2 := Classical.choose_spec (a • φ).2 k0
          have hEq : (Classical.choose (a • φ).2) • k0 = (a * Classical.choose φ.2) • k0 := by
            rw [← h2, mul_smul, ← h1]; rfl
          exact smul_left_injective ℂ hk0_ne hEq }
    have hker_scalar : LinearMap.ker scalarMap = W0 := by
      ext φ
      simp only [LinearMap.mem_ker, scalarMap, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hc0 k
        have hk := Classical.choose_spec φ.2 k
        rw [hc0, zero_smul] at hk
        exact hk
      · intro h0
        have hk := Classical.choose_spec φ.2 k0
        rw [h0 k0] at hk
        exact (smul_eq_zero.1 hk.symm).resolve_right hk0_ne
    have hsurj_scalar : Function.Surjective scalarMap := by
      obtain ⟨P, hP⟩ := Submodule.exists_isCompl K
      let proj : M →ₗ[ℂ] K := K.projectionOnto P hP
      have hproj_id : ∀ k : K, proj k.1 = k := fun k => Submodule.projectionOnto_apply_left hP k
      have hprojW : proj ∈ W := ⟨1, fun k => by rw [one_smul, hproj_id]⟩
      intro c
      refine ⟨c • ⟨proj, hprojW⟩, ?_⟩
      have hk := Classical.choose_spec (c • (⟨proj, hprojW⟩ : W)).2 k0
      have hval : (c • (⟨proj, hprojW⟩ : W)).1 k0.1 = c • k0 := by
        change c • proj k0.1 = c • k0
        rw [hproj_id]
      rw [hval] at hk
      exact smul_left_injective ℂ hk0_ne hk.symm
    have hW0_codim : Module.finrank ℂ (↥W) = Module.finrank ℂ W0 + 1 := by
      obtain ⟨pW, hpW⟩ := hsurj_scalar 1
      have hdiff : ∀ φ : W, φ - scalarMap φ • pW ∈ W0 := fun φ k => by
        change φ.1 k.1 - scalarMap φ • pW.1 k.1 = 0
        rw [Classical.choose_spec φ.2 k, Classical.choose_spec pW.2 k]
        change scalarMap φ • k - scalarMap φ • (scalarMap pW • k) = 0
        rw [hpW, one_smul, sub_self]
      let e : (↥W) ≃ₗ[ℂ] (↥W0 × ℂ) :=
        { toFun := fun φ => (⟨φ - scalarMap φ • pW, hdiff φ⟩, scalarMap φ)
          invFun := fun p => p.1.1 + p.2 • pW
          left_inv := fun φ => by dsimp only; abel
          right_inv := fun ⟨ψ, c⟩ => by
            have hψ0 : scalarMap ψ.1 = 0 := by
              change ψ.1 ∈ LinearMap.ker scalarMap
              rw [hker_scalar]; exact ψ.2
            have hsc : scalarMap (ψ.1 + c • pW) = c := by
              rw [map_add, map_smul, hψ0, hpW, smul_eq_mul, mul_one, zero_add]
            ext
            · change (ψ.1 + c • pW - scalarMap (ψ.1 + c • pW) • pW).1 _ = ψ.1.1 _
              rw [hsc]; simp
            · exact hsc
          map_add' := fun φ ψ => by
            ext
            · change (φ + ψ - scalarMap (φ + ψ) • pW).1 _ =
                (φ - scalarMap φ • pW).1 _ + (ψ - scalarMap ψ • pW).1 _
              rw [map_add, add_smul]
              simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower,
                LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
              abel
            · exact map_add scalarMap φ ψ
          map_smul' := fun a φ => by
            ext
            · change (a • φ - scalarMap (a • φ) • pW).1 _ = a • (φ - scalarMap φ • pW).1 _
              rw [map_smul, smul_eq_mul, mul_smul]
              simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower,
                LinearMap.sub_apply, LinearMap.smul_apply, smul_sub]
            · exact map_smul scalarMap a φ }
      rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
    obtain ⟨L, hLinv, hLinf, hLsup⟩ :=
      Sl2Triple.exists_complement_codim1_trivial (Module.finrank ℂ W0) (↥W) tW W0 hW0_inv le_rfl hW0_codim
        hW0_map.1 hW0_map.2.1 hW0_map.2.2
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      rw [hbot, sup_bot_eq] at hLsup
      have h1 : Module.finrank ℂ W0 = Module.finrank ℂ (↥W) := by
        rw [hLsup]; exact finrank_top ℂ (↥W)
      omega
    obtain ⟨φ0, hφ0L, hφ0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
    have hφ0_not_W0 : φ0 ∉ W0 := by
      intro hmem
      have : φ0 ∈ W0 ⊓ L := ⟨hmem, hφ0L⟩
      rw [hLinf] at this
      exact hφ0_ne this
    have hc_ne : scalarMap φ0 ≠ 0 := by
      intro h0
      have : φ0 ∈ LinearMap.ker scalarMap := h0
      rw [hker_scalar] at this
      exact hφ0_not_W0 this
    have hφ0_equiv : tW.E φ0 = 0 ∧ tW.H φ0 = 0 ∧ tW.F φ0 = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · have hmem : tW.E φ0 ∈ W0 ⊓ L := ⟨hW0_map.1 φ0, hLinv.1 φ0 hφ0L⟩
        rwa [hLinf] at hmem
      · have hmem : tW.H φ0 ∈ W0 ⊓ L := ⟨hW0_map.2.1 φ0, hLinv.2.1 φ0 hφ0L⟩
        rwa [hLinf] at hmem
      · have hmem : tW.F φ0 ∈ W0 ⊓ L := ⟨hW0_map.2.2 φ0, hLinv.2.2 φ0 hφ0L⟩
        rwa [hLinf] at hmem
    let c0 : ℂ := scalarMap φ0
    let π : M →ₗ[ℂ] K := c0⁻¹ • φ0.1
    have hπ_id : ∀ k : K, π k.1 = k := fun k => by
      dsimp only [π]
      rw [LinearMap.smul_apply, Classical.choose_spec φ0.2 k, smul_smul]
      change (c0⁻¹ * c0) • k = k
      rw [inv_mul_cancel₀ hc_ne, one_smul]
    have hπ_E : ∀ m : M, π (t.E m) = tK.E (π m) := fun m => by
      have h0 : tK.E (φ0.1 m) - φ0.1 (t.E m) = 0 :=
        LinearMap.congr_fun (congrArg Subtype.val hφ0_equiv.1) m
      dsimp only [π]
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, sub_eq_zero.1 h0]
    have hπ_H : ∀ m : M, π (t.H m) = tK.H (π m) := fun m => by
      have h0 : tK.H (φ0.1 m) - φ0.1 (t.H m) = 0 :=
        LinearMap.congr_fun (congrArg Subtype.val hφ0_equiv.2.1) m
      dsimp only [π]
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, sub_eq_zero.1 h0]
    have hπ_F : ∀ m : M, π (t.F m) = tK.F (π m) := fun m => by
      have h0 : tK.F (φ0.1 m) - φ0.1 (t.F m) = 0 :=
        LinearMap.congr_fun (congrArg Subtype.val hφ0_equiv.2.2) m
      dsimp only [π]
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, sub_eq_zero.1 h0]
    refine ⟨LinearMap.ker π, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro v hv; rw [LinearMap.mem_ker] at hv ⊢; rw [hπ_E, hv, map_zero]
      · intro v hv; rw [LinearMap.mem_ker] at hv ⊢; rw [hπ_H, hv, map_zero]
      · intro v hv; rw [LinearMap.mem_ker] at hv ⊢; rw [hπ_F, hv, map_zero]
    · rw [eq_bot_iff]
      rintro v ⟨hvK, hvker⟩
      have : (⟨v, hvK⟩ : K) = 0 := by rw [← hπ_id ⟨v, hvK⟩]; exact hvker
      exact congrArg Subtype.val this
    · rw [eq_top_iff]
      intro v _
      have hdiff : v - (π v).1 ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hπ_id, sub_self]
      have hv_eq : v = (π v).1 + (v - (π v).1) := by abel
      rw [hv_eq]
      exact Submodule.add_mem_sup (π v).2 hdiff

private lemma ker_comp_eq_sup_of_sl2 {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (t : Sl2Triple M) (T : Module.End ℂ M)
    (hTE : T * t.E = t.E * T) (hTH : T * t.H = t.H * T) (hTF : T * t.F = t.F * T)
    {z : M} (hz : t.E (T z) = 0) :
    ∃ m1 m2 : M, z = m1 + m2 ∧ T m1 = 0 ∧ t.E m2 = 0 := by
  have hker_inv : t.IsInv (LinearMap.ker T) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have := LinearMap.congr_fun hTE v
      simp only [Module.End.mul_apply] at this
      rw [this, hv, map_zero]
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have := LinearMap.congr_fun hTH v
      simp only [Module.End.mul_apply] at this
      rw [this, hv, map_zero]
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have := LinearMap.congr_fun hTF v
      simp only [Module.End.mul_apply] at this
      rw [this, hv, map_zero]
  obtain ⟨K', hK'inv, hK'inf, hK'sup⟩ := t.exists_complement (LinearMap.ker T) hker_inv
  have hz_mem : z ∈ LinearMap.ker T ⊔ K' := by rw [hK'sup]; trivial
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Submodule.mem_sup.1 hz_mem
  have hm1_zero : T m1 = 0 := hm1
  have hTm2 : T (t.E m2) = 0 := by
    have h1 := LinearMap.congr_fun hTE m2
    simp only [Module.End.mul_apply] at h1
    rw [h1]
    rw [map_add, hm1_zero, zero_add] at hz
    exact hz
  have hEm2_mem : t.E m2 ∈ LinearMap.ker T ⊓ K' := ⟨hTm2, hK'inv.1 m2 hm2⟩
  rw [hK'inf] at hEm2_mem
  exact ⟨m1, m2, rfl, hm1_zero, hEm2_mem⟩

-- Explicit sl₂(ℂ) on Fin 3 → ℂ with indices 0 = e, 1 = h, 2 = f
private abbrev Sl2 := Fin 3 → ℂ

private def mkSl2 (a b c : ℂ) : Sl2 := fun i =>
  match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

@[local simp] private lemma mkSl2_0 (a b c : ℂ) : mkSl2 a b c 0 = a := rfl
@[local simp] private lemma mkSl2_1 (a b c : ℂ) : mkSl2 a b c 1 = b := rfl
@[local simp] private lemma mkSl2_2 (a b c : ℂ) : mkSl2 a b c 2 = c := rfl

private instance : LieRing Sl2 where
  bracket x y := mkSl2 (2 * (x 1 * y 0 - x 0 * y 1)) (x 0 * y 2 - x 2 * y 0) (2 * (x 2 * y 1 - x 1 * y 2))
  add_lie x y z := by ext i; fin_cases i <;> (simp; ring)
  lie_add x y z := by ext i; fin_cases i <;> (simp; ring)
  lie_self x := by ext i; fin_cases i <;> (simp; ring)
  leibniz_lie x y z := by ext i; fin_cases i <;> (simp; ring)

@[local simp] private lemma sl2_br_0 (x y : Sl2) : ⁅x, y⁆ 0 = 2 * (x 1 * y 0 - x 0 * y 1) := rfl
@[local simp] private lemma sl2_br_1 (x y : Sl2) : ⁅x, y⁆ 1 = x 0 * y 2 - x 2 * y 0 := rfl
@[local simp] private lemma sl2_br_2 (x y : Sl2) : ⁅x, y⁆ 2 = 2 * (x 2 * y 1 - x 1 * y 2) := rfl

private instance : LieAlgebra ℂ Sl2 where
  lie_smul c x y := by ext i; fin_cases i <;> (simp; ring)

private abbrev G := Sl2 × Sl2

private lemma sl2_ideal_fst {I : LieIdeal ℂ G} {x y : Sl2}
    (hmem : (x, y) ∈ I) (hx : x ≠ 0) : ∀ z : Sl2, (z, (0 : Sl2)) ∈ I := by
  have he_mem : (mkSl2 1 0 0, (0 : Sl2)) ∈ I := by
    have h1 : ⁅(mkSl2 0 1 0, (0 : Sl2)), (x, y)⁆ ∈ I := I.lie_mem hmem
    have h2 : ⁅(mkSl2 1 0 0, (0 : Sl2)), (x, y)⁆ ∈ I := I.lie_mem hmem
    by_cases hxf : x 2 ≠ 0
    · have h4 : ⁅(mkSl2 1 0 0, (0 : Sl2)), ⁅(mkSl2 1 0 0, (0 : Sl2)), (x, y)⁆⁆ ∈ I := I.lie_mem h2
      have h4_eq : ⁅(mkSl2 1 0 0, (0 : Sl2)), ⁅(mkSl2 1 0 0, (0 : Sl2)), (x, y)⁆⁆ =
          ((-2 * x 2) : ℂ) • (mkSl2 1 0 0, (0 : Sl2)) := by
        apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
      rw [h4_eq] at h4
      have hne : (-2 * x 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hxf
      have := I.smul_mem (-2 * x 2)⁻¹ h4
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    · push Not at hxf
      by_cases hxh : x 1 ≠ 0
      · have h2_eq : ⁅(mkSl2 1 0 0, (0 : Sl2)), (x, y)⁆ =
            ((-2 * x 1) : ℂ) • (mkSl2 1 0 0, (0 : Sl2)) := by
          apply Prod.ext <;> (ext i; fin_cases i <;> (simp [hxf]; try ring))
        rw [h2_eq] at h2
        have hne : (-2 * x 1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hxh
        have := I.smul_mem (-2 * x 1)⁻¹ h2
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      · push Not at hxh
        have hxe : x 0 ≠ 0 := by
          intro h0
          apply hx
          ext i; fin_cases i <;> simp [h0, hxh, hxf]
        have h1_eq : ⁅(mkSl2 0 1 0, (0 : Sl2)), (x, y)⁆ =
            ((2 * x 0) : ℂ) • (mkSl2 1 0 0, (0 : Sl2)) := by
          apply Prod.ext <;> (ext i; fin_cases i <;> (simp [hxf, hxh]; try ring))
        rw [h1_eq] at h1
        have hne : (2 * x 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hxe
        have := I.smul_mem (2 * x 0)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  have hh_mem : (mkSl2 0 1 0, (0 : Sl2)) ∈ I := by
    have h := I.lie_mem (x := (mkSl2 0 0 (-1), (0 : Sl2))) he_mem
    have heq : ⁅(mkSl2 0 0 (-1), (0 : Sl2)), (mkSl2 1 0 0, (0 : Sl2))⁆ = (mkSl2 0 1 0, (0 : Sl2)) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
    rwa [heq] at h
  have hf_mem : (mkSl2 0 0 1, (0 : Sl2)) ∈ I := by
    have h := I.lie_mem (x := (mkSl2 0 0 (1 / 2), (0 : Sl2))) hh_mem
    have heq : ⁅(mkSl2 0 0 (1 / 2), (0 : Sl2)), (mkSl2 0 1 0, (0 : Sl2))⁆ = (mkSl2 0 0 1, (0 : Sl2)) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
    rwa [heq] at h
  intro z
  have hz : (z, (0 : Sl2)) = z 0 • (mkSl2 1 0 0, 0) + z 1 • (mkSl2 0 1 0, 0) + z 2 • (mkSl2 0 0 1, 0) := by
    apply Prod.ext <;> (ext i; fin_cases i <;> simp)
  rw [hz]
  exact I.add_mem (I.add_mem (I.smul_mem _ he_mem) (I.smul_mem _ hh_mem)) (I.smul_mem _ hf_mem)

private lemma sl2_ideal_snd {I : LieIdeal ℂ G} {x y : Sl2}
    (hmem : (x, y) ∈ I) (hy : y ≠ 0) : ∀ z : Sl2, ((0 : Sl2), z) ∈ I := by
  have he_mem : ((0 : Sl2), mkSl2 1 0 0) ∈ I := by
    have h1 : ⁅((0 : Sl2), mkSl2 0 1 0), (x, y)⁆ ∈ I := I.lie_mem hmem
    have h2 : ⁅((0 : Sl2), mkSl2 1 0 0), (x, y)⁆ ∈ I := I.lie_mem hmem
    by_cases hyf : y 2 ≠ 0
    · have h4 : ⁅((0 : Sl2), mkSl2 1 0 0), ⁅((0 : Sl2), mkSl2 1 0 0), (x, y)⁆⁆ ∈ I := I.lie_mem h2
      have h4_eq : ⁅((0 : Sl2), mkSl2 1 0 0), ⁅((0 : Sl2), mkSl2 1 0 0), (x, y)⁆⁆ =
          ((-2 * y 2) : ℂ) • ((0 : Sl2), mkSl2 1 0 0) := by
        apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
      rw [h4_eq] at h4
      have hne : (-2 * y 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hyf
      have := I.smul_mem (-2 * y 2)⁻¹ h4
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    · push Not at hyf
      by_cases hyh : y 1 ≠ 0
      · have h2_eq : ⁅((0 : Sl2), mkSl2 1 0 0), (x, y)⁆ =
            ((-2 * y 1) : ℂ) • ((0 : Sl2), mkSl2 1 0 0) := by
          apply Prod.ext <;> (ext i; fin_cases i <;> (simp [hyf]; try ring))
        rw [h2_eq] at h2
        have hne : (-2 * y 1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hyh
        have := I.smul_mem (-2 * y 1)⁻¹ h2
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      · push Not at hyh
        have hye : y 0 ≠ 0 := by
          intro h0
          apply hy
          ext i; fin_cases i <;> simp [h0, hyh, hyf]
        have h1_eq : ⁅((0 : Sl2), mkSl2 0 1 0), (x, y)⁆ =
            ((2 * y 0) : ℂ) • ((0 : Sl2), mkSl2 1 0 0) := by
          apply Prod.ext <;> (ext i; fin_cases i <;> (simp [hyf, hyh]; try ring))
        rw [h1_eq] at h1
        have hne : (2 * y 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hye
        have := I.smul_mem (2 * y 0)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  have hh_mem : ((0 : Sl2), mkSl2 0 1 0) ∈ I := by
    have h := I.lie_mem (x := ((0 : Sl2), mkSl2 0 0 (-1))) he_mem
    have heq : ⁅((0 : Sl2), mkSl2 0 0 (-1)), ((0 : Sl2), mkSl2 1 0 0)⁆ = ((0 : Sl2), mkSl2 0 1 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
    rwa [heq] at h
  have hf_mem : ((0 : Sl2), mkSl2 0 0 1) ∈ I := by
    have h := I.lie_mem (x := ((0 : Sl2), mkSl2 0 0 (1 / 2))) hh_mem
    have heq : ⁅((0 : Sl2), mkSl2 0 0 (1 / 2)), ((0 : Sl2), mkSl2 0 1 0)⁆ = ((0 : Sl2), mkSl2 0 0 1) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
    rwa [heq] at h
  intro z
  have hz : ((0 : Sl2), z) = z 0 • (0, mkSl2 1 0 0) + z 1 • (0, mkSl2 0 1 0) + z 2 • (0, mkSl2 0 0 1) := by
    apply Prod.ext <;> (ext i; fin_cases i <;> simp)
  rw [hz]
  exact I.add_mem (I.add_mem (I.smul_mem _ he_mem) (I.smul_mem _ hh_mem)) (I.smul_mem _ hf_mem)

private lemma G_radical_eq_bot : LieAlgebra.radical ℂ G = ⊥ := by
  have hsolv : LieAlgebra.IsSolvable (LieAlgebra.radical ℂ G) := LieAlgebra.radicalIsSolvable ℂ G
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ hmem
  by_contra hne
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hne (Prod.ext hboth.1 hboth.2)
  rcases hxy with hx | hy
  · have hall : ∀ z : Sl2, (z, (0 : Sl2)) ∈ LieAlgebra.radical ℂ G := sl2_ideal_fst hmem hx
    have hder : ∀ k : ℕ, ∀ z : Sl2,
        (⟨(z, (0 : Sl2)), hall z⟩ : LieAlgebra.radical ℂ G) ∈
          LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) k := by
      intro k
      induction k with
      | zero => intro z; trivial
      | succ k ih =>
        intro z
        let mkR : Sl2 → LieAlgebra.radical ℂ G := fun w => ⟨(w, 0), hall w⟩
        have he : mkR (mkSl2 (z 0) 0 0) ∈
            LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1) := by
          have h := LieSubmodule.lie_mem_lie (ih (mkSl2 0 (1 / 2) 0)) (ih (mkSl2 (z 0) 0 0))
          have heq : ⁅mkR (mkSl2 0 (1 / 2) 0), mkR (mkSl2 (z 0) 0 0)⁆ = mkR (mkSl2 (z 0) 0 0) := by
            apply Subtype.ext; apply Prod.ext <;> (ext i; fin_cases i <;> (simp [mkR]; try ring))
          rw [heq] at h
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact h
        have hh : mkR (mkSl2 0 (z 1) 0) ∈
            LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1) := by
          have h := LieSubmodule.lie_mem_lie (ih (mkSl2 (z 1) 0 0)) (ih (mkSl2 0 0 1))
          have heq : ⁅mkR (mkSl2 (z 1) 0 0), mkR (mkSl2 0 0 1)⁆ = mkR (mkSl2 0 (z 1) 0) := by
            apply Subtype.ext; apply Prod.ext <;> (ext i; fin_cases i <;> (simp [mkR]; try ring))
          rw [heq] at h
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact h
        have hf : mkR (mkSl2 0 0 (z 2)) ∈
            LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1) := by
          have h := LieSubmodule.lie_mem_lie (ih (mkSl2 0 0 (z 2 / 2))) (ih (mkSl2 0 1 0))
          have heq : ⁅mkR (mkSl2 0 0 (z 2 / 2)), mkR (mkSl2 0 1 0)⁆ = mkR (mkSl2 0 0 (z 2)) := by
            apply Subtype.ext; apply Prod.ext <;> (ext i; fin_cases i <;> (simp [mkR]; try ring))
          rw [heq] at h
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact h
        have hz : mkR z = mkR (mkSl2 (z 0) 0 0) + mkR (mkSl2 0 (z 1) 0) + mkR (mkSl2 0 0 (z 2)) := by
          apply Subtype.ext; apply Prod.ext <;> (ext i; fin_cases i <;> simp [mkR])
        change mkR z ∈ _
        rw [hz]
        exact (LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1)).add_mem
          ((LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1)).add_mem he hh) hf
    obtain ⟨k, hk⟩ := hsolv
    have h0 := hder k (mkSl2 1 0 0)
    rw [hk] at h0
    have h1 : (mkSl2 1 0 0) 0 = 0 := congrArg (fun p : LieAlgebra.radical ℂ G => p.1.1 0) h0
    exact one_ne_zero h1
  · have hall : ∀ z : Sl2, ((0 : Sl2), z) ∈ LieAlgebra.radical ℂ G := sl2_ideal_snd hmem hy
    have hder : ∀ k : ℕ, ∀ z : Sl2,
        (⟨((0 : Sl2), z), hall z⟩ : LieAlgebra.radical ℂ G) ∈
          LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) k := by
      intro k
      induction k with
      | zero => intro z; trivial
      | succ k ih =>
        intro z
        let mkR : Sl2 → LieAlgebra.radical ℂ G := fun w => ⟨(0, w), hall w⟩
        have he : mkR (mkSl2 (z 0) 0 0) ∈
            LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1) := by
          have h := LieSubmodule.lie_mem_lie (ih (mkSl2 0 (1 / 2) 0)) (ih (mkSl2 (z 0) 0 0))
          have heq : ⁅mkR (mkSl2 0 (1 / 2) 0), mkR (mkSl2 (z 0) 0 0)⁆ = mkR (mkSl2 (z 0) 0 0) := by
            apply Subtype.ext; apply Prod.ext <;> (ext i; fin_cases i <;> (simp [mkR]; try ring))
          rw [heq] at h
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact h
        have hh : mkR (mkSl2 0 (z 1) 0) ∈
            LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1) := by
          have h := LieSubmodule.lie_mem_lie (ih (mkSl2 (z 1) 0 0)) (ih (mkSl2 0 0 1))
          have heq : ⁅mkR (mkSl2 (z 1) 0 0), mkR (mkSl2 0 0 1)⁆ = mkR (mkSl2 0 (z 1) 0) := by
            apply Subtype.ext; apply Prod.ext <;> (ext i; fin_cases i <;> (simp [mkR]; try ring))
          rw [heq] at h
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact h
        have hf : mkR (mkSl2 0 0 (z 2)) ∈
            LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1) := by
          have h := LieSubmodule.lie_mem_lie (ih (mkSl2 0 0 (z 2 / 2))) (ih (mkSl2 0 1 0))
          have heq : ⁅mkR (mkSl2 0 0 (z 2 / 2)), mkR (mkSl2 0 1 0)⁆ = mkR (mkSl2 0 0 (z 2)) := by
            apply Subtype.ext; apply Prod.ext <;> (ext i; fin_cases i <;> (simp [mkR]; try ring))
          rw [heq] at h
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact h
        have hz : mkR z = mkR (mkSl2 (z 0) 0 0) + mkR (mkSl2 0 (z 1) 0) + mkR (mkSl2 0 0 (z 2)) := by
          apply Subtype.ext; apply Prod.ext <;> (ext i; fin_cases i <;> simp [mkR])
        change mkR z ∈ _
        rw [hz]
        exact (LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1)).add_mem
          ((LieAlgebra.derivedSeries ℤ (LieAlgebra.radical ℂ G) (k + 1)).add_mem he hh) hf
    obtain ⟨k, hk⟩ := hsolv
    have h0 := hder k (mkSl2 1 0 0)
    rw [hk] at h0
    have h1 : (mkSl2 1 0 0) 0 = 0 := congrArg (fun p : LieAlgebra.radical ℂ G => p.1.2 0) h0
    exact one_ne_zero h1

private def nSub : LieSubalgebra ℂ G where
  carrier := { p | p.1 1 = 0 ∧ p.1 2 = 0 ∧ p.2 1 = 0 ∧ p.2 2 = 0 }
  add_mem' := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨h1, f1, h2, f2⟩ ⟨h1', f1', h2', f2'⟩
    dsimp only at h1 f1 h2 f2 h1' f1' h2' f2' ⊢
    exact ⟨by simp [h1, h1'], by simp [f1, f1'], by simp [h2, h2'], by simp [f2, f2']⟩
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  smul_mem' := by
    rintro c ⟨x, y⟩ ⟨hx, fx, hy, fy⟩
    dsimp only at hx fx hy fy ⊢
    exact ⟨by simp [hx], by simp [fx], by simp [hy], by simp [fy]⟩
  lie_mem' := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨h1, f1, h2, f2⟩ ⟨h1', f1', h2', f2'⟩
    dsimp only at h1 f1 h2 f2 h1' f1' h2' f2' ⊢
    exact ⟨by simp [f1, f1'], by simp [f1, f1'], by simp [f2, f2'], by simp [f2, f2']⟩

private lemma nSub_unipotent : Unipotent nSub := by
  rintro ⟨⟨x, y⟩, hxh, hxf, hyh, hyf⟩
  dsimp only at hxh hxf hyh hyf
  refine ⟨3, ?_⟩
  apply LinearMap.ext
  rintro ⟨u, v⟩
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, LieModule.toEnd_apply_apply,
    LinearMap.zero_apply]
  apply Prod.ext <;> (ext i; fin_cases i <;> simp [hxh, hxf, hyh, hyf])

private lemma nSub_maximal : Maximal Unipotent nSub := by
  refine ⟨nSub_unipotent, fun n' hn' hle => ?_⟩
  intro ⟨x, y⟩ hmem
  have he1 : (mkSl2 1 0 0, (0 : Sl2)) ∈ n' := hle ⟨rfl, rfl, rfl, rfl⟩
  have he2 : ((0 : Sl2), mkSl2 1 0 0) ∈ n' := hle ⟨rfl, rfl, rfl, rfl⟩
  have hnilp_diag : ∀ (a b : ℂ) (w : Sl2),
      IsNilpotent (LieModule.toEnd ℂ G G (mkSl2 a b 0, w)) → b = 0 := by
    intro a b w ⟨k, hk⟩
    have hpow : ∀ m : ℕ,
        ((LieModule.toEnd ℂ G G (mkSl2 a b 0, w)) ^ m) (mkSl2 1 0 0, 0) =
          (mkSl2 ((2 * b) ^ m) 0 0, 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, LieModule.toEnd_apply_apply]
        apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
    have h0 := LinearMap.congr_fun hk (mkSl2 1 0 0, 0)
    rw [hpow k] at h0
    have hpow0 : (2 * b) ^ k = 0 := congrArg (fun p : G => p.1 0) h0
    exact (mul_eq_zero.1 (eq_zero_of_pow_eq_zero hpow0)).resolve_left (by norm_num)
  have hnilp_diag2 : ∀ (w : Sl2) (a b : ℂ),
      IsNilpotent (LieModule.toEnd ℂ G G (w, mkSl2 a b 0)) → b = 0 := by
    intro w a b ⟨k, hk⟩
    have hpow : ∀ m : ℕ,
        ((LieModule.toEnd ℂ G G (w, mkSl2 a b 0)) ^ m) (0, mkSl2 1 0 0) =
          (0, mkSl2 ((2 * b) ^ m) 0 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, LieModule.toEnd_apply_apply]
        apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
    have h0 := LinearMap.congr_fun hk (0, mkSl2 1 0 0)
    rw [hpow k] at h0
    have hpow0 : (2 * b) ^ k = 0 := congrArg (fun p : G => p.2 0) h0
    exact (mul_eq_zero.1 (eq_zero_of_pow_eq_zero hpow0)).resolve_left (by norm_num)
  have hxf : x 2 = 0 := by
    have hbr : ⁅(mkSl2 1 0 0, (0 : Sl2)), (x, y)⁆ ∈ n' := n'.lie_mem he1 hmem
    have hbr_eq : ⁅(mkSl2 1 0 0, (0 : Sl2)), (x, y)⁆ = (mkSl2 (-2 * x 1) (x 2) 0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
    have hnilp : IsNilpotent (LieModule.toEnd ℂ G G ⁅(mkSl2 1 0 0, (0 : Sl2)), (x, y)⁆) := hn' ⟨_, hbr⟩
    rw [hbr_eq] at hnilp
    exact hnilp_diag (-2 * x 1) (x 2) 0 hnilp
  have hxh : x 1 = 0 := by
    have hnilp : IsNilpotent (LieModule.toEnd ℂ G G (x, y)) := hn' ⟨(x, y), hmem⟩
    have hx_eq : x = mkSl2 (x 0) (x 1) 0 := by ext i; fin_cases i <;> simp [hxf]
    rw [hx_eq] at hnilp
    exact hnilp_diag (x 0) (x 1) y hnilp
  have hyf : y 2 = 0 := by
    have hbr : ⁅((0 : Sl2), mkSl2 1 0 0), (x, y)⁆ ∈ n' := n'.lie_mem he2 hmem
    have hbr_eq : ⁅((0 : Sl2), mkSl2 1 0 0), (x, y)⁆ = (0, mkSl2 (-2 * y 1) (y 2) 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
    have hnilp : IsNilpotent (LieModule.toEnd ℂ G G ⁅((0 : Sl2), mkSl2 1 0 0), (x, y)⁆) := hn' ⟨_, hbr⟩
    rw [hbr_eq] at hnilp
    exact hnilp_diag2 0 (-2 * y 1) (y 2) hnilp
  have hyh : y 1 = 0 := by
    have hnilp : IsNilpotent (LieModule.toEnd ℂ G G (x, y)) := hn' ⟨(x, y), hmem⟩
    have hy_eq : y = mkSl2 (y 0) (y 1) 0 := by ext i; fin_cases i <;> simp [hyf]
    rw [hy_eq] at hnilp
    exact hnilp_diag2 x (y 0) (y 1) hnilp
  exact ⟨hxh, hxf, hyh, hyf⟩

private def counterRep : nSub →ₗ⁅ℂ⁆ Module.End ℂ (Fin 3 → ℂ) where
  toFun x :=
    { toFun := fun v i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x.1.1 0 * v 0 | ⟨2, _⟩ => x.1.2 0 * v 0
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_add' x y := by ext v i; fin_cases i <;> simp [add_mul]
  map_smul' c x := by ext v i; fin_cases i <;> simp [mul_assoc]
  map_lie' {x y} := by
    apply LinearMap.ext
    intro v
    ext i
    have hxy : ⁅x, y⁆.1 = 0 := by
      rcases x with ⟨⟨x1, x2⟩, hx1h, hx1f, hx2h, hx2f⟩
      rcases y with ⟨⟨y1, y2⟩, hy1h, hy1f, hy2h, hy2f⟩
      dsimp only at hx1h hx1f hx2h hx2f hy1h hy1f hy2h hy2f
      apply Prod.ext <;> (ext j; fin_cases j <;> simp [hx1h, hx1f, hx2h, hx2f, hy1h, hy1f, hy2h, hy2f])
    change (match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => ⁅x, y⁆.1.1 0 * v 0 | ⟨2, _⟩ => ⁅x, y⁆.1.2 0 * v 0) = _
    rw [hxy]
    fin_cases i <;> simp [Ring.lie_def]

private theorem main_disproof : ¬ (∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g],
    LieAlgebra.radical ℂ g = ⊥ → ∀ n : LieSubalgebra ℂ g, Maximal Unipotent n →
    ∀ (N : Type) [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
      (ρ : n →ₗ⁅ℂ⁆ Module.End ℂ N), (∀ x, IsNilpotent (ρ x)) →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : FiniteDimensional ℂ M)
      (σ : g →ₗ⁅ℂ⁆ Module.End ℂ M) (j : N →ₗ[ℂ] M) (p : M →ₗ[ℂ] N),
      p.comp j = LinearMap.id ∧ ∀ x : n,
        (σ (x : g)).comp j = j.comp (ρ x) ∧ p.comp (σ (x : g)) = (ρ x).comp p) := by
  intro hall
  have hnilp : ∀ x : nSub, IsNilpotent (counterRep x) := fun x => by
    refine ⟨2, ?_⟩
    ext v i
    fin_cases i <;> simp [pow_two, counterRep]
  obtain ⟨M, _, _, _, σ, j, p, hpj, hint⟩ :=
    hall G G_radical_eq_bot nSub nSub_maximal (Fin 3 → ℂ) counterRep hnilp
  let e1 : G := (mkSl2 1 0 0, 0)
  let e2 : G := (0, mkSl2 1 0 0)
  let h2 : G := (0, mkSl2 0 1 0)
  let f2 : G := (0, mkSl2 0 0 1)
  let t2 : Sl2Triple M :=
    { E := σ e2
      H := σ h2
      F := σ f2
      hHE := by
        have hbr : ⁅h2, e2⁆ = (2 : ℂ) • e2 := by
          apply Prod.ext <;> (ext i; fin_cases i <;> (simp [h2, e2]; try ring))
        have := σ.map_lie h2 e2
        rw [hbr, map_smul] at this
        simpa [Ring.lie_def] using this.symm
      hHF := by
        have hbr : ⁅h2, f2⁆ = (-2 : ℂ) • f2 := by
          apply Prod.ext <;> (ext i; fin_cases i <;> (simp [h2, f2]; try ring))
        have := σ.map_lie h2 f2
        rw [hbr, map_smul] at this
        simpa [Ring.lie_def] using this.symm
      hEF := by
        have hbr : ⁅e2, f2⁆ = h2 := by
          apply Prod.ext <;> (ext i; fin_cases i <;> (simp [e2, f2, h2]; try ring))
        have := σ.map_lie e2 f2
        rw [hbr] at this
        simpa [Ring.lie_def] using this.symm }
  have hcommE : σ e1 * t2.E = t2.E * σ e1 := by
    have hbr : ⁅e1, e2⁆ = 0 := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [e1, e2])
    have := σ.map_lie e1 e2
    rw [hbr, map_zero] at this
    exact sub_eq_zero.1 (by simpa [Ring.lie_def] using this.symm)
  have hcommH : σ e1 * t2.H = t2.H * σ e1 := by
    have hbr : ⁅e1, h2⁆ = 0 := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [e1, h2])
    have := σ.map_lie e1 h2
    rw [hbr, map_zero] at this
    exact sub_eq_zero.1 (by simpa [Ring.lie_def] using this.symm)
  have hcommF : σ e1 * t2.F = t2.F * σ e1 := by
    have hbr : ⁅e1, f2⁆ = 0 := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [e1, f2])
    have := σ.map_lie e1 f2
    rw [hbr, map_zero] at this
    exact sub_eq_zero.1 (by simpa [Ring.lie_def] using this.symm)
  let e1n : nSub := ⟨e1, rfl, rfl, rfl, rfl⟩
  let e2n : nSub := ⟨e2, rfl, rfl, rfl, rfl⟩
  let v0 : Fin 3 → ℂ := fun i => if i = 0 then 1 else 0
  have hz : t2.E (σ e1 (j v0)) = 0 := by
    have h1 := LinearMap.congr_fun (hint e1n).1 v0
    have h2 := LinearMap.congr_fun (hint e2n).1 (counterRep e1n v0)
    simp only [LinearMap.comp_apply] at h1 h2
    change σ e2 (σ e1 (j v0)) = 0
    rw [h1, h2]
    have h0 : counterRep e2n (counterRep e1n v0) = 0 := by
      ext i; fin_cases i <;> simp [counterRep, e1n, e2n, e1, e2, mkSl2]
    rw [h0, map_zero]
  obtain ⟨m1, m2, hsum, hm1, hm2⟩ := ker_comp_eq_sup_of_sl2 t2 (σ e1) hcommE hcommH hcommF hz
  have hpv0 : v0 = p m1 + p m2 := by
    have h1 := LinearMap.congr_fun hpj v0
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [← h1, hsum, map_add]
  have hpm1 : counterRep e1n (p m1) = 0 := by
    have h1 := LinearMap.congr_fun (hint e1n).2 m1
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, hm1, map_zero]
  have hpm2 : counterRep e2n (p m2) = 0 := by
    have h2 := LinearMap.congr_fun (hint e2n).2 m2
    simp only [LinearMap.comp_apply] at h2
    rw [← h2]
    change p (t2.E m2) = 0
    rw [hm2, map_zero]
  have hp1_0 : p m1 0 = 0 := by
    have := congrFun hpm1 1
    simpa [counterRep, e1n, e1, mkSl2] using this
  have hp2_0 : p m2 0 = 0 := by
    have := congrFun hpm2 2
    simpa [counterRep, e2n, e2, mkSl2] using this
  have h0 := congrFun hpv0 0
  simp only [v0, ↓reduceIte, Pi.add_apply, hp1_0, hp2_0, add_zero] at h0
  exact one_ne_zero h0

end OMA.S_mo_443843

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) := OMA.S_mo_443843.main_disproof
