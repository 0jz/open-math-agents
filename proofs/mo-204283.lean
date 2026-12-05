import OMAStatements.S_mo_204283

namespace OMA.Counter
open scoped ENNReal
open S_mo_204283
universe u

section Step
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def triple (M : Submodule ℂ V) : Submodule ℂ (Fin 3 → V) where
  carrier := {x | (∀ i, x i ∈ M) ∧ x 0 + x 1 + x 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (∀ i, a i ∈ M) ∧ a 0 + a 1 + a 2 = 0 at ha
    change (∀ i, b i ∈ M) ∧ b 0 + b 1 + b 2 = 0 at hb
    refine ⟨fun i => M.add_mem (ha.1 i) (hb.1 i), ?_⟩
    change (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) = 0
    calc
      _ = (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) := by abel
      _ = _ := by rw [ha.2, hb.2, add_zero]
  smul_mem' := by
    intro c a ha
    change (∀ i, a i ∈ M) ∧ a 0 + a 1 + a 2 = 0 at ha
    refine ⟨fun i => M.smul_mem c (ha.1 i), ?_⟩
    change c • a 0 + c • a 1 + c • a 2 = 0
    rw [← smul_add, ← smul_add, ha.2, smul_zero]

theorem triple_closed (M : Submodule ℂ V) (h : IsClosed (M : Set V)) :
    IsClosed (triple M : Set (Fin 3 → V)) := by
  have hc (i : Fin 3) : Continuous (fun x : Fin 3 → V => x i) := continuous_apply i
  have hsum : Continuous (fun x : Fin 3 → V => x 0 + x 1 + x 2) :=
    ((hc 0).add (hc 1)).add (hc 2)
  have H : (triple M : Set (Fin 3 → V)) =
      (⋂ i : Fin 3, (fun x : Fin 3 → V => x i) ⁻¹' (M : Set V)) ∩
      (fun x : Fin 3 → V => x 0 + x 1 + x 2) ⁻¹' ({0} : Set V) := by
    ext x
    simp [triple]
  rw [H]
  exact (isClosed_iInter fun i => h.preimage (hc i)).inter (isClosed_singleton.preimage hsum)

def signVec (i : Fin 3) (x : V) : Fin 3 → V := fun j => if j = i then x else -x

theorem step (M : Submodule ℂ V) (R : (Fin 3 → V) →L[ℂ] triple M)
    (hR : ∀ x : triple M, R x = x) :
    ∃ r : V →L[ℂ] M, (∀ x : M, r x = x) ∧ ‖r‖ ≤ 3 / 4 * ‖R‖ := by
  let a (i : Fin 3) (x : V) : V := (R (signVec i x)).1 i
  have ha (i : Fin 3) (x : V) : a i x ∈ M := (R (signVec i x)).2.1 i
  have aa (i : Fin 3) (x y : V) : a i (x + y) = a i x + a i y := by
    have H : signVec i (x + y) = signVec i x + signVec i y := by
      ext j
      by_cases hj : j = i <;> simp [signVec, hj, add_comm]
    simp [a, H]
  have asmul (i : Fin 3) (c : ℂ) (x : V) : a i (c • x) = c • a i x := by
    have H : signVec i (c • x) = c • signVec i x := by
      ext j
      by_cases hj : j = i <;> simp [signVec, hj]
    simp [a, H]
  let r₀ : V →ₗ[ℂ] M :=
    { toFun := fun x => ⟨(1 / 4 : ℂ) • (a 0 x + a 1 x + a 2 x),
        M.smul_mem _ (M.add_mem (M.add_mem (ha _ _) (ha _ _)) (ha _ _))⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change (1 / 4 : ℂ) • (a 0 (x + y) + a 1 (x + y) + a 2 (x + y)) = _
        simp only [aa, Submodule.coe_add]
        module
      map_smul' := by
        intro c x
        apply Subtype.ext
        change (1 / 4 : ℂ) • (a 0 (c • x) + a 1 (c • x) + a 2 (c • x)) =
          c • ((1 / 4 : ℂ) • (a 0 x + a 1 x + a 2 x))
        simp only [asmul]
        module }
  have bnd (i : Fin 3) (x : V) : ‖a i x‖ ≤ ‖R‖ * ‖x‖ := by
    have H : ‖signVec i x‖ ≤ ‖x‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
      intro j
      by_cases hj : j = i <;> simp [signVec, hj]
    exact (norm_le_pi_norm (R (signVec i x)).1 i).trans
      ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _)))
  have hb (x : V) : ‖r₀ x‖ ≤ (3 / 4 * ‖R‖) * ‖x‖ := by
    change ‖(1 / 4 : ℂ) • (a 0 x + a 1 x + a 2 x)‖ ≤ _
    rw [norm_smul]
    have hc : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by simp
    rw [hc]
    linarith [norm_add_le (a 0 x + a 1 x) (a 2 x), norm_add_le (a 0 x) (a 1 x), bnd 0 x, bnd 1 x, bnd 2 x]
  refine ⟨r₀.mkContinuous _ hb, ?_, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
  intro x
  let v : V := x
  let w : Fin 3 → V := (R (fun _ => v)).1
  have hw : w 0 + w 1 + w 2 = 0 := (R (fun _ => v)).2.2
  have hh (i : Fin 3) : (3 : ℂ) • a i v + w i = (4 : ℂ) • v := by
    let y : Fin 3 → V := (3 : ℂ) • signVec i v + fun _ => v
    have hy (j : Fin 3) : y j = (if j = i then (4 : ℂ) else -2) • v := by
      by_cases hj : j = i <;> simp [y, signVec, hj] <;> module
    have hym : y ∈ triple M := by
      refine ⟨fun j => hy j ▸ M.smul_mem _ x.2, ?_⟩
      change y 0 + y 1 + y 2 = 0
      fin_cases i <;> simp [hy] <;> module
    have he := congrArg (fun p : triple M => p.1 i) (hR ⟨y, hym⟩)
    change (R y).1 i = y i at he
    simpa [y, a, w, hy i] using he
  have he : (3 : ℂ) • (a 0 v + a 1 v + a 2 v) = (12 : ℂ) • v := calc
    _ = ((3 : ℂ) • a 0 v + w 0) + ((3 : ℂ) • a 1 v + w 1) +
        ((3 : ℂ) • a 2 v + w 2) - (w 0 + w 1 + w 2) := by module
    _ = _ := by rw [hh 0, hh 1, hh 2, hw]; module
  apply Subtype.ext
  change (1 / 4 : ℂ) • (a 0 v + a 1 v + a 2 v) = v
  calc
    _ = (1 / 12 : ℂ) • ((3 : ℂ) • (a 0 v + a 1 v + a 2 v)) := by module
    _ = _ := by rw [he]; module

end Step

def Cube : ℕ → Type
  | 0 => ℂ
  | n + 1 => Fin 3 → Cube n

noncomputable instance cubeNorm (n : ℕ) : NormedAddCommGroup (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedAddCommGroup ℂ)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedAddCommGroup (Fin 3 → Cube n))

noncomputable instance cubeSpace (n : ℕ) : NormedSpace ℂ (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedSpace ℂ ℂ)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedSpace ℂ (Fin 3 → Cube n))

instance cubeComplete (n : ℕ) : CompleteSpace (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (CompleteSpace ℂ)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (CompleteSpace (Fin 3 → Cube n))

noncomputable def sub : (n : ℕ) → Submodule ℂ (Cube n)
  | 0 => ⊤
  | n + 1 => triple (sub n)

theorem sub_closed (n : ℕ) : IsClosed (sub n : Set (Cube n)) := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih => exact triple_closed _ ih

instance subComplete (n : ℕ) : CompleteSpace (sub n) := (sub_closed n).completeSpace_coe

theorem lower (n : ℕ) (r : Cube n →L[ℂ] sub n) (hr : ∀ x : sub n, r x = x) :
    (4 / 3 : ℝ) ^ n ≤ ‖r‖ := by
  induction n with
  | zero =>
    let v : sub 0 := ⟨(1 : ℂ), by trivial⟩
    have H := r.le_opNorm (v : Cube 0)
    rw [hr v] at H
    change ‖(1 : ℂ)‖ ≤ ‖r‖ * ‖(1 : ℂ)‖ at H
    simpa using H
  | succ n ih =>
    obtain ⟨q, hq, hb⟩ := step (sub n) r hr
    change ‖q‖ ≤ 3 / 4 * ‖r‖ at hb
    rw [pow_succ]
    calc
      _ ≤ ‖q‖ * (4 / 3) := mul_le_mul_of_nonneg_right (ih q hq) (by norm_num)
      _ ≤ (3 / 4 * ‖r‖) * (4 / 3) := mul_le_mul_of_nonneg_right hb (by norm_num)
      _ = ‖r‖ := by ring

section Embedding
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]

abbrev Big (V : ℕ → Type) [∀ i, NormedAddCommGroup (V i)] := lp V ∞
abbrev Small (M : ∀ i, Submodule ℂ (V i)) := lp (fun i => M i) ∞

noncomputable def emb (M : ∀ i, Submodule ℂ (V i)) : Small M →L[ℂ] Big V := by
  let g (x : Small M) : Big V := ⟨fun i => (x i : V i), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨i, rfl⟩
    exact lp.norm_apply_le_norm (by simp) x i⟩⟩
  let l : Small M →ₗ[ℂ] Big V :=
    { toFun := g
      map_add' := fun _ _ => lp.ext rfl
      map_smul' := fun _ _ => lp.ext rfl }
  exact l.mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg _) (fun i => lp.norm_apply_le_norm (by simp) x i)

theorem emb_norm (M : ∀ i, Submodule ℂ (V i)) (x : Small M) : ‖emb M x‖ = ‖x‖ := by
  apply le_antisymm <;> apply lp.norm_le_of_forall_le (norm_nonneg _) <;> intro i
  · exact lp.norm_apply_le_norm (by simp) x i
  · exact lp.norm_apply_le_norm (by simp) (emb M x) i

theorem no_retract (M : ∀ i, Submodule ℂ (V i))
    (hl : ∀ n (r : V n →L[ℂ] M n), (∀ x : M n, r x = x) → (4 / 3 : ℝ) ^ n ≤ ‖r‖)
    (r : Big V →L[ℂ] Small M) (hr : ∀ x, r (emb M x) = x) : False := by
  have h (n : ℕ) : (4 / 3 : ℝ) ^ n ≤ ‖r‖ := by
    let a := lp.singleContinuousLinearMap ℂ V ∞ n
    let b := lp.evalCLM ℂ (fun i => M i) ∞ n
    let q := b.comp (r.comp a)
    have hq (x : M n) : q x = x := by
      have he : emb M (lp.single ∞ n x) = a x := by
        apply lp.ext
        funext k
        change (lp.single (E := fun i => M i) ∞ n x k : V k) = lp.single (E := V) ∞ n (x : V n) k
        by_cases hk : k = n
        · subst k
          rw [lp.single_apply_self, lp.single_apply_self]
        · rw [lp.single_apply_ne _ _ _ hk, lp.single_apply_ne _ _ _ hk]
          rfl
      change r (a x) n = x
      rw [← he, hr, lp.single_apply_self]
    refine (hl n q hq).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r) ?_)
    intro x
    change ‖r (lp.single ∞ n x) n‖ ≤ ‖r‖ * ‖x‖
    refine (lp.norm_apply_le_norm (by simp) (r (lp.single ∞ n x)) n).trans ?_
    simpa using r.le_opNorm (lp.single ∞ n x)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖r‖ (show (1 : ℝ) < 4 / 3 by norm_num)
  exact (not_lt_of_ge (h n)) hn

end Embedding

section Shift
variable {Y U : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup U] [NormedSpace ℂ U]

noncomputable def upMap : U →L[ℂ] ULift.{u} U :=
  (show U →ₗ[ℂ] ULift.{u} U from ⟨⟨ULift.up, fun _ _ => rfl⟩, fun _ _ => rfl⟩).mkContinuous 1
    (fun x => by change ‖x‖ ≤ 1 * ‖x‖; rw [one_mul])

abbrev Seq (U : Type*) [NormedAddCommGroup U] := lp (fun _ : ℕ => U) ∞

noncomputable def prepend (J : Y →L[ℂ] U) (hJ : ∀ y, ‖J y‖ = ‖y‖) :
    (Y × Seq U) →L[ℂ] Seq U := by
  let f (x : Y × Seq U) : ℕ → U := fun
    | 0 => J x.1
    | k + 1 => x.2 k
  have hf (x : Y × Seq U) (k : ℕ) : ‖f x k‖ ≤ ‖x‖ := by
    cases k with
    | zero => exact (hJ x.1).le.trans (norm_fst_le x)
    | succ k => exact (lp.norm_apply_le_norm (by simp) x.2 k).trans (norm_snd_le x)
  let g (x : Y × Seq U) : Seq U := ⟨f x, memℓp_infty ⟨‖x‖, by rintro _ ⟨k, rfl⟩; exact hf x k⟩⟩
  let l : (Y × Seq U) →ₗ[ℂ] Seq U :=
    { toFun := g
      map_add' := by
        intro x y
        apply lp.ext
        funext k
        change f (x + y) k = f x k + f y k
        cases k with
        | zero => exact J.map_add x.1 y.1
        | succ k => rfl
      map_smul' := by
        intro c x
        apply lp.ext
        funext k
        change f (c • x) k = c • f x k
        cases k with
        | zero => exact J.map_smul c x.1
        | succ k => rfl }
  exact l.mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg _) (hf x)

theorem prepend_zero (J : Y →L[ℂ] U) (hJ : ∀ y, ‖J y‖ = ‖y‖) (y : Y) :
    prepend J hJ (y, 0) = lp.single ∞ 0 (J y) := by
  apply lp.ext
  funext k
  cases k with
  | zero =>
    change J y = (lp.single ∞ (0 : ℕ) (J y) : Seq U) 0
    rw [lp.single_apply_self]
  | succ k =>
    change (0 : U) = (lp.single ∞ (0 : ℕ) (J y) : Seq U) (k + 1)
    rw [lp.single_apply_ne _ _ _ (Nat.succ_ne_zero k)]

theorem prepend_norm (J : Y →L[ℂ] U) (hJ : ∀ y, ‖J y‖ = ‖y‖) (x : Y × Seq U) :
    ‖prepend J hJ x‖ = ‖x‖ := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro k
    cases k with
    | zero => exact (hJ x.1).le.trans (norm_fst_le x)
    | succ k => exact (lp.norm_apply_le_norm (by simp) x.2 k).trans (norm_snd_le x)
  · change max ‖x.1‖ ‖x.2‖ ≤ _
    apply max_le
    · rw [← hJ]
      exact lp.norm_apply_le_norm (by simp) (prepend J hJ x) 0
    · apply lp.norm_le_of_forall_le (norm_nonneg _)
      intro k
      exact lp.norm_apply_le_norm (by simp) (prepend J hJ x) (k + 1)

noncomputable def sh (J : Y →L[ℂ] U) (hJ : ∀ y, ‖J y‖ = ‖y‖) :
    (Y × Seq U) →L[ℂ] (Y × Seq U) := (0 : (Y × Seq U) →L[ℂ] Y).prod (prepend J hJ)

theorem sh_norm (J : Y →L[ℂ] U) (hJ : ∀ y, ‖J y‖ = ‖y‖) (x : Y × Seq U) :
    ‖sh J hJ x‖ = ‖x‖ := by
  change max ‖(0 : Y)‖ ‖prepend J hJ x‖ = ‖x‖
  rw [norm_zero, max_eq_right (norm_nonneg _), prepend_norm]

end Shift

section Operator
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

noncomputable def triangular (F : Z →L[ℂ] Y) (S : Z →L[ℂ] Z) : (Y × Z) →L[ℂ] (Y × Z) :=
  (F.comp (ContinuousLinearMap.snd ℂ Y Z)).prod (S.comp (ContinuousLinearMap.snd ℂ Y Z))

theorem punctured (F : Z →L[ℂ] Y) (S : Z →L[ℂ] Z)
    (hF : ∀ x, ‖F x‖ ≤ ‖x‖) (hS : ∀ x, ‖S x‖ = ‖x‖)
    {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ < 1) :
    z ∉ approximatePointSpectrum (triangular F S) := by
  intro hm
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine hm ⟨‖z‖ * (1 - ‖z‖) / 2, by positivity, ?_⟩
  rintro ⟨y, x⟩
  let d := ‖(F x - z • y, S x - z • x)‖
  change ‖z‖ * (1 - ‖z‖) / 2 * max ‖y‖ ‖x‖ ≤ d
  have h₁ : ‖F x - z • y‖ ≤ d := le_max_left _ _
  have h₂ : ‖S x - z • x‖ ≤ d := le_max_right _ _
  have hdx : (1 - ‖z‖) * ‖x‖ ≤ d := by
    have h := norm_sub_le (S x - z • x) (- (z • x))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_smul, hS] at h
    linarith
  have hdy : ‖z‖ * ‖y‖ ≤ ‖x‖ + d := by
    have h := norm_sub_le (F x) (F x - z • y)
    rw [sub_sub_cancel, norm_smul] at h
    linarith [hF x]
  have hd : 0 ≤ d := norm_nonneg _
  have hDy := mul_le_mul_of_nonneg_left hdy (sub_nonneg.mpr hz'.le)
  have hDx := mul_le_mul_of_nonneg_left hdx hp.le
  have hDz : ‖z‖ * d ≤ d := by nlinarith [mul_nonneg (sub_nonneg.mpr hz'.le) hd]
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · nlinarith
  · nlinarith

theorem isolated (F : Z →L[ℂ] Y) (S : Z →L[ℂ] Z)
    (hF : ∀ x, ‖F x‖ ≤ ‖x‖) (hS : ∀ x, ‖S x‖ = ‖x‖) :
    ¬ AccPt 0 (Filter.principal (approximatePointSpectrum (triangular F S))) := by
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
  intro h
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp h 1 zero_lt_one
  exact punctured F S hF hS (by simpa using hz.2) (by simpa [dist_comm, dist_zero_right] using hd) hz.1

theorem radius_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A)
    (ha : spectrum ℂ a ⊆ ({0} : Set ℂ)) : spectralRadius ℂ a = 0 := by
  refine le_antisymm ?_ bot_le
  unfold spectralRadius
  apply iSup₂_le
  intro z hz
  have he : z = 0 := ha hz
  simp [he]

variable [CompleteSpace Y] [CompleteSpace Z]

set_option maxHeartbeats 2000000 in
theorem spectral_kernel (F : Z →L[ℂ] Y) (S : Z →L[ℂ] Z) (hS : ∀ x, ‖S x‖ = ‖x‖)
    (M : Submodule ℂ (Y × Z)) (hMc : IsClosed (M : Set (Y × Z)))
    (hM : ∀ x : M, triangular F S (x : Y × Z) ∈ M)
    (hs : spectrum ℂ (((triangular F S).domRestrict M).codRestrict M hM) ⊆ ({0} : Set ℂ)) :
    ∀ x : M, (x : Y × Z).2 = 0 := by
  let : CompleteSpace M := hMc.completeSpace_coe
  let Q := ((triangular F S).domRestrict M).codRestrict M hM
  have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Q
  rw [radius_zero Q hs] at ht
  intro x
  by_contra hx
  have hpos : 0 < ‖(x : Y × Z).2‖ := norm_pos_iff.mpr hx
  let c : ℝ := min 1 (‖(x : Y × Z).2‖ / ‖x‖)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hx (by simp [h]))
  have hc : 0 < c := lt_min zero_lt_one (div_pos hpos hxpos)
  have hw (n : ℕ) : ‖(((Q ^ n) x : M) : Y × Z).2‖ = ‖(x : Y × Z).2‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      change ‖S ((((Q ^ n) x : M) : Y × Z).2)‖ = _
      rw [hS, ih]
  have hle (n : ℕ) : c ≤ ‖Q ^ n‖ := by
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ hxpos, ← hw n]
    exact (norm_snd_le _).trans ((Q ^ n).le_opNorm x)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal (‖Q ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal c :=
    ht.eventually (gt_mem_nhds (by simpa using hc))
  obtain ⟨n, hn, hn'⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  have hpow : c ≤ ‖Q ^ n‖ ^ (1 / (n : ℝ)) := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    calc
      c = c ^ (1 : ℝ) := by simp
      _ ≤ c ^ (1 / (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hc (min_le_left _ _)
        ((div_le_one (by positivity)).mpr hnR)
      _ ≤ _ := Real.rpow_le_rpow hc.le (hle n) (by positivity)
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hpow)) hn

set_option maxHeartbeats 1500000 in
theorem annihilator (F : Z →L[ℂ] Y) (S : Z →L[ℂ] Z) (hS : ∀ x, ‖S x‖ = ‖x‖)
    (h : HasQuasinilpotentBoundedBelowDecomposition (triangular F S)) :
    ∃ P : (Y × Z) →L[ℂ] Y, (∀ y, P (y, 0) = y) ∧ ∀ x, P (F x, S x) = 0 := by
  obtain ⟨M, N, hMc, hNc, hC, hM, hN, hQ, hB, _⟩ := h
  let A := triangular F S
  have hker := spectral_kernel F S hS M hMc hM hQ
  have hm0 (m : M) : A m = 0 := by
    change (F (m : Y × Z).2, S (m : Y × Z).2) = 0
    rw [hker m, map_zero, map_zero]
    rfl
  let ht := Submodule.isTopCompl_iff_isCompl_isClosed.mpr ⟨hC, hMc, hNc⟩
  let P₀ := Submodule.projectionOntoL M N ht
  have hp (p : Y × Z) : P₀ p = Submodule.projectionOnto M N hC p := by
    change ((Submodule.projectionOntoL M N ht).toLinearMap) p = _
    rw [Submodule.toLinearMap_projectionOntoL]
  have hpM (m : M) : P₀ m = m := by
    rw [hp]
    exact Submodule.projectionOnto_apply_left hC m
  have hpN (n : N) : P₀ n = 0 := by
    rw [hp]
    exact Submodule.projectionOnto_apply_of_mem_right _ n.2
  have hdecomp (p : Y × Z) : ∃ (m : M) (n : N), (m : Y × Z) + n = p := by
    have H : p ∈ M ⊔ N := by rw [hC.sup_eq_top]; trivial
    obtain ⟨m, hm, n, hn, hp⟩ := Submodule.mem_sup.mp H
    exact ⟨⟨m, hm⟩, ⟨n, hn⟩, hp⟩
  refine ⟨((ContinuousLinearMap.fst ℂ Y Z).domRestrict M).comp P₀, ?_, ?_⟩
  · intro y
    obtain ⟨m, n, e⟩ := hdecomp (y, 0)
    have hn0 : A n = 0 := by
      have ee := congrArg A e
      rw [map_add, hm0, zero_add] at ee
      simpa [A, triangular] using ee
    have hnz : n = 0 := hB (by
      apply Subtype.ext
      change A n = A (0 : Y × Z)
      rw [hn0, map_zero])
    have hm : (m : Y × Z) = (y, 0) := by simpa [hnz] using e
    change (P₀ (y, 0) : Y × Z).1 = y
    rw [← hm, hpM]
    exact congrArg Prod.fst hm
  · intro x
    obtain ⟨m, n, e⟩ := hdecomp (0, x)
    have ee := congrArg A e
    rw [map_add, hm0, zero_add] at ee
    change (P₀ (A (0, x)) : Y × Z).1 = 0
    rw [← ee, hpN (⟨A n, hN n⟩ : N)]
    rfl

end Operator
end OMA.Counter

open OMA.Counter OMA.S_mo_204283
open scoped ENNReal

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204283.main) := by
  intro h
  let Y := Small sub
  let U := ULift (Big Cube)
  let Z := Y × Seq U
  let F := ContinuousLinearMap.fst ℂ Y (Seq U)
  let J : Y →L[ℂ] U := upMap.comp (emb sub)
  have hJ (y : Y) : ‖J y‖ = ‖y‖ := emb_norm sub y
  let S := sh J hJ
  let T := triangular F S
  have hh := h (Y × Z) T 0
  have hy : ∃ y : Y, y ≠ 0 := by
    by_contra! hh'
    exact no_retract sub lower 0 (fun y => by rw [hh' y, map_zero, map_zero])
  have hzero : 0 ∈ approximatePointSpectrum T := by
    rintro ⟨c, hc, hb⟩
    obtain ⟨y, hy⟩ := hy
    have hh' := hb (y, 0)
    have he : (T - (0 : ℂ) • (1 : (Y × Z) →L[ℂ] (Y × Z))) (y, 0) = 0 := by
      simp [T, triangular]
    rw [he, norm_zero] at hh'
    exact (not_lt_of_ge hh') (mul_pos hc (norm_pos_iff.mpr (by simpa using hy)))
  have hS := sh_norm J hJ
  have hd : HasQuasinilpotentBoundedBelowDecomposition T := by
    simpa using (hh hzero).mp (isolated F S norm_fst_le hS)
  obtain ⟨P, hP, hPT⟩ := annihilator F S hS hd
  let a := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => U) ∞ 0
  let L : Big Cube →L[ℂ] Y :=
    -(P.comp ((ContinuousLinearMap.inr ℂ Y Z).comp
      ((ContinuousLinearMap.inr ℂ Y (Seq U)).comp (a.comp upMap))))
  apply no_retract sub lower L
  intro y
  have he := hPT (y, 0)
  change P (y, (0, prepend J hJ (y, 0))) = 0 at he
  rw [prepend_zero] at he
  let b : Seq U := lp.single ∞ 0 (J y)
  change P (y, (0, b)) = 0 at he
  have hs : ((y, (0, b)) : Y × Z) = (y, 0) + (0, (0, b)) := by simp
  rw [hs, map_add, hP] at he
  change -P (0, (0, b)) = y
  calc
    _ = (y + P (0, (0, b))) - P (0, (0, b)) := by rw [he, zero_sub]
    _ = y := by abel
