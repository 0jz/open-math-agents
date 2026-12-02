import OMAStatements.S_mo_270353
import Mathlib

namespace OMA.W238
open scoped ENNReal

section G
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem hp_pos (hp : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp

open Classical in
noncomputable def restrFun (A : Set ℕ) (x : ∀ n, E n) (n : ℕ) : E n := if n ∈ A then x n else 0

theorem norm_restrFun_le (A : Set ℕ) (x : ∀ n, E n) (n : ℕ) : ‖restrFun A x n‖ ≤ ‖x n‖ := by
  unfold restrFun; split_ifs <;> simp

theorem restr_sum_le (hp : p ≠ ⊤) (A : Set ℕ) (x : lp E p) (s : Finset ℕ) :
    ∑ i ∈ s, ‖restrFun A (⇑x) i‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal :=
  (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_restrFun_le A (⇑x) i)
      (hp_pos hp).le).trans (lp.sum_rpow_le_norm_rpow (hp_pos hp) x s)

noncomputable def restrLM (hp : p ≠ ⊤) (A : Set ℕ) : lp E p →ₗ[ℝ] lp E p where
  toFun x := ⟨restrFun A (⇑x), memℓp_gen' (C := ‖x‖ ^ p.toReal) (restr_sum_le hp A x)⟩
  map_add' x y := by
    apply lp.ext; funext n
    show restrFun A (⇑(x + y)) n = restrFun A (⇑x) n + restrFun A (⇑y) n
    unfold restrFun; split_ifs <;> simp
  map_smul' c x := by
    apply lp.ext; funext n
    show restrFun A (⇑(c • x)) n = c • restrFun A (⇑x) n
    unfold restrFun; split_ifs <;> simp

theorem restrLM_norm_le (hp : p ≠ ⊤) (A : Set ℕ) (x : lp E p) : ‖restrLM hp A x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_sum_le (hp_pos hp) (norm_nonneg _) (restr_sum_le hp A x)

noncomputable def restr (hp : p ≠ ⊤) (A : Set ℕ) : lp E p →L[ℝ] lp E p :=
  (restrLM hp A).mkContinuous 1 (fun x => by rw [one_mul]; exact restrLM_norm_le hp A x)

theorem restr_apply (hp : p ≠ ⊤) (A : Set ℕ) (x : lp E p) (n : ℕ) :
    restr hp A x n = restrFun A (⇑x) n := rfl

theorem restr_norm_le (hp : p ≠ ⊤) (A : Set ℕ) (x : lp E p) : ‖restr hp A x‖ ≤ ‖x‖ :=
  restrLM_norm_le hp A x

theorem lemA [∀ n, FiniteDimensional ℝ (E n)] (Y : Submodule ℝ (lp E p))
    (hY : ¬ FiniteDimensional ℝ Y) (N : ℕ) :
    ∃ y ∈ Y, ‖y‖ = 1 ∧ ∀ n < N, y n = 0 := by
  have h1 : ∃ y ∈ Y, y ≠ 0 ∧ ∀ n < N, y n = 0 := by
    by_contra hcon
    push Not at hcon
    apply hY
    let ev : ∀ i : Fin N, (Y →ₗ[ℝ] E i) := fun i =>
      { toFun := fun x => (x : lp E p) i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let T : Y →ₗ[ℝ] (∀ i : Fin N, E i) := LinearMap.pi ev
    refine FiniteDimensional.of_injective T ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hx0' : (x : lp E p) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨n, hn, hne⟩ := hcon x x.2 hx0'
    exact hne (congrFun hx ⟨n, hn⟩)
  obtain ⟨y, hyY, hy0, hyv⟩ := h1
  refine ⟨‖y‖⁻¹ • y, Y.smul_mem _ hyY, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  · intro n hn
    rw [lp.coeFn_smul, Pi.smul_apply, hyv n hn, smul_zero]

theorem lemB (hp : p ≠ ⊤) (y : lp E p) (ε : ℝ) (hε : 0 < ε) :
    ∃ M0, ∀ M ≥ M0, ‖y - restr hp {n | n < M} y‖ < ε := by
  have h := (lp.hasSum_single hp y).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at h
  obtain ⟨M0, hM0⟩ := h ε hε
  refine ⟨M0, fun M hM => ?_⟩
  have h2 := hM0 M hM
  have h3 : ∑ i ∈ Finset.range M, lp.single p i (y i) = restr hp {n | n < M} y := by
    apply lp.ext; funext n
    rw [lp.coeFn_sum, Finset.sum_apply, restr_apply]
    simp only [lp.single_apply]
    rw [Finset.sum_pi_single]
    simp [restrFun]
  rw [h3, dist_comm, dist_eq_norm] at h2
  exact h2

theorem core [∀ n, FiniteDimensional ℝ (E n)] (hp : p ≠ ⊤) (Y : Submodule ℝ (lp E p))
    (hYc : IsClosed (Y : Set (lp E p))) (hY : ¬ FiniteDimensional ℝ Y) :
    ∃ Z : Submodule ℝ (lp E p), Z ≤ Y ∧
      Nonempty (lp (fun _ : ℕ => ℝ) p ≃L[ℝ] Z) ∧
      ∃ P : lp E p →L[ℝ] lp E p, (∀ x, P x ∈ Z) ∧ ∀ z ∈ Z, P z = z := by
  have hpp := hp_pos hp
  have step : ∀ (k N : ℕ), ∃ yM : lp E p × ℕ, yM.1 ∈ Y ∧ ‖yM.1‖ = 1 ∧ (∀ n < N, yM.1 n = 0) ∧
      N < yM.2 ∧ ‖yM.1 - restr hp {n | n < yM.2} yM.1‖ < (1/2:ℝ)^(k+3) := by
    intro k N
    obtain ⟨y, hyY, hy1, hy0⟩ := lemA Y hY N
    obtain ⟨M0, hM0⟩ := lemB hp y ((1/2:ℝ)^(k+3)) (by positivity)
    exact ⟨(y, max M0 (N+1)), hyY, hy1, hy0,
      lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _), hM0 _ (le_max_left _ _)⟩
  choose G hG using step
  obtain ⟨s, hs_succ⟩ : ∃ s : ℕ → ℕ, ∀ k, s (k+1) = (G k (s k)).2 :=
    ⟨fun k => Nat.rec 0 (fun j N => (G j N).2) k, fun k => rfl⟩
  have hk : ∀ k, ∃ yk : lp E p, yk ∈ Y ∧ ‖yk‖ = 1 ∧ (∀ n < s k, yk n = 0) ∧
      ‖yk - restr hp {n | n < s (k+1)} yk‖ < (1/2:ℝ)^(k+3) := fun k =>
    ⟨(G k (s k)).1, (hG k (s k)).1, (hG k (s k)).2.1, (hG k (s k)).2.2.1,
      by rw [hs_succ]; exact (hG k (s k)).2.2.2.2⟩
  have hslt : ∀ k, s k < s (k+1) := fun k => by rw [hs_succ]; exact (hG k (s k)).2.2.2.1
  choose y hyY hy1 hy0 hyt using hk
  have hsm : StrictMono s := strictMono_nat_of_lt_succ hslt
  have hex : ∀ n, ∃ k, n < s (k+1) := fun n =>
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) hsm.le_apply⟩
  classical
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℕ → ℕ, ∀ n, κ n = Nat.find (hex n) := ⟨_, fun _ => rfl⟩
  have hκ1 : ∀ n, n < s (κ n + 1) := fun n => by rw [hκdef]; exact Nat.find_spec (hex n)
  have hκ2 : ∀ n k, s k ≤ n → n < s (k+1) → κ n = k := by
    intro n k h1 h2
    rw [hκdef]
    refine (Nat.find_eq_iff (hex n)).mpr ⟨h2, fun j hj hlt => ?_⟩
    have : s (j+1) ≤ s k := hsm.monotone hj
    omega
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set ℕ, ∀ k n, n ∈ B k ↔ κ n = k := ⟨fun k => {n | κ n = k}, fun _ _ => Iff.rfl⟩
  have hu_eq : ∀ k, restr hp (B k) (y k) = restr hp {n | n < s (k+1)} (y k) := by
    intro k
    apply lp.ext; funext n
    rw [restr_apply, restr_apply]
    by_cases h1 : n < s k
    · simp [restrFun, hy0 k n h1]
    · have h1' : s k ≤ n := not_lt.mp h1
      by_cases h2 : n < s (k+1)
      · have : κ n = k := hκ2 n k h1' h2
        simp [restrFun, hB, this, h2]
      · have : κ n ≠ k := fun h => h2 (h ▸ hκ1 n)
        simp [restrFun, hB, this, h2]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → lp E p, ∀ k, u k = restr hp (B k) (y k) := ⟨_, fun _ => rfl⟩
  have hyu : ∀ k, ‖y k - u k‖ < (1/2:ℝ)^(k+3) := by
    intro k; rw [hu, hu_eq]; exact hyt k
  have hpow : ∀ k : ℕ, (1/2:ℝ)^(k+3) ≤ 1/8 := by
    intro k
    have h1 : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1/2:ℝ)^(k+3) = (1/2:ℝ)^k * (1/8) := by rw [pow_add]; norm_num
    rw [h2]; linarith
  have hu_norm : ∀ k, 1/2 ≤ ‖u k‖ := by
    intro k
    have h1 : ‖y k‖ ≤ ‖y k - u k‖ + ‖u k‖ := by simpa using norm_add_le (y k - u k) (u k)
    have h2 := hyu k
    have h3 := hpow k
    rw [hy1] at h1; linarith
  have hu_ne : ∀ k, ‖u k‖ ≠ 0 := fun k => (lt_of_lt_of_le (by norm_num) (hu_norm k)).ne'
  have hu_app : ∀ k n, u k n = if κ n = k then y k n else 0 := by
    intro k n; rw [hu, restr_apply]
    by_cases h : κ n = k
    · simp [restrFun, hB, h]
    · simp [restrFun, hB, h]
  have hg : ∀ k, ∃ g : StrongDual ℝ (lp E p), ‖g‖ ≤ 1 ∧ g (u k) = ‖u k‖ :=
    fun k => exists_dual_vector'' ℝ (u k)
  choose g hg1 hg2 using hg
  obtain ⟨f, hf_app⟩ : ∃ f : ℕ → StrongDual ℝ (lp E p),
      ∀ k x, f k x = ‖u k‖⁻¹ * g k (restr hp (B k) x) :=
    ⟨fun k => ‖u k‖⁻¹ • ((g k).comp (restr hp (B k))), fun k x => rfl⟩
  have hrr : ∀ k j, restr hp (B k) (u j) = if j = k then u k else 0 := by
    intro k j
    apply lp.ext; funext n
    rw [restr_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      by_cases hn : κ n = j
      · simp [restrFun, hB, hn]
      · simp [restrFun, hB, hn, hu_app]
    · rw [if_neg hjk, lp.coeFn_zero, Pi.zero_apply]
      by_cases hn : κ n = k
      · have : κ n ≠ j := fun h => hjk (h.symm.trans hn)
        have h0 : u j n = 0 := by rw [hu_app, if_neg this]
        simp [restrFun, hB, hn, h0]
      · simp [restrFun, hB, hn]
  have hfu : ∀ k j, f k (u j) = if j = k then 1 else 0 := by
    intro k j; rw [hf_app, hrr]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl, if_pos rfl, hg2]; exact inv_mul_cancel₀ (hu_ne j)
    · simp [hjk]
  have hf_bound : ∀ k x, |f k x| ≤ 2 * ‖restr hp (B k) x‖ := by
    intro k x; rw [hf_app, abs_mul, abs_inv, abs_norm]
    have h1 : |g k (restr hp (B k) x)| ≤ ‖restr hp (B k) x‖ := by
      have h := (g k).le_opNorm (restr hp (B k) x)
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (hg1 k))
    have h2 : ‖u k‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) (hu_norm k)) (by norm_num)]
      have := hu_norm k; linarith
    exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
  have hblock : ∀ (x : lp E p) (t : Finset ℕ),
      ∑ k ∈ t, ‖restr hp (B k) x‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
    intro x t
    have h1 : HasSum (fun n => ∑ k ∈ t, ‖restr hp (B k) x n‖ ^ p.toReal)
        (∑ k ∈ t, ‖restr hp (B k) x‖ ^ p.toReal) :=
      hasSum_sum (fun k _ => lp.hasSum_norm hpp (restr hp (B k) x))
    refine hasSum_le (fun n => ?_) h1 (lp.hasSum_norm hpp x)
    have h2 : ∀ k, ‖restr hp (B k) x n‖ ^ p.toReal = if κ n = k then ‖x n‖ ^ p.toReal else 0 := by
      intro k; rw [restr_apply]
      by_cases h : κ n = k
      · simp [restrFun, hB, h]
      · simp [restrFun, hB, h, Real.zero_rpow hpp.ne']
    simp only [h2]
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · positivity
  have hQ : ∀ (x : lp E p) (t : Finset ℕ),
      ∑ k ∈ t, ‖f k x‖ ^ p.toReal ≤ (2 * ‖x‖) ^ p.toReal := by
    intro x t
    calc ∑ k ∈ t, ‖f k x‖ ^ p.toReal
        ≤ ∑ k ∈ t, (2:ℝ) ^ p.toReal * ‖restr hp (B k) x‖ ^ p.toReal :=
          Finset.sum_le_sum fun k _ => by
            rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
            exact Real.rpow_le_rpow (norm_nonneg _)
              (by rw [Real.norm_eq_abs]; exact hf_bound k x) hpp.le
      _ = (2:ℝ) ^ p.toReal * ∑ k ∈ t, ‖restr hp (B k) x‖ ^ p.toReal := (Finset.mul_sum _ _ _).symm
      _ ≤ (2:ℝ) ^ p.toReal * ‖x‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_left (hblock x t) (by positivity)
      _ = (2 * ‖x‖) ^ p.toReal := (Real.mul_rpow (by norm_num) (norm_nonneg _)).symm
  let Q0lm : lp E p →ₗ[ℝ] lp (fun _ : ℕ => ℝ) p :=
    { toFun := fun x => ⟨fun k => f k x, memℓp_gen' (C := (2 * ‖x‖) ^ p.toReal) (hQ x)⟩
      map_add' := fun x x' => by
        apply lp.ext; funext k
        show f k (x + x') = f k x + f k x'
        exact map_add _ _ _
      map_smul' := fun c x => by
        apply lp.ext; funext k
        show f k (c • x) = c • f k x
        exact map_smul _ _ _ }
  obtain ⟨Q0, hQ0_app⟩ : ∃ Q0 : lp E p →L[ℝ] lp (fun _ : ℕ => ℝ) p, ∀ x k, Q0 x k = f k x :=
    ⟨Q0lm.mkContinuous 2 (fun x => lp.norm_le_of_forall_sum_le hpp (by positivity) (hQ x)),
      fun x k => rfl⟩
  have hJ : ∀ (a : lp (fun _ : ℕ => ℝ) p) (t : Finset ℕ),
      ∑ n ∈ t, ‖a (κ n) • y (κ n) n‖ ^ p.toReal ≤ ‖a‖ ^ p.toReal := by
    intro a t
    have inner : ∀ k, ∑ n ∈ t with κ n = k, ‖a (κ n) • y (κ n) n‖ ^ p.toReal
        ≤ ‖a k‖ ^ p.toReal := by
      intro k
      calc ∑ n ∈ t with κ n = k, ‖a (κ n) • y (κ n) n‖ ^ p.toReal
          = ∑ n ∈ t with κ n = k, ‖a k‖ ^ p.toReal * ‖y k n‖ ^ p.toReal :=
            Finset.sum_congr rfl (fun n hn => by
              rw [(Finset.mem_filter.mp hn).2, norm_smul,
                Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])
        _ = ‖a k‖ ^ p.toReal * ∑ n ∈ t with κ n = k, ‖y k n‖ ^ p.toReal :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ‖a k‖ ^ p.toReal * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h := lp.sum_rpow_le_norm_rpow hpp (y k) (t.filter (fun n => κ n = k))
            rw [hy1, Real.one_rpow] at h
            exact h
        _ = ‖a k‖ ^ p.toReal := mul_one _
    rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := t.image κ)
      (fun n hn => Finset.mem_image_of_mem κ hn)]
    exact (Finset.sum_le_sum fun k _ => inner k).trans (lp.sum_rpow_le_norm_rpow hpp a _)
  let Jlm : lp (fun _ : ℕ => ℝ) p →ₗ[ℝ] lp E p :=
    { toFun := fun a => ⟨fun n => a (κ n) • y (κ n) n, memℓp_gen' (C := ‖a‖ ^ p.toReal) (hJ a)⟩
      map_add' := fun a b => by
        apply lp.ext; funext n
        show (a + b) (κ n) • y (κ n) n = a (κ n) • y (κ n) n + b (κ n) • y (κ n) n
        rw [lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := fun c a => by
        apply lp.ext; funext n
        show (c • a) (κ n) • y (κ n) n = c • (a (κ n) • y (κ n) n)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_assoc] }
  obtain ⟨J, hJ_app⟩ : ∃ J : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp E p,
      ∀ a n, J a n = a (κ n) • y (κ n) n :=
    ⟨Jlm.mkContinuous 1 (fun a => by
      rw [one_mul]; exact lp.norm_le_of_forall_sum_le hpp (norm_nonneg _) (hJ a)),
      fun a n => rfl⟩
  have hJsingle : ∀ k (c : ℝ), J (lp.single p k c) = c • u k := by
    intro k c; apply lp.ext; funext n
    rw [hJ_app, lp.coeFn_smul, Pi.smul_apply, hu_app, lp.single_apply]
    by_cases h : κ n = k
    · rw [h]; simp
    · simp [h, Pi.single_eq_of_ne h]
  have hQJ : ∀ a, Q0 (J a) = a := by
    intro a; apply lp.ext; funext k
    rw [hQ0_app, hf_app]
    have h1 : restr hp (B k) (J a) = a k • u k := by
      apply lp.ext; funext n
      rw [restr_apply, lp.coeFn_smul, Pi.smul_apply, hu_app]
      by_cases h : κ n = k
      · simp [restrFun, hB, h, hJ_app]
      · simp [restrFun, hB, h]
    rw [h1, map_smul, hg2, smul_eq_mul, mul_comm (a k), ← mul_assoc, inv_mul_cancel₀ (hu_ne k),
      one_mul]
  obtain ⟨T, hT_app⟩ : ∃ T : ℕ → (lp E p →L[ℝ] lp E p),
      (∀ k x, T k x = f k x • (y k - u k)) ∧ ∀ k, ‖T k‖ = ‖f k‖ * ‖y k - u k‖ :=
    ⟨fun k => (f k).smulRight (y k - u k), fun k x => rfl,
      fun k => ContinuousLinearMap.norm_smulRight_apply _ _⟩
  have hTn : ∀ k, ‖T k‖ ≤ 1/4 * (1/2:ℝ)^k := by
    intro k
    rw [hT_app.2]
    have hfn : ‖f k‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => by
      rw [Real.norm_eq_abs]
      exact (hf_bound k x).trans
        (mul_le_mul_of_nonneg_left (restr_norm_le hp (B k) x) (by norm_num)))
    have h := hyu k
    calc ‖f k‖ * ‖y k - u k‖ ≤ 2 * (1/2:ℝ)^(k+3) :=
          mul_le_mul hfn h.le (norm_nonneg _) (by norm_num)
      _ = 1/4 * (1/2:ℝ)^k := by ring
  have hgeo : HasSum (fun k : ℕ => 1/4 * (1/2:ℝ)^k) (1/4 * 2) :=
    hasSum_geometric_two.mul_left (1/4)
  have hTs : Summable T := Summable.of_norm_bounded hgeo.summable hTn
  have hKn : ‖∑' k, T k‖ < 1 := lt_of_le_of_lt (tsum_of_norm_bounded hgeo hTn) (by norm_num)
  have hKu : ∀ j, (∑' k, T k) (u j) = y j - u j := by
    intro j
    have h1 : HasSum (fun k => T k (u j)) ((∑' k, T k) (u j)) :=
      (ContinuousLinearMap.apply ℝ (lp E p) (u j)).hasSum hTs.hasSum
    have h2 : HasSum (fun k => T k (u j)) (T j (u j)) := hasSum_single j (fun k hk => by
      rw [hT_app.1, hfu, if_neg (Ne.symm hk), zero_smul])
    rw [h1.unique h2, hT_app.1, hfu, if_pos rfl, one_smul]
  obtain ⟨Φ, Φi, hinv, hΦ⟩ : ∃ Φ Φi : lp E p →L[ℝ] lp E p,
      (∀ x, Φi (Φ x) = x) ∧ ∀ x, Φ x = x + (∑' k, T k) x := by
    let U : (lp E p →L[ℝ] lp E p)ˣ := Units.oneSub (-(∑' k, T k)) (by rw [norm_neg]; exact hKn)
    refine ⟨(U : lp E p →L[ℝ] lp E p), ((U⁻¹ : (lp E p →L[ℝ] lp E p)ˣ) : lp E p →L[ℝ] lp E p),
      fun x => ?_, fun x => ?_⟩
    · have h : ((U⁻¹ : (lp E p →L[ℝ] lp E p)ˣ) : lp E p →L[ℝ] lp E p) *
          (U : lp E p →L[ℝ] lp E p) = 1 := U.inv_mul
      exact DFunLike.congr_fun h x
    · have h : (U : lp E p →L[ℝ] lp E p) = 1 - -(∑' k, T k) := Units.val_oneSub _ _
      rw [h]; simp
  have hΦu : ∀ j, Φ (u j) = y j := by
    intro j; rw [hΦ, hKu]; abel
  have hBA : ∀ a, Q0 (Φi (Φ (J a))) = a := by
    intro a; rw [hinv, hQJ]
  have hAY : ∀ a, Φ (J a) ∈ Y := by
    intro a
    have h1 : HasSum (fun k => (Φ.comp J) (lp.single p k (a k))) ((Φ.comp J) a) :=
      (Φ.comp J).hasSum (lp.hasSum_single hp a)
    refine hYc.mem_of_tendsto h1 (Filter.Eventually.of_forall fun t => ?_)
    refine Y.sum_mem fun k _ => ?_
    show Φ (J (lp.single p k (a k))) ∈ Y
    rw [hJsingle, map_smul, hΦu]
    exact Y.smul_mem _ (hyY k)
  refine ⟨LinearMap.range ((Φ.comp J : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp E p) :
      lp (fun _ : ℕ => ℝ) p →ₗ[ℝ] lp E p), ?_, ⟨?_⟩, (Φ.comp J).comp (Q0.comp Φi), ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact hAY a
  · exact ContinuousLinearEquiv.equivOfInverse
      ((Φ.comp J).codRestrict _ (fun a => LinearMap.mem_range_self _ a))
      ((Q0.comp Φi).comp (Submodule.subtypeL _))
      (fun a => hBA a)
      (by
        rintro ⟨_, a, rfl⟩
        apply Subtype.ext
        show Φ (J (Q0 (Φi (Φ (J a))))) = Φ (J a)
        rw [hBA])
  · intro x; exact LinearMap.mem_range_self _ _
  · rintro _ ⟨a, rfl⟩
    show Φ (J (Q0 (Φi (Φ (J a))))) = Φ (J a)
    rw [hBA]

end G
end OMA.W238

theorem OMA.solution : type_of% @OMA.S_mo_270353.main := by
  intro p q _ _ hp Y hYc hY
  exact OMA.W238.core hp Y hYc hY
