import OMAStatements.S_mo_126644

open scoped BigOperators InnerProductSpace
open OMA.S_mo_126644
namespace OMA.Aux126644

noncomputable abbrev L (α : Type*) := lp (fun _ : α => ℂ) 2

lemma sq_summable {α : Type*} (x : L α) : Summable (fun a => ‖x a‖ ^ 2) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)

lemma sq_tsum {α : Type*} (x : L α) : ∑' a, ‖x a‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x).symm

noncomputable def pull {α β : Type*} (e : α ≃ β) (x : L β) : L α :=
  ⟨fun a => x (e a), by
    apply memℓp_gen
    exact e.summable_iff.mpr ((lp.memℓp x).summable (by norm_num))⟩

lemma pull_apply {α β : Type*} (e : α ≃ β) (x : L β) (a : α) :
    pull e x a = x (e a) := rfl

set_option maxHeartbeats 800000 in
noncomputable def tens {α β : Type*} (x : L α) (y : L β) : L (α × β) :=
  ⟨fun p => x p.1 * star (y p.2), by
    have hs : Summable (fun p : α × β => ‖x p.1‖ ^ 2 * ‖y p.2‖ ^ 2) := by
      let F : α × β → ℝ := fun p => ‖x p.1‖ ^ 2 * ‖y p.2‖ ^ 2
      have hF : 0 ≤ F := fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      apply (summable_prod_of_nonneg hF).2
      constructor
      · intro a
        exact (sq_summable y).mul_left (‖x a‖ ^ 2)
      · change Summable (fun a => ∑' b, ‖x a‖ ^ 2 * ‖y b‖ ^ 2)
        simp_rw [tsum_mul_left]
        exact (sq_summable x).mul_right _
    apply memℓp_gen
    simpa [norm_mul, norm_star, mul_pow] using hs⟩

lemma inn_tens {α β : Type*} (x z : L α) (y w : L β) :
    ⟪tens x y, tens z w⟫_ℂ = ⟪x, z⟫_ℂ * star ⟪y, w⟫_ℂ := by
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', ← RCLike.star_def]
  rw [show star (∑' b, star (y b) * w b) = ∑' b, star (star (y b) * w b) from Complex.conj_tsum _]
  rw [tsum_mul_tsum_of_summable_norm]
  · apply tsum_congr
    intro p
    change star (x p.1 * star (y p.2)) * (z p.1 * star (w p.2)) = _
    simp only [star_mul, star_star]
    ring
  · simpa only [norm_mul, norm_star] using lp.summable_mul (by norm_num; exact Real.HolderConjugate.two_two) x z
  · simpa only [norm_mul, norm_star] using lp.summable_mul (by norm_num; exact Real.HolderConjugate.two_two) y w

noncomputable def ker {α ι : Type*} [Fintype ι] (v : ι → L α) : L (α × α) :=
  ∑ i, tens (v i) (v i)

lemma pull_ker {α ι : Type*} [Fintype ι] (e : α ≃ α) (v : ι → L α) :
    pull (e.prodCongr e) (ker v) = ker (fun i => pull e (v i)) := by
  apply lp.ext
  funext p
  change ker v (e.prodCongr e p) = (ker (fun i => pull e (v i))) p
  simp only [ker, lp.coeFn_sum, Finset.sum_apply]
  rfl

lemma inn_ker {α ι : Type*} [Fintype ι] (v w : ι → L α) :
    ⟪ker v, ker w⟫_ℂ = ((∑ i, ∑ j, ‖⟪v i, w j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ker, sum_inner]
  simp only [inner_sum, inn_tens, Complex.ofReal_sum]
  congr 1
  funext i
  congr 1
  funext j
  rw [Complex.ofReal_pow]
  exact RCLike.mul_conj (⟪v i, w j⟫_ℂ)

lemma norm_ker {α : Type*} {k : ℕ} (v : Fin k → L α) (hv : Orthonormal ℂ v) :
    ‖ker v‖ ^ 2 = (k : ℝ) := by
  have hself : ⟪ker v, ker v⟫_ℂ = ((‖ker v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  have h := congrArg Complex.re ((hself.symm).trans (inn_ker v v))
  simp only [Complex.ofReal_re] at h
  rw [h]
  classical
  have hnorm (i j : Fin k) : ‖⟪v i, v j⟫_ℂ‖ ^ 2 = if i = j then (1 : ℝ) else 0 := by
    rw [orthonormal_iff_ite.mp hv]
    split <;> simp
  simp [hnorm]

lemma entry_eq {m k : ℕ} (v : Fin k → Hilbert m) (l : Fin m) (i j : Fin k) :
    compressionEntry v l i j = ⟪v i, pull (Equiv.mulLeft (FreeGroup.of l)⁻¹) (v j)⟫_ℂ := by
  simp only [compressionEntry, lp.inner_eq_tsum, RCLike.inner_apply', ← RCLike.star_def]
  rfl

lemma hasQ (m : ℕ) : Q m 2 := by
  classical
  let d : Hilbert m := lp.single 2 1 1
  refine ⟨1, fun _ => d, by omega, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subsingleton.elim _ _
    simp [this, d]
  · intro l
    have he : compressionEntry (fun _ : Fin 1 => d) l 0 0 = 0 := by
      rw [entry_eq]
      change ⟪lp.single 2 1 (1 : ℂ), pull (Equiv.mulLeft (FreeGroup.of l)⁻¹) d⟫_ℂ = 0
      rw [lp.inner_single_left]
      have ha : d ((FreeGroup.of l)⁻¹ * 1) = 0 := by
        dsimp only [d]
        apply lp.single_apply_ne
        simp
      change ⟪(1 : ℂ), d ((FreeGroup.of l)⁻¹ * 1)⟫_ℂ = 0
      rw [ha, inner_zero_right]
    norm_num [Fin.sum_univ_one, he]

abbrev G (m : ℕ) := FreeGroup (Fin m)

def flip {m : ℕ} (s : Fin m × Bool) : Fin m × Bool := (s.1, !s.2)

@[simp] lemma flip_flip {m : ℕ} (s : Fin m × Bool) : flip (flip s) = s := by
  rcases s with ⟨l,b⟩
  cases b <;> rfl

def step {m : ℕ} (s : Fin m × Bool) : G m := FreeGroup.mk [flip s]

@[simp] lemma step_true {m : ℕ} (l : Fin m) : step (l,true) = (FreeGroup.of l)⁻¹ := by
  rw [FreeGroup.of, FreeGroup.inv_mk]
  rfl

@[simp] lemma step_flip {m : ℕ} (s : Fin m × Bool) : step (flip s) = (step s)⁻¹ := by
  rcases s with ⟨l,b⟩
  cases b <;> rfl

lemma word_step {m : ℕ} (s : Fin m × Bool) (g : G m) :
    (step s * g).toWord = if g.toWord.head? = some s then g.toWord.tail else flip s :: g.toWord := by
  rw [FreeGroup.toWord_mul, step, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  change FreeGroup.reduce (flip s :: g.toWord) = _
  rw [FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  rcases s with ⟨l,b⟩
  cases hw : g.toWord with
  | nil => simp
  | cons a as =>
    rcases a with ⟨l', b'⟩
    cases b <;> cases b' <;> simp [flip, eq_comm]

lemma head_step {m : ℕ} (s : Fin m × Bool) (g : G m) :
    (step s * g).toWord.head? = some (flip s) ↔ g.toWord.head? ≠ some s := by
  have hback : step (flip s) * (step s * g) = g := by simp [← mul_assoc]
  by_cases hs : g.toWord.head? = some s
  · simp only [hs, ne_eq, not_true_eq_false, iff_false]
    intro hr
    have h1 := word_step s g
    have h2 := word_step (flip s) (step s * g)
    rw [hback, if_pos hr, h1, if_pos hs] at h2
    cases hg : g.toWord with
    | nil => simp [hg] at hs
    | cons x xs =>
      have hl := congrArg List.length h2
      simp [hg] at hl
      omega
  · simp [word_step, hs]

noncomputable def cost {m : ℕ} (t : ℝ) (s : Fin m × Bool) (g : G m) : ℝ :=
  if g.toWord.head? = some s then t else t⁻¹

lemma cost_sum {m : ℕ} (t : ℝ) (ht : 0 < t) (h1 : 1 ≤ t)
    (ht2 : t ^ 2 = 2 * (m : ℝ) - 1) (g : G m) :
    (∑ s : Fin m × Bool, cost t s g) ≤ 2 * t := by
  classical
  have hcard : (Fintype.card (Fin m × Bool) : ℝ) = 2 * (m : ℝ) := by simp [mul_comm]
  have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hb : (2 * (m : ℝ) - 1) * t⁻¹ = t := by rw [← ht2, pow_two, mul_assoc, hinv, mul_one]
  cases hg : g.toWord.head? with
  | none =>
    simp only [cost, hg, reduceCtorEq, if_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    nlinarith [inv_le_one_of_one_le₀ h1]
  | some s =>
    simp only [cost, hg, Option.some.injEq]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    rw [Finset.sum_congr rfl (g := fun _ => t⁻¹) (by
      intro b hb
      simp [(Finset.mem_erase.mp hb).1.symm])]
    simp only [if_true, Finset.sum_const, nsmul_eq_mul]
    have hh : ((Finset.univ.erase s).card : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Nat.cast_sub, hcard, Nat.cast_one]
      exact Fintype.card_pos_iff.mpr ⟨s⟩
    rw [hh, hb]
    linarith

def move {m : ℕ} (s : Fin m × Bool) : G m × G m ≃ G m × G m :=
  (Equiv.mulLeft (step s)).prodCongr (Equiv.mulLeft (step s))

lemma edge {m : ℕ} (t : ℝ) (ht : 0 < t) (s : Fin m × Bool) (g : G m) (a b : ℝ) :
    2 * (a * b) ≤ cost t s g * a ^ 2 + cost t (flip s) (step s * g) * b ^ 2 := by
  classical
  have hmul : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  by_cases hs : g.toWord.head? = some s
  · simp [cost, head_step, hs]
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [sq_nonneg (t * a - b), congrArg (fun x : ℝ => x * b ^ 2) hmul]
  · simp [cost, head_step, hs]
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [sq_nonneg (t * b - a), congrArg (fun x : ℝ => x * a ^ 2) hmul]

lemma weighted {m : ℕ} (t : ℝ) (ht : 0 < t) (h1 : 1 ≤ t)
    (ht2 : t ^ 2 = 2 * (m : ℝ) - 1) (f : G m × G m → ℝ)
    (hf : Summable (fun p => f p ^ 2)) (hf0 : ∀ p, 0 ≤ f p) :
    (∑ l : Fin m, ∑' p, f p * f (move (l,true) p)) ≤ t * ∑' p, f p ^ 2 := by
  classical
  let C := fun (s : Fin m × Bool) (p : G m × G m) => cost t s p.1 * f p ^ 2
  have hC0 (s) (p) : 0 ≤ C s p := by
    apply mul_nonneg _ (sq_nonneg _)
    unfold cost
    split <;> positivity
  have hC (s) : Summable (C s) := by
    refine (hf.mul_left t).of_nonneg_of_le (hC0 s) (fun p => ?_)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold cost
    split
    · rfl
    · exact (inv_le_one_of_one_le₀ h1).trans h1
  have hE (s : Fin m × Bool) :
      2 * (∑' p, f p * f (move s p)) ≤ (∑' p, C s p) + (∑' p, C (flip s) p) := by
    have hCs : Summable (fun p => C (flip s) (move s p)) := (move s).summable_iff.mpr (hC _)
    have hA := (hC s).add hCs
    have hpt (p) : 2 * (f p * f (move s p)) ≤ C s p + C (flip s) (move s p) :=
      edge t ht s p.1 (f p) (f (move s p))
    have hB : Summable (fun p => 2 * (f p * f (move s p))) :=
      hA.of_nonneg_of_le (fun p => mul_nonneg (by norm_num) (mul_nonneg (hf0 p) (hf0 _))) hpt
    calc
      _ = ∑' p, 2 * (f p * f (move s p)) := (tsum_mul_left).symm
      _ ≤ ∑' p, (C s p + C (flip s) (move s p)) := hB.tsum_le_tsum hpt hA
      _ = _ := by rw [(hC s).tsum_add hCs, (move s).tsum_eq (C (flip s))]
  have hS (u : Finset (Fin m × Bool)) :
      HasSum (fun p => ∑ s ∈ u, C s p) (∑ s ∈ u, ∑' p, C s p) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert s u hsu ih =>
      simpa only [Finset.sum_insert hsu] using (hC s).hasSum.add ih
  have hs := hS Finset.univ
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    2 * (∑ l : Fin m, ∑' p, f p * f (move (l,true) p)) ≤ ∑ s : Fin m × Bool, ∑' p, C s p := by
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      exact Finset.sum_le_sum (fun l _ => hE (l,true))
    _ = ∑' p, ∑ s : Fin m × Bool, C s p := hs.tsum_eq.symm
    _ ≤ 2 * (t * ∑' p, f p ^ 2) := by
      rw [← mul_assoc, ← tsum_mul_left]
      refine hs.summable.tsum_le_tsum (fun p => ?_) (hf.mul_left _)
      dsimp only [C]
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (cost_sum t ht h1 ht2 p.1) (sq_nonneg _)

lemma sum_entries {m k : ℕ} (hm : 2 ≤ m) (v : Fin k → Hilbert m) (hv : Orthonormal ℂ v) :
    (∑ l : Fin m, ∑ i : Fin k, ∑ j : Fin k, ‖compressionEntry v l i j‖ ^ 2) ≤
      Real.sqrt (2 * (m : ℝ) - 1) * (k : ℝ) := by
  let t := Real.sqrt (2 * (m : ℝ) - 1)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ht1 : 1 ≤ t := by
    dsimp [t]
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  let x := ker v
  have hBound (l : Fin m) :
      (∑ i : Fin k, ∑ j : Fin k, ‖compressionEntry v l i j‖ ^ 2) ≤
        ∑' p, ‖x p‖ * ‖x (move (l,true) p)‖ := by
    let y := pull (move (l,true)) x
    have heq : ⟪x, y⟫_ℂ = ((∑ i : Fin k, ∑ j : Fin k, ‖compressionEntry v l i j‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [x, y, move]
      rw [pull_ker, inn_ker]
      simp only [step_true, entry_eq]
    have hnorm : ‖⟪x, y⟫_ℂ‖ = ∑ i : Fin k, ∑ j : Fin k, ‖compressionEntry v l i j‖ ^ 2 := by
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← hnorm, lp.inner_eq_tsum]
    simp only [RCLike.inner_apply', ← RCLike.star_def]
    have hsum : Summable (fun p => ‖star (x p) * y p‖) := by
      simpa only [norm_mul, norm_star] using lp.summable_mul (by norm_num; exact Real.HolderConjugate.two_two) x y
    simpa only [y, pull_apply, norm_mul, norm_star] using norm_tsum_le_tsum_norm hsum
  calc
    _ ≤ ∑ l : Fin m, ∑' p, ‖x p‖ * ‖x (move (l,true) p)‖ := Finset.sum_le_sum (fun l _ => hBound l)
    _ ≤ t * ∑' p, ‖x p‖ ^ 2 :=
      weighted t (by linarith) ht1 (Real.sq_sqrt (by linarith)) _ (sq_summable x) (fun p => norm_nonneg _)
    _ = _ := by rw [sq_tsum, norm_ker v hv]

end OMA.Aux126644

open OMA.Aux126644

theorem OMA.solution : type_of% @OMA.S_mo_126644.main := by
  intro m hm
  unfold fol
  apply le_csInf ⟨2, by norm_num [hasQ m]⟩
  rintro ε ⟨hε, k, v, hk, hv, hQ⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (fun l _ => (hQ l).1)).trans (sum_entries hm v hv)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hle : 1 - ε ^ 2 / 2 ≤ Real.sqrt (2 * (m : ℝ) - 1) / (m : ℝ) := by
    apply (le_div_iff₀ hmR).2
    apply le_of_mul_le_mul_right _ hkR
    convert hsum using 1
    ring
  apply (Real.sqrt_le_iff).2
  exact ⟨hε.le, by linarith⟩
