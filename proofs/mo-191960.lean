import OMAStatements.S_mo_191960

open OMA.S_mo_191960 Filter Matrix
open scoped BigOperators Topology Matrix

namespace OMA
section
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def disc (M : Matrix α α ℝ) (c : α → ℝ) (r : ℝ) (i : α) : ℝ :=
  ∑' t : ℕ, r ^ t * ((M ^ t) *ᵥ c) i

lemma exp_bounds (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α)
    (c : α → ℝ) (hc : 0 ≤ c) (t : ℕ) (i : α) :
    0 ≤ ((M ^ t) *ᵥ c) i ∧ ((M ^ t) *ᵥ c) i ≤ ∑ j, c j := by
  obtain ⟨hn, hs⟩ := Matrix.mem_rowStochastic_iff_sum.mp (pow_mem hM t)
  change 0 ≤ ∑ j, (M ^ t) i j * c j ∧ (∑ j, (M ^ t) i j * c j) ≤ ∑ j, c j
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hn i j) (hc j)), ?_⟩
  calc
    _ ≤ ∑ j, (M ^ t) i j * (∑ k, c k) := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ j)) (hn i j)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

lemma disc_summable (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α)
    (c : α → ℝ) (hc : 0 ≤ c) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (i : α) :
    Summable (fun t : ℕ => r ^ t * ((M ^ t) *ᵥ c) i) := by
  refine Summable.of_nonneg_of_le ?_ ?_ ((summable_geometric_of_lt_one hr hr').mul_right (∑ j, c j))
  · exact fun t => mul_nonneg (pow_nonneg hr _) (exp_bounds M hM c hc t i).1
  · exact fun t => mul_le_mul_of_nonneg_left (exp_bounds M hM c hc t i).2 (pow_nonneg hr _)

lemma disc_step (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α)
    (c : α → ℝ) (hc : 0 ≤ c) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (i : α) :
    disc M c r i = c i + r * (M *ᵥ disc M c r) i := by
  have hs := disc_summable M hM c hc hr hr'
  unfold disc
  rw [(hs i).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Matrix.one_mulVec]
  congr 1
  calc
    _ = ∑' t : ℕ, r * (∑ j, M i j * (r ^ t * ((M ^ t) *ᵥ c) j)) := by
      congr 1
      funext t
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec]
      change (r * r ^ t) * (∑ j, M i j * ((M ^ t) *ᵥ c) j) = _
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      change _ = r * (∑ j, M i j * (∑' t : ℕ, r ^ t * ((M ^ t) *ᵥ c) j))
      rw [tsum_mul_left, Summable.tsum_finsetSum]
      · simp only [tsum_mul_left]
      · exact fun j _ => (hs j).mul_left _

lemma merge_mulVec (M : Matrix α α ℝ) {q s : α} (h : q ≠ s)
    (i : {j : α // j ≠ q}) (v : {j : α // j ≠ q} → ℝ) :
    (mergeMatrix M h *ᵥ v) i = ∑ k, M i.val k * v (mergeState h k) := by
  change (∑ j, (∑ k, if mergeState h k = j then M i.val k else 0) * v j) = _
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

lemma merge_stochastic (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α)
    {q s : α} (h : q ≠ s) : mergeMatrix M h ∈ Matrix.rowStochastic ℝ {j : α // j ≠ q} := by
  obtain ⟨hn, hs⟩ := Matrix.mem_rowStochastic_iff_sum.mp hM
  apply Matrix.mem_rowStochastic.mpr
  refine ⟨?_, ?_⟩
  · intro i j
    exact Finset.sum_nonneg fun k _ => by split_ifs <;> first | exact hn _ _ | exact le_rfl
  · funext i
    rw [merge_mulVec]
    simpa using hs i.val

lemma disc_merge (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α)
    (c : α → ℝ) (hc : 0 ≤ c) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {q s : α} (h : q ≠ s) (a : α) (hval : disc M c r s ≤ disc M c r q) :
    disc (mergeMatrix M h) (fun i => c i.val) r (mergeState h a) ≤ disc M c r a := by
  let V := disc M c r
  let U := disc (mergeMatrix M h) (fun i => c i.val) r
  have hredirect (k : α) : V (mergeState h k).val ≤ V k := by
    by_cases hk : k = q
    · subst k
      simpa [mergeState] using hval
    · simp [mergeState, hk]
  let D : {j : α // j ≠ q} → ℝ := fun j => U j - V j.val
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ D ⟨mergeState h a, Finset.mem_univ _⟩
  obtain ⟨hn, hs⟩ := Matrix.mem_rowStochastic_iff_sum.mp hM
  have hu : U i = c i.val + r * (∑ k, M i.val k * U (mergeState h k)) := by
    dsimp only [U]
    rw [disc_step _ (merge_stochastic M hM h) _ (fun j => hc j.val) hr hr', merge_mulVec]
  have hv : V i.val = c i.val + r * (∑ k, M i.val k * V k) :=
    disc_step M hM c hc hr hr' i.val
  have hsum : (∑ k, M i.val k * (U (mergeState h k) - V k)) ≤ D i := by
    calc
      _ ≤ ∑ k, M i.val k * D i := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (hn _ _)
        exact (sub_le_sub_left (hredirect k) _).trans (hi _ (Finset.mem_univ _))
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hd : D i ≤ r * D i := by
    have hmul := mul_le_mul_of_nonneg_left hsum hr
    simp only [mul_sub, Finset.sum_sub_distrib] at hmul
    change U i - V i.val ≤ _
    linarith only [hu, hv, hmul]
  have hzero : D i ≤ 0 := by
    by_contra! hp
    exact (not_lt_of_ge hd) (by simpa using mul_lt_mul_of_pos_right hr' hp)
  have ha : U (mergeState h a) - V (mergeState h a).val ≤ 0 :=
    (hi _ (Finset.mem_univ _)).trans hzero
  exact (sub_nonpos.mp ha).trans (hredirect a)

end

lemma discount_abel (u : ℕ → ℝ) (L : ℝ) (hu : Tendsto u atTop (𝓝 L))
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun t : ℕ => r ^ t * u t)) :
    Tendsto (fun r : ℝ => (1 - r) * ∑' t : ℕ, r ^ t * u t) (𝓝[<] 1) (𝓝 L) := by
  let f : ℕ → ℝ := fun | 0 => u 0 | n + 1 => u (n + 1) - u n
  have htel (n : ℕ) : (∑ j ∈ Finset.range (n + 1), f j) = u n := by
    induction n with
    | zero => simp [f]
    | succ n ih => rw [Finset.sum_range_succ, ih]; change u n + (u (n + 1) - u n) = _; ring
  have hf : Tendsto (fun n => ∑ j ∈ Finset.range n, f j) atTop (𝓝 L) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [htel] using hu
  refine (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hf).congr' ?_
  have hl : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  have hn : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hn, hl] with r hr hr'
  let g : ℕ → ℝ := fun t => r ^ t * u t
  have hg : Summable g := hs r hr.le hr'
  have ht : Summable (fun t : ℕ => g (t + 1)) := (summable_nat_add_iff 1).mpr hg
  have he (t : ℕ) : f (t + 1) * r ^ (t + 1) = g (t + 1) - r * g t := by
    simp only [f, g, pow_succ]
    ring
  have hfs : Summable (fun t : ℕ => f t * r ^ t) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [he] using ht.sub (hg.mul_left r)
  rw [hfs.tsum_eq_zero_add]
  simp only [he, (ht.tsum_sub (hg.mul_left r)), tsum_mul_left]
  change u 0 * r ^ 0 + ((∑' t : ℕ, g (t + 1)) - r * (∑' t, g t)) = (1 - r) * (∑' t, g t)
  have hid := hg.tsum_eq_zero_add
  change (∑' t, g t) = r ^ 0 * u 0 + ∑' t : ℕ, g (t + 1) at hid
  simp only [pow_zero, one_mul] at hid
  rw [pow_zero, mul_one]
  linarith only [hid]

lemma disc_limit {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α)
    (c : α → ℝ) (hc : 0 ≤ c) (a : α) (π : α → ℝ) (hπ : IsLimitFrom M a π) :
    Tendsto (fun r : ℝ => (1 - r) * disc M c r a) (𝓝[<] 1) (𝓝 (dotProduct π c)) := by
  apply discount_abel
  · change Tendsto (fun t : ℕ => ∑ j, (M ^ t) a j * c j) atTop (𝓝 (∑ j, π j * c j))
    apply tendsto_finset_sum
    intro j hj
    exact ((tendsto_pi_nhds.mp hπ) j).mul_const (c j)
  · exact fun r hr hr' => disc_summable M hM c hc hr hr' a

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_191960.main := by
  intro n M hM w q s a h π πq πs hπ hπq hπs
  let c : Fin n → ℝ := fun i => w i
  have hc : 0 ≤ c := fun i => Nat.cast_nonneg (w i)
  have h0 := OMA.disc_limit M hM c hc a π hπ
  have h1 := OMA.disc_limit (mergeMatrix M h) (OMA.merge_stochastic M hM h)
    (fun i => c i.val) (fun i => hc i.val) (mergeState h a) πq hπq
  have h2 := OMA.disc_limit (mergeMatrix M h.symm) (OMA.merge_stochastic M hM h.symm)
    (fun i => c i.val) (fun i => hc i.val) (mergeState h.symm a) πs hπs
  by_contra! hn
  obtain ⟨hnq, hns⟩ := hn
  have eq := (h0.eventually_lt h1 hnq)
  have es := (h0.eventually_lt h2 hns)
  have el : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  have er : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have ef : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), False := by
    filter_upwards [eq, es, el, er] with r hq' hs' hl hr
    rcases le_total (OMA.disc M c r s) (OMA.disc M c r q) with hle | hle
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
        (OMA.disc_merge M hM c hc hr.le hl h a hle) (sub_nonneg.mpr hl.le))) hq'
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
        (OMA.disc_merge M hM c hc hr.le hl h.symm a hle) (sub_nonneg.mpr hl.le))) hs'
  exact ef.exists.choose_spec