import OMAStatements.S_mo_114868

open OMA.S_mo_114868

namespace OMA.Mo114868Proof

noncomputable def coords (x : Torus) (i : Fin 2) : ℂ :=
  if i = 0 then (x.1 : ℂ) else (x.2 : ℂ)

noncomputable def value (P : Poly) (x : Torus) : ℂ :=
  MvPolynomial.eval (coords x) P

lemma continuous_value (P : Poly) : Continuous (value P) := by
  have hcoe : Continuous (fun z : Circle => (z : ℂ)) := by
    change Continuous (Subtype.val : ↥(Submonoid.unitSphere ℂ) → ℂ)
    exact continuous_subtype_val
  unfold value
  apply (MvPolynomial.continuous_eval P).comp
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simp only [coords, if_pos hi]
    exact hcoe.comp continuous_fst
  · simp only [coords, if_neg hi]
    exact hcoe.comp continuous_snd

lemma norm_value_le (R : Poly) (x : Torus) : ‖value R x‖ ≤ coeffNorm R := by
  classical
  unfold value coeffNorm
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have h (i : Fin 2) : ‖coords x i‖ = 1 := by
    by_cases hi : i = 0 <;> simp [coords, hi, Circle.norm_coe]
  simp [norm_prod, norm_pow, h]

lemma small_value (P : Poly) (r : ℝ) (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Torus, ‖value P x‖ ≤ η →
      ∃ y ∈ torusZeros P, dist x y < r := by
  let U : Set Torus := ⋃ y : torusZeros P, Metric.ball (y : Torus) r
  have hU : IsOpen U := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hextract (x : Torus) (hx : x ∈ U) : ∃ y ∈ torusZeros P, dist x y < r := by
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
    exact ⟨y, y.property, hy⟩
  by_cases h : Uᶜ.Nonempty
  · obtain ⟨a, ha, ham⟩ := hU.isClosed_compl.isCompact.exists_isMinOn h
      (continuous_value P).norm.continuousOn
    have haz : value P a ≠ 0 := by
      intro hzero
      have hmem : a ∈ torusZeros P := hzero
      exact ha (Set.mem_iUnion.mpr ⟨⟨a, hmem⟩, by simpa [Metric.mem_ball] using hr⟩)
    have hap : 0 < ‖value P a‖ := norm_pos_iff.mpr haz
    refine ⟨‖value P a‖ / 2, by positivity, fun x hx => hextract x ?_⟩
    by_contra hnx
    have hl : ‖value P a‖ ≤ ‖value P x‖ := ham hnx
    linarith
  · refine ⟨1, zero_lt_one, fun x _ => hextract x ?_⟩
    by_contra hn
    exact h ⟨x, hn⟩

end OMA.Mo114868Proof

open OMA.Mo114868Proof

theorem OMA.solution : type_of% @OMA.S_mo_114868.main := by
  intro P _
  obtain ⟨δ, hδ, hnear⟩ := small_value P 1 zero_lt_one
  let Z := torusZeros P
  let d : Torus → ℝ := fun x => Metric.infDist x Z
  let S : ℝ → Set ℝ := fun ε => insert 0 (d '' {x | ‖value P x‖ ≤ ε})
  have hz (ε : ℝ) : 0 ∈ S ε := Set.mem_insert _ _
  have hb (ε : ℝ) : BddAbove (S ε) := by
    have hc : IsCompact {x : Torus | ‖value P x‖ ≤ ε} :=
      (isClosed_le (continuous_value P).norm continuous_const).isCompact
    exact ((hc.image (Metric.continuous_infDist_pt Z)).insert 0).bddAbove
  refine ⟨δ, fun ε => sSup (S ε), hδ, ?_, ?_⟩
  · apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro r hr
    obtain ⟨η, hη, hclose⟩ := small_value P (r / 2) (by positivity)
    refine ⟨η, hη, ?_⟩
    intro ε _ hε
    have he : ε ≤ η := le_trans (le_abs_self ε) (le_of_lt (by simpa [Real.dist_eq] using hε))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup (hb ε) (hz ε))]
    refine lt_of_le_of_lt (csSup_le ⟨0, hz ε⟩ ?_) (by linarith : r / 2 < r)
    intro t ht
    rcases Set.mem_insert_iff.mp ht with h | ⟨x, hx, rfl⟩
    · rw [h]
      positivity
    · obtain ⟨y, hy, hxy⟩ := hclose x (le_trans hx he)
      exact ((Metric.infDist_le_dist_of_mem hy).trans_lt hxy).le
  · intro ε _ hεδ R hR x hx
    change MvPolynomial.eval (coords x) (P + R) = 0 at hx
    rw [map_add] at hx
    change value P x + value R x = 0 at hx
    have heq : value P x = -value R x := eq_neg_of_add_eq_zero_left hx
    have he : ‖value P x‖ ≤ ε := by
      rw [heq, norm_neg]
      exact (norm_value_le R x).trans hR
    obtain ⟨y, hy, _⟩ := hnear x (he.trans hεδ.le)
    have hc : IsCompact Z :=
      (isClosed_eq (continuous_value P) continuous_const).isCompact
    obtain ⟨z, hz', hdist⟩ := hc.exists_infDist_eq_dist ⟨y, hy⟩ x
    exact ⟨z, hz', hdist ▸ le_csSup (hb ε) (Set.mem_insert_of_mem _ ⟨x, he, rfl⟩)⟩
