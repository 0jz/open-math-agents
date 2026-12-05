import OMAStatements.S_mo_405534
import Mathlib

namespace OMAaux405534

universe u v

theorem part1 {G : Type u} {H : Type v} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
    [DiscreteTopology (MonoidHom.ker q)] (hs : Function.Surjective q) :
    ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
      ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g) := by
  let φ : G →* H ⧸ Subgroup.center H := (QuotientGroup.mk' (Subgroup.center H)).comp q
  have hφs : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp hs
  have hker : Subgroup.center G = φ.ker := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    have h1 : φ g = 1 ↔ q g ∈ Subgroup.center H := by
      simp [φ]
    rw [h1, Subgroup.mem_center_iff]
    constructor
    · intro hg y
      obtain ⟨x, rfl⟩ := hs y
      rw [← map_mul, ← map_mul, hg x]
    · intro hg x
      have hmem : ∀ x : G, x * g * x⁻¹ * g⁻¹ ∈ q.ker := by
        intro x
        rw [MonoidHom.mem_ker]
        simp only [map_mul, map_inv]
        rw [hg (q x)]
        group
      let F : G → q.ker := fun x => ⟨x * g * x⁻¹ * g⁻¹, hmem x⟩
      have hF : Continuous F := by
        apply Continuous.subtype_mk
        fun_prop
      have hconst : F x = F 1 := PreconnectedSpace.constant inferInstance hF
      have h2 : x * g * x⁻¹ * g⁻¹ = 1 := by
        have := congrArg Subtype.val hconst
        simpa [F] using this
      calc x * g = (x * g * x⁻¹ * g⁻¹) * (g * x) := by group
        _ = g * x := by rw [h2, one_mul]
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφs), fun g => rfl⟩

theorem halving (g : ℝ →+ AddCircle (1:ℝ)) (δ : ℝ)
    (hδ : ∀ x : ℝ, |x| < δ → ∃ c : ℝ, |c| < 1/4 ∧ g x = (c : AddCircle (1:ℝ)))
    (x c : ℝ) (hx : |x| < δ) (hc : |c| < 1/4) (hxc : g x = (c : AddCircle (1:ℝ))) :
    g (x/2) = ((c/2 : ℝ) : AddCircle (1:ℝ)) := by
  have hx2 : |x/2| < δ := by
    rw [abs_div, abs_two]; linarith [abs_nonneg x]
  obtain ⟨c', hc', hgc'⟩ := hδ (x/2) hx2
  have h1 : ((c' + c' - c : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, ← hgc', ← hxc, ← map_add]
    rw [add_halves, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hn' : (n : ℝ) = c' + c' - c := by simpa using hn
  have habs : |(n : ℝ)| < 1 := by
    rw [hn']
    rw [abs_lt] at hc hc' ⊢
    constructor <;> linarith [hc.1, hc.2, hc'.1, hc'.2]
  have hn0 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.mp this
  have : c' = c/2 := by
    rw [hn0] at hn'
    simp at hn'
    linarith
  rw [hgc', this]

theorem linear_form (g : ℝ →+ AddCircle (1:ℝ)) (hg : Continuous g) :
    ∃ a : ℝ, ∀ x : ℝ, g x = ((a * x : ℝ) : AddCircle (1:ℝ)) := by
  have hopen : IsOpen (g ⁻¹' (((↑) : ℝ → AddCircle (1:ℝ)) '' Metric.ball (0:ℝ) (1/4))) :=
    (QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball).preimage hg
  have h0 : (0:ℝ) ∈ g ⁻¹' (((↑) : ℝ → AddCircle (1:ℝ)) '' Metric.ball (0:ℝ) (1/4)) := by
    refine ⟨0, by simp, by simp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hδ : ∀ x : ℝ, |x| < ε → ∃ c : ℝ, |c| < 1/4 ∧ g x = (c : AddCircle (1:ℝ)) := by
    intro x hx
    have hxb : x ∈ Metric.ball (0:ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact hx
    obtain ⟨c, hc, hgc⟩ := hball hxb
    refine ⟨c, ?_, hgc.symm⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hc
    exact hc
  have hδ₀pos : 0 < ε / 2 := by positivity
  have hδ₀lt : |ε / 2| < ε := by rw [abs_of_pos hδ₀pos]; linarith
  obtain ⟨c₀, hc₀, hgc₀⟩ := hδ (ε / 2) hδ₀lt
  have key : ∀ k : ℕ, |ε / 2 / 2^k| < ε ∧ |c₀ / 2^k| < 1/4 ∧
      g (ε / 2 / 2^k) = ((c₀ / 2^k : ℝ) : AddCircle (1:ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_zero, div_one]; exact hδ₀lt
      · rw [pow_zero, div_one]; exact hc₀
      · rw [pow_zero, div_one, div_one]; exact hgc₀
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have e1 : ε / 2 / 2^(k+1) = ε / 2 / 2^k / 2 := by rw [pow_succ, div_div (ε / 2)]
      have e2 : c₀ / 2^(k+1) = c₀ / 2^k / 2 := by rw [pow_succ, div_div]
      rw [e1, e2]
      refine ⟨?_, ?_, halving g ε hδ _ _ h1 h2 h3⟩
      · rw [abs_div, abs_two]; linarith [abs_nonneg (ε / 2 / 2^k)]
      · rw [abs_div, abs_two]; linarith [abs_nonneg (c₀ / 2^k)]
  refine ⟨c₀ / (ε / 2), ?_⟩
  let L : ℝ →+ AddCircle (1:ℝ) :=
    (QuotientAddGroup.mk' _).comp (AddMonoidHom.mulLeft (c₀ / (ε / 2)))
  have hL : ∀ x, L x = ((c₀ / (ε / 2) * x : ℝ) : AddCircle (1:ℝ)) := fun x => rfl
  have hLc : Continuous L := by
    have : (L : ℝ → AddCircle (1:ℝ)) =
        fun x => (QuotientAddGroup.mk' _ : ℝ → AddCircle (1:ℝ)) (c₀ / (ε / 2) * x) := rfl
    rw [this]
    exact (AddCircle.continuous_mk' _).comp (continuous_const.mul continuous_id)
  let S : AddSubgroup ℝ := AddMonoidHom.eqLocus g L
  have hSclosed : IsClosed (S : Set ℝ) := isClosed_eq hg hLc
  have hSdense : Dense (S : Set ℝ) := by
    apply AddSubgroup.dense_of_not_isolated_zero
    intro η hη
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ε / 2 / η) (one_lt_two)
    refine ⟨ε / 2 / 2^k, ?_, by positivity, ?_⟩
    · show g (ε / 2 / 2^k) = L (ε / 2 / 2^k)
      rw [hL, (key k).2.2]
      congr 1
      field_simp
    · rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at hk
      linarith
  intro x
  have : x ∈ (S : Set ℝ) := by
    rw [← hSclosed.closure_eq, hSdense.closure_eq]; trivial
  exact this

theorem aut_sq (f : AddCircle (1:ℝ) ≃ₜ+ AddCircle (1:ℝ)) :
    f.trans f = ContinuousAddEquiv.refl _ := by
  let g : ℝ →+ AddCircle (1:ℝ) :=
    (f : AddCircle (1:ℝ) →+ AddCircle (1:ℝ)).comp (QuotientAddGroup.mk' _)
  have hg : ∀ x : ℝ, g x = f (x : AddCircle (1:ℝ)) := fun x => rfl
  have hgc : Continuous g := by
    have : (g : ℝ → AddCircle (1:ℝ)) =
        fun x => f ((QuotientAddGroup.mk' _ : ℝ → AddCircle (1:ℝ)) x) := rfl
    rw [this]
    exact f.continuous.comp (AddCircle.continuous_mk' _)
  obtain ⟨a, ha⟩ := linear_form g hgc
  have ha' : ∀ x : ℝ, f (x : AddCircle (1:ℝ)) = ((a * x : ℝ) : AddCircle (1:ℝ)) :=
    fun x => (hg x).symm.trans (ha x)
  have h1 : ((a : ℝ) : AddCircle (1:ℝ)) = 0 := by
    have := ha' 1
    rw [AddCircle.coe_period, map_zero, mul_one] at this
    exact this.symm
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h1
  have hna : (n : ℝ) = a := by simpa using hn
  have hinj : ∀ x : ℝ, ((a * x : ℝ) : AddCircle (1:ℝ)) = 0 →
      ((x : ℝ) : AddCircle (1:ℝ)) = 0 := by
    intro x hx
    apply f.injective
    rw [ha', hx, map_zero]
  have hnn : n * n = 1 := by
    by_cases h0 : n = 0
    · exfalso
      have h2 : (((1/2 : ℝ)) : AddCircle (1:ℝ)) = 0 := hinj _ (by rw [← hna, h0]; simp)
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h2
      have hm' : (2 * m : ℝ) = 1 := by
        simp at hm
        linarith
      have : (2 * m : ℤ) = 1 := by exact_mod_cast hm'
      omega
    · have hne : (n : ℝ) ≠ 0 := by exact_mod_cast h0
      have h2 : (((1/n : ℝ)) : AddCircle (1:ℝ)) = 0 := hinj _ (by
        rw [← hna, mul_one_div_cancel hne]; exact AddCircle.coe_period _)
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h2
      have hm' : (n * m : ℝ) = 1 := by
        have : (m : ℝ) = 1 / n := by simpa using hm
        rw [this]; field_simp
      have hmn : n * m = 1 := by exact_mod_cast hm'
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with h | h <;> subst h <;> norm_num
  ext y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [ContinuousAddEquiv.trans_apply, ContinuousAddEquiv.refl_apply]
  show f (f (x : AddCircle (1:ℝ))) = (x : AddCircle (1:ℝ))
  rw [ha', ha', ← hna, ← mul_assoc]
  have : (n : ℝ) * n = 1 := by exact_mod_cast hnn
  rw [this, one_mul]

noncomputable def dbl : ℝ ≃ₜ+ ℝ :=
  ContinuousAddEquiv.mk' (Homeomorph.mulLeft₀ (2:ℝ) two_ne_zero) (fun x y => by simp [mul_add])

theorem part3 : ¬ ∃ e : (ℝ ≃ₜ+ ℝ) ≃ (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)),
    ∀ a b, e (a.trans b) = (e a).trans (e b) := by
  rintro ⟨e, he⟩
  have h1 : e (dbl.trans dbl) =
      e ((ContinuousAddEquiv.refl ℝ).trans (ContinuousAddEquiv.refl ℝ)) := by
    rw [he, he, aut_sq, aut_sq]
  have h2 := e.injective h1
  have hd : ∀ x : ℝ, dbl x = 2 * x := fun x => rfl
  have h3 : dbl (dbl 1) = 1 := congrArg (fun t : ℝ ≃ₜ+ ℝ => t 1) h2
  rw [hd, hd] at h3
  norm_num at h3

end OMAaux405534

theorem OMA.solution : type_of% @OMA.S_mo_405534.main := by
  refine ⟨?_, AddCircle.isCoveringMap_coe _, OMAaux405534.part3⟩
  intro G H _ _ _ _ _ _ q _ hs _
  exact OMAaux405534.part1 q hs
