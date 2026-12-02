import OMAStatements.S_mo_87109
import Mathlib

open MeasureTheory in
theorem OMA.W242.mp.{u} {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (T : Equiv.Perm X) (hT : MeasurePreserving (fun x : X => T x) μ μ)
    (hTi : Measurable (fun x : X => T.symm x)) :
    ∀ z : ℤ, MeasurePreserving (fun x : X => (T ^ z) x) μ μ := by
  let e : X ≃ᵐ X := ⟨T, hT.measurable, hTi⟩
  have hs : MeasurePreserving (fun x : X => T.symm x) μ μ :=
    MeasurePreserving.symm e hT
  have hnat : ∀ k : ℕ, MeasurePreserving (fun x : X => (T ^ k) x) μ μ := by
    intro k
    induction k with
    | zero => exact MeasurePreserving.id μ
    | succ k ih =>
      have : (fun x : X => (T ^ (k + 1)) x) = (fun x => (T ^ k) x) ∘ (fun x => T x) := by
        ext x; simp [pow_succ]
      rw [this]; exact ih.comp hT
  have hnat' : ∀ k : ℕ, MeasurePreserving (fun x : X => (T⁻¹ ^ k) x) μ μ := by
    intro k
    induction k with
    | zero => exact MeasurePreserving.id μ
    | succ k ih =>
      have : (fun x : X => (T⁻¹ ^ (k + 1)) x) = (fun x => (T⁻¹ ^ k) x) ∘ (fun x => T.symm x) := by
        ext x; simp [pow_succ]
      rw [this]; exact ih.comp hs
  intro z
  cases z with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    have := hnat' (k + 1)
    simpa [zpow_negSucc] using this

open MeasureTheory in
theorem OMA.W242.aux.{u} : ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), μ Set.univ = ⊤ →
    ∀ (T : Equiv.Perm X), MeasurePreserving (fun x : X => T x) μ μ →
    Measurable (fun x : X => T.symm x) → Ergodic (fun x : X => T x) μ →
    Conservative (fun x : X => T x) μ →
    ∀ (n : ℕ → ℤ) (W : Set X), MeasurableSet W →
    (∀ i j : ℕ, i ≠ j → Disjoint ((T ^ (n i)) '' W) ((T ^ (n j)) '' W)) →
    (⋃ i : ℕ, (T ^ (n i)) '' W) = Set.univ →
    ∀ A : Set X, MeasurableSet A → μ A < ⊤ →
    ∀ᵐ x ∂μ, x ∈ A → ∀ k : ℕ, x ∈ (T ^ (n k)) '' W →
      {i : ℕ | n k < n i ∧ (T ^ (n i - n k)) x ∈ A}.Finite := by
  intro X _ μ _ T hT hTi _ _ n W hW hdisj _ A hA hAfin
  have mp := OMA.W242.mp μ T hT hTi
  have himg : ∀ z : ℤ, (T ^ z) '' W = (fun x : X => (T ^ (-z)) x) ⁻¹' W := by
    intro z
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : (T ^ (-z)) ((T ^ z) w) = w := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
      rw [this]; exact hw
    · intro h
      refine ⟨_, h, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
  have hmeas : ∀ z : ℤ, MeasurableSet ((T ^ z) '' W) := by
    intro z; rw [himg]; exact (mp (-z)).measurable hW
  have hsum : ∑' i, μ (A ∩ (T ^ (n i)) '' W) ≠ ⊤ := by
    rw [← measure_iUnion]
    · exact ne_of_lt (lt_of_le_of_lt (measure_mono (Set.iUnion_subset fun i => Set.inter_subset_left)) hAfin)
    · intro i j hij
      exact (hdisj i j hij).mono Set.inter_subset_right Set.inter_subset_right
    · intro i; exact hA.inter (hmeas _)
  have key : ∀ k : ℕ, ∀ᵐ x ∂μ, x ∈ A → x ∈ (T ^ (n k)) '' W →
      {i : ℕ | n k < n i ∧ (T ^ (n i - n k)) x ∈ A}.Finite := ?_
  · filter_upwards [ae_all_iff.mpr key] with x h hx k hk using h k hx hk
  intro k
  have hC : ∑' i, μ ((fun x : X => (T ^ (n i - n k)) x) ⁻¹' (A ∩ (T ^ (n i)) '' W)) ≠ ⊤ := by
    have : ∀ i, μ ((fun x : X => (T ^ (n i - n k)) x) ⁻¹' (A ∩ (T ^ (n i)) '' W))
        = μ (A ∩ (T ^ (n i)) '' W) := fun i =>
      (mp (n i - n k)).measure_preimage (hA.inter (hmeas _)).nullMeasurableSet
    simp only [this]; exact hsum
  filter_upwards [ae_finite_setOfPred_mem hC] with x hx _ hxk
  refine hx.subset ?_
  rintro i ⟨_, hi⟩
  refine ⟨hi, ?_⟩
  obtain ⟨w, hw, rfl⟩ := hxk
  refine ⟨w, hw, ?_⟩
  show (T ^ n i) w = (T ^ (n i - n k)) ((T ^ n k) w)
  rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp

theorem OMA.solution : type_of% @OMA.S_mo_87109.main := OMA.W242.aux
