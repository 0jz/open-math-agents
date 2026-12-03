import OMAReductions.R_wp_furstenberg_R1

open MeasureTheory OMA.S_wp_furstenberg

namespace OMA.FuH1

variable (μ : Measure Circle1)

def g (a b : ℕ) (y : Circle1) : Circle1 := (2 ^ a * 3 ^ b : ℕ) • y

theorem g_succ2 (a b : ℕ) (y : Circle1) : g (a + 1) b y = mulBy 2 (g a b y) := by
  simp only [g, mulBy, smul_smul]; congr 1; ring

theorem g_succ3 (a b : ℕ) (y : Circle1) : g a (b + 1) y = mulBy 3 (g a b y) := by
  simp only [g, mulBy, smul_smul]; congr 1; ring

theorem g_mul2 (a b : ℕ) (y : Circle1) : g a b (mulBy 2 y) = g (a + 1) b y := by
  simp only [g, mulBy, smul_smul]; congr 1; ring

theorem g_mul3 (a b : ℕ) (y : Circle1) : g a b (mulBy 3 y) = g a (b + 1) y := by
  simp only [g, mulBy, smul_smul]; congr 1; ring

theorem g_zero (y : Circle1) : g 0 0 y = y := by simp [g]

theorem mp_g (h2 : MeasurePreserving (mulBy 2) μ μ) (h3 : MeasurePreserving (mulBy 3) μ μ)
    (a b : ℕ) : MeasurePreserving (g a b) μ μ := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      have : g 0 0 = id := funext g_zero
      rw [this]; exact MeasurePreserving.id μ
    | succ b ih =>
      have : g 0 (b + 1) = mulBy 3 ∘ g 0 b := funext (g_succ3 0 b)
      rw [this]; exact h3.comp ih
  | succ a ih =>
    have : g (a + 1) b = mulBy 2 ∘ g a b := funext (g_succ2 a b)
    rw [this]; exact h2.comp ih

theorem atom_le {f : Circle1 → Circle1} (hf : MeasurePreserving f μ μ) (z : Circle1) :
    μ {z} ≤ μ {f z} := by
  calc μ {z} ≤ μ (f ⁻¹' {f z}) :=
        measure_mono fun y hy => by rw [Set.mem_singleton_iff.mp hy]; rfl
    _ = μ {f z} := hf.measure_preimage (measurableSet_singleton _).nullMeasurableSet

end OMA.FuH1

open OMA.FuH1 in
theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  intro h μ hμ h2 h3 herg
  by_cases hat : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (h μ hμ h2 h3 herg hat)
  push Not at hat
  obtain ⟨x0, hx0⟩ := hat
  right
  set A : Set Circle1 := {x | 0 < μ {x}} with hA
  have hAc : A.Countable := by
    have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x : Circle1 => ({x} : Set Circle1))
      (fun x => measurableSet_singleton x)
      (fun x y hxy => Set.disjoint_singleton.mpr hxy)
    exact this
  have hAm : MeasurableSet A := hAc.measurableSet
  have hgm : ∀ a b, Measurable (g a b) := fun a b => (mp_g μ h2 h3 a b).measurable
  set S : Set Circle1 := ⋃ a, ⋃ b, g a b ⁻¹' A with hS
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    hgm a b hAm
  have hmemS : ∀ y, y ∈ S ↔ ∃ a b, 0 < μ {g a b y} := by
    intro y; simp [hS, hA]
  have hinv2 : mulBy 2 ⁻¹' S = S := by
    ext y
    rw [Set.mem_preimage, hmemS, hmemS]
    constructor
    · rintro ⟨a, b, hab⟩; rw [g_mul2] at hab; exact ⟨a + 1, b, hab⟩
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      rw [g_mul2, g_succ2]
      exact lt_of_lt_of_le hab (atom_le μ h2 _)
  have hinv3 : mulBy 3 ⁻¹' S = S := by
    ext y
    rw [Set.mem_preimage, hmemS, hmemS]
    constructor
    · rintro ⟨a, b, hab⟩; rw [g_mul3] at hab; exact ⟨a, b + 1, hab⟩
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      rw [g_mul3, g_succ3]
      exact lt_of_lt_of_le hab (atom_le μ h3 _)
  have hSpos : 0 < μ S := by
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hx0) (measure_mono ?_)
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, hmemS]
    exact ⟨0, 0, by rw [g_zero]; exact pos_iff_ne_zero.mpr hx0⟩
  have hSc : μ Sᶜ = 0 := (herg S hSm hinv2 hinv3).resolve_left hSpos.ne'
  have hdiff : ∀ a b, μ (g a b ⁻¹' A \ A) = 0 := by
    intro a b
    have hsub : A ⊆ g a b ⁻¹' A := fun z hz =>
      lt_of_lt_of_le hz (atom_le μ (mp_g μ h2 h3 a b) z)
    rw [measure_sdiff hsub hAm.nullMeasurableSet (measure_ne_top μ A),
      (mp_g μ h2 h3 a b).measure_preimage hAm.nullMeasurableSet, tsub_self]
  refine ⟨A, hAc, ?_⟩
  have hcover : Aᶜ ⊆ Sᶜ ∪ ⋃ a, ⋃ b, (g a b ⁻¹' A \ A) := by
    intro y hy
    by_cases hyS : y ∈ S
    · right
      obtain ⟨a, b, hab⟩ := (hmemS y).mp hyS
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, ⟨hab, hy⟩⟩⟩
    · exact Or.inl hyS
  refine le_antisymm (le_trans (measure_mono hcover) ?_) (zero_le')
  refine le_trans (measure_union_le _ _) ?_
  rw [hSc, zero_add, measure_iUnion_null fun a => measure_iUnion_null fun b => hdiff a b]
