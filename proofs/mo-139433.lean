import OMAStatements.S_mo_139433

namespace OMA.S_mo_139433

open Filter
open scoped Pointwise

universe u v

abbrev ZG := ULift.{u} (Multiplicative ℤ)
abbrev ZX := ULift.{v} ℤ

def zval (g : ZG.{u}) : ℤ := g.down.toAdd
def zelt (x : ℤ) : ZG.{u} := ⟨Multiplicative.ofAdd x⟩

def zEquiv : ℤ ≃ ZG.{u} where
  toFun := zelt
  invFun := zval
  left_inv _ := rfl
  right_inv _ := rfl

instance zAction : MulAction ZG.{u} ZX.{v} where
  smul g x := ⟨zval g + x.down⟩
  one_smul x := congrArg ULift.up (zero_add x.down)
  mul_smul g h x := congrArg ULift.up (add_assoc (zval g) (zval h) x.down)

instance zContinuous : ContinuousConstSMul ZG.{u} ZX.{v} where
  continuous_const_smul _ := continuous_of_discreteTopology

instance zMinimal : MulAction.IsMinimal ZG.{u} ZX.{v} where
  dense_orbit x := by
    refine dense_univ.mono ?_
    intro y _
    refine ⟨zelt (y.down - x.down), ?_⟩
    apply ULift.down_injective
    change y.down - x.down + x.down = y.down
    omega

lemma zfree (g : ZG.{u}) (x : ZX.{v}) (h : g • x = x) : g = 1 := by
  have he := congrArg ULift.down h
  change zval g + x.down = x.down at he
  apply zEquiv.symm.injective
  change zval g = (0 : ℤ)
  omega

def zinterval (a b : ℤ) : Finset ZG.{u} :=
  (Finset.range (b - a).toNat).map ((Nat.castEmbedding (R := ℤ)).trans
    ((addLeftEmbedding a).trans zEquiv.toEmbedding))

lemma mem_zinterval (g : ZG.{u}) (a b : ℤ) :
    g ∈ zinterval a b ↔ a ≤ zval g ∧ zval g < b := by
  rw [zinterval, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    change a ≤ a + (j : ℤ) ∧ a + (j : ℤ) < b
    omega
  · intro h
    refine ⟨(zval g - a).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    apply zEquiv.symm.injective
    change a + ((zval g - a).toNat : ℤ) = zval g
    omega

lemma card_zinterval (a b : ℤ) : (zinterval.{u} a b).card = (b - a).toNat := by
  simp [zinterval]

def zF (n : ℕ) : Finset ZG.{u} := zinterval 0 ((n : ℤ) + 1)

lemma card_zF (n : ℕ) : (zF.{u} n).card = n + 1 := by
  rw [zF, card_zinterval]
  omega

lemma zsmall (C : ℝ) (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    (hC : ∀ n, f n ≤ C / ((zF.{u} n).card : ℝ)) : Tendsto f atTop (nhds 0) := by
  have hden : Tendsto (fun n : ℕ => ((zF.{u} n).card : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    simp [card_zF]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hden.const_div_atTop C) h0 hC

lemma image_zF [DecidableEq ZG.{u}] (g : ZG.{u}) (n : ℕ) :
    (zF n).image (fun h => g * h) = zinterval (zval g) (zval g + ((n : ℤ) + 1)) := by
  ext k
  simp only [Finset.mem_image, zF, mem_zinterval]
  constructor
  · rintro ⟨h, hh, rfl⟩
    change zval g ≤ zval g + zval h ∧ zval g + zval h < _
    omega
  · intro hk
    refine ⟨zelt (zval k - zval g), ?_, ?_⟩
    · change 0 ≤ zval k - zval g ∧ zval k - zval g < _
      omega
    · apply zEquiv.symm.injective
      change zval g + (zval k - zval g) = zval k
      omega

lemma zfolner : IsFolnerSequence zF.{u} := by
  letI : DecidableEq ZG.{u} := fun a b => Classical.propDecidable (a = b)
  constructor
  · intro n
    exact Finset.card_pos.mp (by simp [card_zF])
  · intro g
    let a := zval g
    let p := min a 0
    let q := max a 0
    refine zsmall.{u} ((2 * (q - p).toNat : ℕ) : ℝ) _ (fun n => by positivity) (fun n => ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hbound : (symmDiff ((zF n).image (fun h => g * h)) (zF n)).card ≤
        2 * (q - p).toNat := by
      let b : ℤ := (n : ℤ) + 1
      have hsub : symmDiff ((zF n).image (fun h => g * h)) (zF n) ⊆
          zinterval p q ∪ zinterval (b + p) (b + q) := by
        intro k hk
        rw [image_zF, zF, Finset.mem_symmDiff] at hk
        simp only [mem_zinterval] at hk
        simp only [Finset.mem_union, mem_zinterval]
        dsimp [a, p, q, b]
        omega
      calc
        _ ≤ (zinterval p q ∪ zinterval (b + p) (b + q)).card := Finset.card_le_card hsub
        _ ≤ (zinterval p q).card + (zinterval (b + p) (b + q)).card := Finset.card_union_le _ _
        _ = _ := by
          rw [card_zinterval, card_zinterval, show b + q - (b + p) = q - p by omega]
          omega
    exact_mod_cast hbound

def zE : Set ZX.{v} := {ULift.up 0, ULift.up 1}

lemma zcount (s : Finset ZG.{u}) (x : ZX.{v}) :
    s.sum (fun g => zE.indicator (fun _ => (1 : ℝ)) (g • x)) ≤ 2 := by
  classical
  have hs : s.filter (fun g => g • x ∈ zE) ⊆
      ({zelt (-x.down), zelt (1 - x.down)} : Finset ZG.{u}) := by
    intro g hg
    have hx := (Finset.mem_filter.mp hg).2
    simp only [zE, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx with hx | hx
    · left
      apply zEquiv.symm.injective
      change zval g = -x.down
      have he := congrArg ULift.down hx
      change zval g + x.down = 0 at he
      omega
    · right
      apply zEquiv.symm.injective
      change zval g = 1 - x.down
      have he := congrArg ULift.down hx
      change zval g + x.down = 1 at he
      omega
  have hc := Finset.card_le_card hs
  have hd : ({zelt (-x.down), zelt (1 - x.down)} : Finset ZG.{u}).card = 2 := by
    rw [Finset.card_insert_of_notMem]
    · simp
    · simp only [Finset.mem_singleton]
      intro he
      have he' := congrArg zval he
      change -x.down = 1 - x.down at he'
      omega
  rw [hd] at hc
  simp only [Set.indicator]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

lemma zocap : orbitCapacity zF.{u} zE.{v} = 0 := by
  classical
  unfold orbitCapacity
  apply Tendsto.limsup_eq
  refine zsmall.{u} 2 _ (fun n => ?_) (fun n => ?_)
  · have hn (x : ZX.{v}) : 0 ≤ (zF n).sum (fun g => zE.indicator (fun _ => (1 : ℝ)) (g • x)) := by
      apply Finset.sum_nonneg
      intro g _
      simp only [Set.indicator]
      split <;> norm_num
    exact mul_nonneg (by positivity) (le_ciSup_of_le ⟨2, by rintro _ ⟨x, rfl⟩; exact zcount _ x⟩
      (ULift.up 0) (hn (ULift.up 0)))
  · rw [one_div, div_eq_mul_inv, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (ciSup_le (fun x => zcount _ x)) (by positivity)

lemma znotthin : ¬ IsThin ZG.{u} zE.{v} := by
  rintro ⟨_, h⟩
  let x₀ : ZX.{v} := ULift.up 0
  let x₁ : ZX.{v} := ULift.up 1
  obtain ⟨M, V, g, _, hcov, hsub, hdis⟩ :=
    h {x₀} (isOpen_discrete _) ⟨x₀, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (show x₀ ∈ zE by simp [zE, x₀]))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov (show x₁ ∈ zE by simp [zE, x₁]))
  have hi' : g i • x₀ ∈ g i • V i := Set.smul_mem_smul_set hi
  have hj' : g j • x₁ ∈ g j • V j := Set.smul_mem_smul_set hj
  have hi0 : g i • x₀ = x₀ := hsub i hi'
  have hj0 : g j • x₁ = x₀ := hsub j hj'
  by_cases hij : i = j
  · subst j
    have h0 := congrArg ULift.down hi0
    have h1 := congrArg ULift.down hj0
    change zval (g i) + 0 = 0 at h0
    change zval (g i) + 1 = 0 at h1
    omega
  · rw [hi0] at hi'
    rw [hj0] at hj'
    exact Set.disjoint_left.mp (hdis hij) hi' hj'

end OMA.S_mo_139433

open OMA.S_mo_139433 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139433.main) := by
  intro h
  exact znotthin (@h ZG ZX inferInstance inferInstance inferInstance inferInstance
    zAction zContinuous zMinimal zfree zF zfolner zE (isClosed_discrete _) zocap)
