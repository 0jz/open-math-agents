import OMAStatements.S_mo_109645
import Mathlib

namespace OMA.W264
open OMA.S_mo_109645

def z : Direct := (Multiplicative.ofAdd (1 : ZMod 3), 1)
def c : Twisted := ⟨Multiplicative.ofAdd (1 : ZMod 3), 1⟩
def c' : Twisted := ⟨Multiplicative.ofAdd (2 : ZMod 3), 1⟩
def t : Twisted := ⟨1, Multiplicative.ofAdd (1:ℤ)⟩

theorem inv1 : inversion (Multiplicative.ofAdd (1 : ZMod 3)) = Multiplicative.ofAdd (2 : ZMod 3) := by
  decide
theorem inv2 : inversion (Multiplicative.ofAdd (2 : ZMod 3)) = Multiplicative.ofAdd (1 : ZMod 3) := by
  decide
theorem tw1 : twist (Multiplicative.ofAdd (1:ℤ)) = inversion := by
  change inversion ^ (1:ℤ) = inversion
  exact zpow_one _

theorem tc : t * c = c' * t := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    change (1 : C3) * twist (Multiplicative.ofAdd (1:ℤ)) (Multiplicative.ofAdd (1 : ZMod 3)) =
      Multiplicative.ofAdd (2 : ZMod 3) * twist 1 1
    rw [tw1, inv1, one_mul, map_one twist]; rfl
  · rfl
theorem tc' : t * c' = c * t := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    change (1 : C3) * twist (Multiplicative.ofAdd (1:ℤ)) (Multiplicative.ofAdd (2 : ZMod 3)) =
      Multiplicative.ofAdd (1 : ZMod 3) * twist 1 1
    rw [tw1, inv2, one_mul, map_one twist]; rfl
  · rfl
theorem cne : c ≠ c' := by
  intro h
  have := congrArg SemidirectProduct.left h
  revert this
  change ¬ (Multiplicative.ofAdd (1 : ZMod 3) = Multiplicative.ofAdd (2 : ZMod 3))
  decide
theorem zne : z ≠ 1 := by
  intro h
  have := congrArg Prod.fst h
  revert this
  change ¬ (Multiplicative.ofAdd (1 : ZMod 3) = 1)
  decide
theorem c3cases : ∀ x : C3, x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 3) ∨
    x = Multiplicative.ofAdd (2 : ZMod 3) := by
  decide

theorem nope : ¬ Nonempty (SmoothBibundle directQuotient twistedQuotient) := by
  rintro ⟨B⟩
  letI := B.topology
  letI := B.charted
  letI := B.action
  haveI := B.hausdorff
  have hs : ∀ (g g' : Direct) (h h' : Twisted) (p : B.P),
      (g,h) • ((g',h') • p) = (g*g', h*h') • p := by
    intro g g' h h' p; rw [← mul_smul]; rfl
  have hcont : ∀ gh : Direct × Twisted, Continuous (fun p : B.P => gh • p) :=
    fun gh => (B.smooth_action gh).continuous
  let S : Twisted → Set B.P := fun h => {p | ((1:Direct), h) • p = (z, (1:Twisted)) • p}
  have hclosed : ∀ h, IsClosed (S h) := fun h => isClosed_eq (hcont _) (hcont _)
  have hsat : ∀ h p q, B.b p = B.b q → p ∈ S h → q ∈ S h := by
    intro h p q hb hp
    obtain ⟨g, hg, -⟩ := B.left_principal p q hb
    have hp' : ((1:Direct), h) • p = (z, (1:Twisted)) • p := hp
    change ((1:Direct), h) • q = (z, (1:Twisted)) • q
    rw [← hg]
    simp only [hs, mul_one, one_mul]
    rw [mul_comm z g]
    calc ((g, h) : Direct × Twisted) • p
        = (g, (1:Twisted)) • (((1:Direct), h) • p) := by simp only [hs, mul_one, one_mul]
      _ = (g, (1:Twisted)) • ((z, (1:Twisted)) • p) := by rw [hp']
      _ = (g * z, (1:Twisted)) • p := by simp only [hs, mul_one]
  have hmove : ∀ h h' k p, k * h = h' * k → p ∈ S h → ((1:Direct), k) • p ∈ S h' := by
    intro h h' k p hkh hp
    have hp' : ((1:Direct), h) • p = (z, (1:Twisted)) • p := hp
    change ((1:Direct), h') • (((1:Direct), k) • p) = (z, (1:Twisted)) • (((1:Direct), k) • p)
    simp only [hs, mul_one, one_mul]
    rw [← hkh]
    calc (((1:Direct), k * h) : Direct × Twisted) • p
        = ((1:Direct), k) • (((1:Direct), h) • p) := by simp only [hs, mul_one]
      _ = ((1:Direct), k) • ((z, (1:Twisted)) • p) := by rw [hp']
      _ = (z, k) • p := by simp only [hs, mul_one, one_mul]
  have ha : ∀ p, B.a p = B.a ((z, (1:Twisted)) • p) := by
    intro p
    rw [B.a_eq]
    simp [directQuotient, z]
  have hdisj : ∀ h h' p, p ∈ S h → p ∈ S h' → h = h' := by
    intro h h' p hp hp'
    obtain ⟨h0, -, huniq⟩ := B.right_principal p ((z, (1:Twisted)) • p) (ha p)
    exact (huniq h hp).trans (huniq h' hp').symm
  have hcover : ∀ p, p ∈ S c ∨ p ∈ S c' := by
    intro p
    obtain ⟨h, hh, -⟩ := B.right_principal p ((z, (1:Twisted)) • p) (ha p)
    have hb := congrArg B.b hh
    rw [B.b_eq, B.b_eq] at hb
    have hr : h.right = 1 := by
      have h1 : (((twistedQuotient h).toAdd : ℤ) : ℝ) = (((twistedQuotient (1:Twisted)).toAdd : ℤ) : ℝ) := by
        linarith
      rw [map_one] at h1
      have h2 : (twistedQuotient h).toAdd = 0 := by exact_mod_cast h1
      exact h2
    rcases c3cases h.left with hl | hl | hl
    · exfalso
      have h1 : h = 1 := SemidirectProduct.ext hl hr
      rw [h1] at hh
      obtain ⟨g0, -, hu⟩ := B.left_principal p p rfl
      have e1 := hu z (hh.symm.trans (one_smul (Direct × Twisted) p))
      have e2 := hu 1 (one_smul (Direct × Twisted) p)
      exact zne (e1.trans e2.symm)
    · left
      have h1 : h = c := SemidirectProduct.ext hl hr
      rw [h1] at hh; exact hh
    · right
      have h1 : h = c' := SemidirectProduct.ext hl hr
      rw [h1] at hh; exact hh
  have hopen : IsOpen (S c) := by
    have : S c = (S c')ᶜ := by
      ext p
      constructor
      · intro hp hp'
        exact cne (hdisj _ _ p hp hp')
      · intro hp
        exact (hcover p).resolve_right hp
    rw [this]; exact (hclosed c').isOpen_compl
  have hopen' : IsOpen (S c') := by
    have : S c' = (S c)ᶜ := by
      ext p
      constructor
      · intro hp hp'
        exact cne (hdisj _ _ p hp' hp)
      · intro hp
        exact (hcover p).resolve_left hp
    rw [this]; exact (hclosed c).isOpen_compl
  have hbo : IsOpenMap B.b := B.b_local.isOpenMap
  obtain ⟨p0, -⟩ := B.a_surjective 0
  have hne : (S c).Nonempty ∧ (S c').Nonempty := by
    rcases hcover p0 with h0 | h0
    · exact ⟨⟨p0, h0⟩, ⟨_, hmove c c' t p0 tc h0⟩⟩
    · exact ⟨⟨_, hmove c' c t p0 tc' h0⟩, ⟨p0, h0⟩⟩
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := hne
  obtain ⟨x, -, hxU, hxV⟩ := isPreconnected_univ (B.b '' S c) (B.b '' S c')
    (hbo _ hopen) (hbo _ hopen')
    (by
      intro y _
      obtain ⟨q, rfl⟩ := B.b_surjective y
      rcases hcover q with h | h
      · exact Or.inl ⟨q, h, rfl⟩
      · exact Or.inr ⟨q, h, rfl⟩)
    ⟨B.b p1, trivial, ⟨p1, hp1, rfl⟩⟩ ⟨B.b p2, trivial, ⟨p2, hp2, rfl⟩⟩
  obtain ⟨q1, hq1, e1⟩ := hxU
  obtain ⟨q2, hq2, e2⟩ := hxV
  have := hsat c q1 q2 (e1.trans e2.symm) hq1
  exact cne (hdisj _ _ q2 this hq2)

end OMA.W264

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109645.main) := OMA.W264.nope
