import OMAStatements.S_arxiv_2211_00438
import Mathlib

open OMA.S_arxiv_2211_00438

theorem OMA.aux_C_2211 {G Q D : Type} [Group G] [Group Q] [Fintype Q] [AddCommGroup D]
    [DistribMulAction G D] (π : G →* Q) (φ Ψ : D →+ D) (h1 : ∀ x, Ψ (φ x) = x)
    (h2 : ∀ g x, π g ≠ 1 → Ψ (g • φ x) = 0) (γ : Q → G) (y : Q → D) (q₀ : Q)
    (hq₀ : γ q₀ = 1) (hne : ∀ q, q ≠ q₀ → π (γ q) ≠ 1) :
    Ψ (∑ q, γ q • φ (y q)) = y q₀ := by
  rw [map_sum, Finset.sum_eq_single q₀]
  · rw [hq₀, one_smul, h1]
  · intro q _ hq
    exact h2 _ _ (hne q hq)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  classical
  intro G Q D _ _ _ _ _ π φG φ hker hφ hne huniq
  obtain ⟨r₀⟩ := hne
  obtain ⟨hr₀π, hr₀1⟩ := r₀.property
  have hex : ∀ x : D, ∃ c : Q → D, (∑ q, r₀.val q • φ (c q)) = x :=
    fun x => (huniq r₀ x).exists
  choose c hc using hex
  have hu : ∀ (x : D) (y : Q → D), (∑ q, r₀.val q • φ (y q)) = x → y = c x :=
    fun x y hy => (huniq r₀ x).unique hy (hc x)
  have P0 : ∀ y : Q → D, c (∑ q, r₀.val q • φ (y q)) = y := fun y => (hu _ y rfl).symm
  have hB : ∀ (q : Q) (z : D), c (r₀.val q • φ z) = Pi.single q z := by
    intro q z
    have e : (∑ q', r₀.val q' • φ ((Pi.single q z : Q → D) q')) = r₀.val q • φ z := by
      rw [Finset.sum_eq_single q]
      · rw [Pi.single_eq_same]
      · intro q' _ hq'
        rw [Pi.single_eq_of_ne hq', map_zero, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← e]
    exact P0 _
  have hcadd : ∀ x y, c (x + y) = c x + c y := by
    intro x y
    refine (hu _ _ ?_).symm
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, hc]
  let ψ : D →+ D := AddMonoidHom.mk' (fun x => c x 1) (fun x y => by
    show c (x + y) 1 = c x 1 + c y 1
    rw [hcadd]
    rfl)
  have hψ : ∀ x, ψ x = c x 1 := fun x => rfl
  have hψ1 : ∀ x, ψ (φ x) = x := by
    intro x
    have h := hB 1 x
    rw [hr₀1, one_smul] at h
    rw [hψ, h, Pi.single_eq_same]
  have hA : ∀ g x, ∃ z, g • φ x = r₀.val (π g) • φ z := by
    intro g x
    have hπ : π ((r₀.val (π g))⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hr₀π, inv_mul_cancel]
    obtain ⟨h', hh'⟩ := hker _ hπ
    refine ⟨h' • x, ?_⟩
    rw [hφ, hh', smul_smul, mul_inv_cancel_left]
  have hψ2 : ∀ g x, π g ≠ 1 → ψ (g • φ x) = 0 := by
    intro g x hg
    obtain ⟨z, hz⟩ := hA g x
    rw [hψ, hz, hB, Pi.single_eq_of_ne (Ne.symm hg)]
  refine ⟨ψ, ⟨hψ1, hψ2, ?_, ?_⟩, ?_⟩
  · intro r x
    obtain ⟨d, rfl, -⟩ := huniq r x
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : ψ ((r.val q)⁻¹ • ∑ q', r.val q' • φ (d q')) = d q := by
      rw [Finset.smul_sum]
      simp only [smul_smul]
      refine OMA.aux_C_2211 π φ ψ hψ1 hψ2 (fun q' => (r.val q)⁻¹ * r.val q') d q
        (inv_mul_cancel _) ?_
      intro q' hq'
      show π ((r.val q)⁻¹ * r.val q') ≠ 1
      rw [map_mul, map_inv, r.property.1, r.property.1]
      intro h
      exact hq' (inv_mul_eq_one.1 h).symm
    rw [hq]
  · intro aG a haπ hasm haφ x
    have hx := hc x
    have key : ψ (a x) = a (c x 1) := by
      conv_lhs => rw [← hx]
      rw [map_sum]
      simp only [hasm, haφ]
      refine OMA.aux_C_2211 π φ ψ hψ1 hψ2 (fun q => aG (r₀.val q)) (fun q => a (c x q)) 1 ?_ ?_
      · show aG (r₀.val 1) = 1
        rw [hr₀1, map_one]
      · intro q hq h
        have h' : π (aG (r₀.val q)) = 1 := h
        rw [haπ, hr₀π] at h'
        exact hq h'
    rw [key, hψ]
  · rintro ψ' ⟨h1, h2, -, -⟩
    ext x
    have hx := hc x
    have e1 : ψ' (∑ q, r₀.val q • φ (c x q)) = c x 1 :=
      OMA.aux_C_2211 π φ ψ' h1 h2 r₀.val (c x) 1 hr₀1 (fun q hq => by rw [hr₀π]; exact hq)
    rw [hx] at e1
    rw [e1, hψ]
