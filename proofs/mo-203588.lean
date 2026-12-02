import OMAStatements.S_mo_203588

open OMA.S_mo_203588
open scoped BigOperators

private lemma feasible_of_convexHull {n : ℕ} (a b : Diagonal n → ℝ)
    (hmem : (a, b) ∈ convexHull ℝ
      ((Finset.univ.image (fun p : Cell n =>
        ((Pi.single (anti p) (1 : ℝ), Pi.single (diag p) (1 : ℝ)) :
          (Diagonal n → ℝ) × (Diagonal n → ℝ))) :
        Finset ((Diagonal n → ℝ) × (Diagonal n → ℝ))) : Set _)) :
    ∃ w, Feasible a b w := by
  classical
  let pt : Cell n → (Diagonal n → ℝ) × (Diagonal n → ℝ) := fun p =>
    (Pi.single (anti p) (1 : ℝ), Pi.single (diag p) (1 : ℝ))
  let S : Finset ((Diagonal n → ℝ) × (Diagonal n → ℝ)) := Finset.univ.image pt
  obtain ⟨R, hR0, hR1, hRc⟩ := Finset.mem_convexHull'.1 hmem
  have hmem_range : ∀ y ∈ S, ∃ p : Cell n, pt p = y := by
    intro y hy
    simpa [S, pt] using Finset.mem_image.mp hy
  choose p₀ hp₀ using fun y (hy : y ∈ S) => hmem_range y hy
  let w : Cell n → ℝ := fun p => ∑ y ∈ S.attach with p₀ y.1 y.2 = p, R y.1
  have hw0 : ∀ p, 0 ≤ w p := fun p =>
    Finset.sum_nonneg fun y _ => hR0 y.1 y.2
  have hw_sum : ∑ p : Cell n, w p = 1 := by
    calc ∑ p : Cell n, w p
        = ∑ y ∈ S.attach, R y.1 := by
            simpa [w] using Finset.sum_fiberwise S.attach (fun y => p₀ y.1 y.2) (fun y => R y.1)
      _ = ∑ y ∈ S, R y := Finset.sum_attach S (fun y => R y)
      _ = 1 := hR1
  have hw_vec : ∑ p : Cell n, w p • pt p = (a, b) := by
    calc ∑ p : Cell n, w p • pt p
        = ∑ p : Cell n, ∑ y ∈ S.attach with p₀ y.1 y.2 = p, R y.1 • pt p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_smul]
      _ = ∑ p : Cell n, ∑ y ∈ S.attach with p₀ y.1 y.2 = p, R y.1 • y.1 := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y hy => ?_
            rw [← (Finset.mem_filter.mp hy).2, hp₀ y.1 y.2]
      _ = ∑ y ∈ S.attach, R y.1 • y.1 := by
            simpa using Finset.sum_fiberwise S.attach (fun y => p₀ y.1 y.2) (fun y => R y.1 • y.1)
      _ = ∑ y ∈ S, R y • y := Finset.sum_attach S (fun y => R y • y)
      _ = (a, b) := hRc
  refine ⟨w, ?_, hw_sum, ?_, ?_⟩
  · intro p
    refine ⟨hw0 p, ?_⟩
    rw [← hw_sum]
    exact Finset.single_le_sum (fun q _ => hw0 q) (Finset.mem_univ p)
  · intro i
    have hfst := congrFun (congrArg Prod.fst hw_vec) i
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      pt, Pi.single_apply, mul_ite, mul_one, mul_zero] at hfst
    simpa [Finset.sum_filter, eq_comm] using hfst
  · intro i
    have hsnd := congrFun (congrArg Prod.snd hw_vec) i
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      pt, Pi.single_apply, mul_ite, mul_one, mul_zero] at hsnd
    simpa [Finset.sum_filter, eq_comm] using hsnd

theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  intro n a b
  by_cases hn : n = 0
  · subst hn
    constructor
    · rintro ⟨w, _, hw_sum, _⟩
      simp at hw_sum
    · intro hdual
      have h0 := hdual 0 0 (-1) (fun p => Fin.elim0 p.1)
      simp at h0
      linarith
  · constructor
    · rintro ⟨w, hw_icc, hw_sum, hw_a, hw_b⟩ u v c hle
      have ha_sum : ∑ i, u i * a i = ∑ p : Cell n, u (anti p) * w p := by
        calc ∑ i, u i * a i
            = ∑ i, u i * (∑ p : Cell n with anti p = i, w p) := by
                refine Finset.sum_congr rfl fun i _ => by rw [hw_a i]
          _ = ∑ i, ∑ p : Cell n with anti p = i, u (anti p) * w p := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [(Finset.mem_filter.mp hp).2]
          _ = ∑ p : Cell n, u (anti p) * w p :=
                Finset.sum_fiberwise Finset.univ anti (fun p => u (anti p) * w p)
      have hb_sum : ∑ i, v i * b i = ∑ p : Cell n, v (diag p) * w p := by
        calc ∑ i, v i * b i
            = ∑ i, v i * (∑ p : Cell n with diag p = i, w p) := by
                refine Finset.sum_congr rfl fun i _ => by rw [hw_b i]
          _ = ∑ i, ∑ p : Cell n with diag p = i, v (diag p) * w p := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [(Finset.mem_filter.mp hp).2]
          _ = ∑ p : Cell n, v (diag p) * w p :=
                Finset.sum_fiberwise Finset.univ diag (fun p => v (diag p) * w p)
      calc (∑ i, u i * a i) + (∑ i, v i * b i)
          = ∑ p : Cell n, (u (anti p) + v (diag p)) * w p := by
              rw [ha_sum, hb_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ ∑ p : Cell n, c * w p := by
              refine Finset.sum_le_sum fun p _ => ?_
              exact mul_le_mul_of_nonneg_right (hle p) (hw_icc p).1
        _ = c := by rw [← Finset.mul_sum, hw_sum, mul_one]
    · intro hdual
      classical
      let E := (Diagonal n → ℝ) × (Diagonal n → ℝ)
      let pt : Cell n → E := fun p =>
        (Pi.single (anti p) (1 : ℝ), Pi.single (diag p) (1 : ℝ))
      let S : Finset E := Finset.univ.image pt
      let K : Set E := convexHull ℝ (S : Set E)
      by_cases hmem : (a, b) ∈ K
      · exact feasible_of_convexHull a b hmem
      · exfalso
        have hcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
        obtain ⟨f, c, hfc, hcfab⟩ := geometric_hahn_banach_closed_point
          (convex_convexHull ℝ (S : Set E)) hcomp.isClosed hmem
        let u : Diagonal n → ℝ := fun i => f (Pi.single i 1, 0)
        let v : Diagonal n → ℝ := fun i => f (0, Pi.single i 1)
        have hf_eval : ∀ x y : Diagonal n → ℝ,
            f (x, y) = (∑ i, u i * x i) + (∑ i, v i * y i) := by
          intro x y
          have hxy : (x, y) = (∑ i : Diagonal n, x i • ((Pi.single i (1 : ℝ), 0) : E)) +
              (∑ i : Diagonal n, y i • ((0, Pi.single i (1 : ℝ)) : E)) := by
            ext i
            · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
            · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hxy]
          rw [map_add, map_sum, map_sum]
          simp only [map_smul, smul_eq_mul, u, v, mul_comm]
        have hle : ∀ p : Cell n, u (anti p) + v (diag p) ≤ c := by
          intro p
          have hpt_mem : pt p ∈ K := subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr (Finset.mem_image_of_mem pt (Finset.mem_univ p)))
          have hfp := (hfc (pt p) hpt_mem).le
          have hfeq : f (pt p) = u (anti p) + v (diag p) := by
            change f (Pi.single (anti p) 1, Pi.single (diag p) 1) = _
            rw [hf_eval]
            simp [Pi.single_apply]
          linarith
        have h_ab := hdual u v c hle
        rw [← hf_eval a b] at h_ab
        linarith
