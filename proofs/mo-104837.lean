import OMAStatements.S_mo_104837
import Mathlib

namespace OMA.W244

open Filter Topology

def v (x : OnePoint ℕ) : ℕ := Option.getD (x : Option ℕ) 0

theorem v_coe (n : ℕ) : v (n : OnePoint ℕ) = n := rfl

theorem v_infty : v (OnePoint.infty : OnePoint ℕ) = 0 := rfl

noncomputable def Gr (m y : ℕ) : ℝ := if y ≤ m then (y : ℝ) else 0

theorem Gr_nat (m y : ℕ) : ∃ c : ℕ, Gr m y = c := by
  unfold Gr; split_ifs
  · exact ⟨y, rfl⟩
  · exact ⟨0, by simp⟩

theorem Gr_ne (m y : ℕ) (h : Gr m y ≠ 0) : Gr m y = y ∧ y ≤ m := by
  unfold Gr at h ⊢; split_ifs at h ⊢ with h1
  · exact ⟨rfl, h1⟩
  · exact absurd rfl h

theorem Gr_le (m y : ℕ) (h : y ≤ m) : Gr m y = y := by
  unfold Gr; rw [if_pos h]

noncomputable def F (m : ℕ) (x : OnePoint ℕ) : ℝ := Gr m (v x)

theorem evc (a : ℕ → ℝ) (l : ℝ) (ha : ∀ n, ∃ c : ℕ, a n = c) (h : Tendsto a atTop (𝓝 l)) :
    ∃ N, ∀ n ≥ N, a n = l := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (1/2) (by norm_num)
  refine ⟨N, ?_⟩
  have key : ∀ n ≥ N, a n = a N := by
    intro n hn
    obtain ⟨c, hc⟩ := ha n
    obtain ⟨d, hd⟩ := ha N
    have h1 := hN n hn
    have h2 := hN N le_rfl
    rw [Real.dist_eq] at h1 h2
    have h3 : |(c : ℝ) - d| < 1 := by
      rw [← hc, ← hd]
      rw [abs_lt] at *
      constructor <;> linarith
    have h4 : (c : ℤ) = d := by
      have h5 : |(((c : ℤ) - (d : ℤ) : ℤ) : ℝ)| < 1 := by push_cast; exact h3
      have h6 : |(c : ℤ) - (d : ℤ)| < 1 := by exact_mod_cast h5
      have := Int.abs_lt_one_iff.1 h6
      omega
    rw [hc, hd]
    exact_mod_cast h4
  have hl : l = a N := tendsto_nhds_unique h (tendsto_atTop_of_eventually_const (i₀ := N) key)
  intro n hn
  rw [key n hn, hl]

theorem cont (m : ℕ) : Continuous (F m) := by
  rw [OnePoint.continuous_iff_from_nat]
  refine tendsto_atTop_of_eventually_const (i₀ := m + 1) ?_
  intro i hi
  have h1 : F m (i : OnePoint ℕ) = 0 := by
    unfold F Gr; rw [v_coe, if_neg (by omega)]
  have h2 : F m (OnePoint.infty) = 0 := by
    unfold F Gr; rw [v_infty]; simp
  rw [h1, h2]

theorem dbl (mk : ℕ → ℕ) (y : ℕ → ℕ) (L R : ℕ → ℝ) (δ γ : ℝ)
    (hL : ∀ k, Tendsto (fun n => Gr (mk k) (y n)) atTop (𝓝 (L k))) (hδ : Tendsto L atTop (𝓝 δ))
    (hR : ∀ n, Tendsto (fun k => Gr (mk k) (y n)) atTop (𝓝 (R n))) (hγ : Tendsto R atTop (𝓝 γ)) :
    δ = γ := by
  have eL : ∀ k, ∃ N, ∀ n ≥ N, Gr (mk k) (y n) = L k := fun k =>
    evc _ _ (fun n => Gr_nat _ _) (hL k)
  have eR : ∀ n, ∃ K, ∀ k ≥ K, Gr (mk k) (y n) = R n := fun n =>
    evc _ _ (fun k => Gr_nat _ _) (hR n)
  choose NL hNL using eL
  choose KR hKR using eR
  obtain ⟨K0, hK0⟩ := evc L δ (fun k => by
    obtain ⟨c, hc⟩ := Gr_nat (mk k) (y (NL k))
    exact ⟨c, by rw [← hNL k (NL k) le_rfl, hc]⟩) hδ
  obtain ⟨N0, hN0⟩ := evc R γ (fun n => by
    obtain ⟨c, hc⟩ := Gr_nat (mk (KR n)) (y n)
    exact ⟨c, by rw [← hKR n (KR n) le_rfl, hc]⟩) hγ
  by_cases hg : γ = 0
  · by_contra hne
    have hd : δ ≠ 0 := fun h0 => hne (by rw [h0, hg])
    -- for k ≥ K0 and n ≥ NL k : y n = δ and y n ≤ mk k
    have A : ∀ k ≥ K0, ∀ n ≥ NL k, (y n : ℝ) = δ ∧ y n ≤ mk k := by
      intro k hk n hn
      have h1 : Gr (mk k) (y n) = δ := by rw [hNL k n hn, hK0 k hk]
      have h2 := Gr_ne (mk k) (y n) (by rw [h1]; exact hd)
      exact ⟨by rw [← h2.1, h1], h2.2⟩
    set n := max N0 (NL K0) with hn
    have hy : (y n : ℝ) = δ := (A K0 le_rfl n (le_max_right _ _)).1
    set k := max (KR n) K0 with hk
    have h3 : Gr (mk k) (y n) = γ := by
      rw [hKR n k (le_max_left _ _), hN0 n (le_max_left _ _)]
    set n' := NL k with hn'
    have h4 := A k (le_max_right _ _) n' le_rfl
    have h5 : y n = y n' := by
      have : (y n : ℝ) = (y n' : ℝ) := by rw [hy, h4.1]
      exact_mod_cast this
    have h6 : Gr (mk k) (y n) = y n := Gr_le _ _ (by rw [h5]; exact h4.2)
    exact hne (by rw [← hy, ← h6, h3])
  · have B : ∀ n ≥ N0, ∀ k ≥ KR n, (y n : ℝ) = γ ∧ y n ≤ mk k := by
      intro n hn k hk
      have h1 : Gr (mk k) (y n) = γ := by rw [hKR n k hk, hN0 n hn]
      have h2 := Gr_ne (mk k) (y n) (by rw [h1]; exact hg)
      exact ⟨by rw [← h2.1, h1], h2.2⟩
    set k := max K0 (KR N0) with hk
    have hy : (y N0 : ℝ) = γ := (B N0 le_rfl k (le_max_right _ _)).1
    set n := max (NL k) N0 with hn
    have h3 : Gr (mk k) (y n) = δ := by
      rw [hNL k n (le_max_left _ _), hK0 k (le_max_left _ _)]
    set k' := KR n with hk'
    have h4 := B n (le_max_right _ _) k' le_rfl
    have h5 : y n = y N0 := by
      have : (y n : ℝ) = (y N0 : ℝ) := by rw [hy, h4.1]
      exact_mod_cast this
    have h7 := B N0 le_rfl k (le_max_right _ _)
    have h6 : Gr (mk k) (y n) = y n := Gr_le _ _ (by rw [h5]; exact h7.2)
    rw [← h3, h6, h4.1]

end OMA.W244

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104837.main) := by
  intro h
  have key := h ℝ (OnePoint ℕ) Set.univ (Set.range OMA.W244.F) dense_univ
    ⟨OMA.W244.F 0, 0, rfl⟩
    (by rintro _ ⟨m, rfl⟩; exact OMA.W244.cont m)
    (by
      intro x
      refine ⟨(OMA.W244.v x : ℝ), ?_⟩
      rintro _ ⟨m, rfl⟩
      unfold OMA.W244.F OMA.W244.Gr
      split_ifs <;> simp)
    (by
      intro f x hf _ L R δ γ hL hδ hR hγ
      choose mk hmk using hf
      refine OMA.W244.dbl mk (fun n => OMA.W244.v (x n)) L R δ γ ?_ hδ ?_ hγ
      · intro k
        have := hL k
        rw [← hmk k] at this
        exact this
      · intro n
        have h2 : (fun m => f m (x n)) = fun k => OMA.W244.Gr (mk k) (OMA.W244.v (x n)) := by
          funext k; rw [← hmk k]; rfl
        rw [← h2]; exact hR n)
    (fun x => (OMA.W244.v x : ℝ))
    (mem_closure_of_tendsto (f := OMA.W244.F) (b := atTop)
      (tendsto_pi_nhds.2 fun x => tendsto_atTop_of_eventually_const (i₀ := OMA.W244.v x)
        (by intro m hm; exact OMA.W244.Gr_le _ _ hm))
      (Eventually.of_forall fun m => ⟨m, rfl⟩))
  obtain ⟨C, hC⟩ := key
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have := hC (n : OnePoint ℕ)
  rw [OMA.W244.v_coe, Real.norm_natCast] at this
  linarith
