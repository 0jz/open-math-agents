import OMAStatements.S_mo_473523
import Mathlib

namespace W267_473523

lemma hper {X : Type} (H : X × NNReal → X)
    (hflow : ∀ x s t, H (x, t + s) = H (H (x, s), t))
    (x : X) (s p r : NNReal) (hsp : H (x, s + p) = H (x, s)) (h : s ≤ r) :
    H (x, r + p) = H (x, r) := by
  have e : r + p = (r - s) + (s + p) := by
    rw [← add_assoc, tsub_add_cancel_of_le h]
  rw [e, hflow, hsp, ← hflow, tsub_add_cancel_of_le h]

lemma hiter {X : Type} (H : X × NNReal → X)
    (hflow : ∀ x s t, H (x, t + s) = H (H (x, s), t))
    (x : X) (s p : NNReal) (hsp : H (x, s + p) = H (x, s)) (m : ℕ) (τ : NNReal) (h : s ≤ τ) :
    H (x, τ + m * p) = H (x, τ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : τ + ((m + 1 : ℕ) : NNReal) * p = (τ + m * p) + p := by push_cast; ring
    rw [e, hper H hflow x s p _ hsp (le_trans h le_self_add), ih]

lemma hred {X : Type} (H : X × NNReal → X)
    (hflow : ∀ x s t, H (x, t + s) = H (H (x, s), t))
    (x : X) (s p n : NNReal) (hsp : H (x, s + p) = H (x, s)) (hs : s ≤ n) (hp : 0 < p)
    (hpn : p ≤ n) (r : NNReal) (hr : n ≤ r) :
    ∃ τ : NNReal, n ≤ τ ∧ τ ≤ n + n ∧ H (x, r) = H (x, τ) := by
  set m := ⌊(r - n) / p⌋₊ with hm
  have h1 : (m : NNReal) ≤ (r - n) / p := Nat.floor_le (by positivity)
  have h2 : (r - n) / p < m + 1 := Nat.lt_floor_add_one _
  have h1' : (m : NNReal) * p ≤ r - n := by rwa [le_div_iff₀ hp] at h1
  have h2' : r - n < (m + 1) * p := by rwa [div_lt_iff₀ hp] at h2
  have hA : n + m * p ≤ r := (le_tsub_iff_left hr).1 h1'
  have h3 : r < n + (m + 1) * p := (tsub_lt_iff_left hr).1 h2'
  have hmr : (m : NNReal) * p ≤ r := le_trans le_add_self hA
  refine ⟨r - m * p, ?_, ?_, ?_⟩
  · rw [le_tsub_iff_right hmr]; exact hA
  · rw [tsub_le_iff_right]
    have e : n + (m + 1) * p = n + p + m * p := by ring
    rw [e] at h3
    calc r ≤ n + p + m * p := h3.le
      _ ≤ n + n + m * p := by gcongr
  · conv_lhs => rw [← tsub_add_cancel_of_le hmr]
    apply hiter H hflow x s p hsp
    rw [le_tsub_iff_right hmr]
    calc s + m * p ≤ n + m * p := by gcongr
      _ ≤ r := hA

end W267_473523

open W267_473523 in
theorem OMA.solution : type_of% @OMA.S_mo_473523.main := by
  intro X _ _ _ _ H hH h0 hflow hmix
  by_contra hcon0
  have z0 : ∀ q : NNReal, 0 ≤ q := fun q => by positivity
  have hcon : ∀ x, ∃ s t : NNReal, s ≠ t ∧ H (x, t) = H (x, s) := by
    intro x
    by_contra h
    exact hcon0 ⟨x, fun s t hst he => h ⟨s, t, hst, he⟩⟩
  -- the closed sets
  let C : ℕ → Set (X × (NNReal × NNReal)) := fun n =>
    {q | q.2.1 ≤ n ∧ ((n : NNReal) + 1)⁻¹ ≤ q.2.2 ∧ q.2.2 ≤ n ∧
      H (q.1, q.2.1 + q.2.2) = H (q.1, q.2.1)}
  let F : ℕ → Set X := fun n => Prod.fst '' C n
  have hCc : ∀ n, IsCompact (C n) := by
    intro n
    apply IsCompact.of_isClosed_subset
      (isCompact_univ.prod ((isCompact_Icc (a := (0:NNReal)) (b := n)).prod
        (isCompact_Icc (a := ((n : NNReal) + 1)⁻¹) (b := n))))
    · apply IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      apply IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      apply IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      exact isClosed_eq (hH.comp (by fun_prop)) (hH.comp (by fun_prop))
    · rintro q ⟨h1, h2, h3, -⟩
      exact ⟨Set.mem_univ _, ⟨z0 _, h1⟩, ⟨h2, h3⟩⟩
  have hFc : ∀ n, IsClosed (F n) := fun n => ((hCc n).image continuous_fst).isClosed
  have hcover : ⋃ n, F n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨s, t, hst, heq⟩ := hcon x
    -- WLOG a < b
    obtain ⟨a, b, hab, hab'⟩ : ∃ a b : NNReal, a < b ∧ H (x, b) = H (x, a) := by
      rcases lt_or_gt_of_ne hst with h | h
      · exact ⟨s, t, h, heq⟩
      · exact ⟨t, s, h, heq.symm⟩
    set p := b - a with hp
    have hp0 : 0 < p := tsub_pos_of_lt hab
    obtain ⟨n, hn⟩ := exists_nat_gt (a + p + p⁻¹)
    refine Set.mem_iUnion.2 ⟨n, (x, (a, p)), ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · show a ≤ (n : NNReal)
      calc a ≤ a + p + p⁻¹ := le_trans le_self_add le_self_add
        _ ≤ n := hn.le
    · show ((n : NNReal) + 1)⁻¹ ≤ p
      rw [inv_le_comm₀ (by positivity) hp0]
      exact le_trans (le_trans le_add_self hn.le) le_self_add
    · show p ≤ (n : NNReal)
      calc p ≤ a + p + p⁻¹ := le_trans le_add_self le_self_add
        _ ≤ n := hn.le
    · show H (x, a + p) = H (x, a)
      rw [hp, add_tsub_cancel_of_le hab.le, hab']
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hFc hcover
  set U := interior (F n) with hU
  obtain ⟨x0, hx0⟩ := hn
  obtain ⟨⟨y0, s0, p0⟩, ⟨hs0, hp0l, hp0n, hp0⟩, rfl⟩ := interior_subset hx0
  simp only at hs0 hp0l hp0n hp0 hx0
  have hp0pos : 0 < p0 := lt_of_lt_of_le (by positivity) hp0l
  -- every point of U reduces to times in [n, 2n]
  have hredU : ∀ v ∈ U, ∀ r : NNReal, (n : NNReal) ≤ r →
      ∃ τ : NNReal, (n : NNReal) ≤ τ ∧ τ ≤ n + n ∧ H (v, r) = H (v, τ) := by
    intro v hv r hr
    obtain ⟨⟨v', s, p⟩, ⟨hs, hpl, hpn, hpe⟩, rfl⟩ := interior_subset hv
    exact hred H hflow v' s p n hpe hs (lt_of_lt_of_le (by positivity) hpl) hpn r hr
  -- uniform continuity on X × [0, 2n]
  have hK : IsCompact (Set.univ ×ˢ Set.Icc (0 : NNReal) (n + n) : Set (X × NNReal)) :=
    isCompact_univ.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hH.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  -- the orbit segment is everything
  set Γ := (fun τ : NNReal => H (y0, τ)) '' Set.Icc (n : NNReal) (n + n) with hΓ
  have hΓc : IsClosed Γ :=
    ((isCompact_Icc).image (hH.comp (by fun_prop))).isClosed
  have hall : ∀ z : X, z ∈ Γ := by
    intro z
    rw [← hΓc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := huc (ε / 2) (by positivity)
    obtain ⟨R, hR⟩ := hmix (U ∩ Metric.ball y0 δ) (isOpen_interior.inter Metric.isOpen_ball)
      ⟨y0, hx0, Metric.mem_ball_self hδ⟩ (ε / 2) (by positivity)
    obtain ⟨u, ⟨huU, hub⟩, hzu⟩ := hR (R + n) le_self_add z
    obtain ⟨τ, hτ1, hτ2, hτ⟩ := hredU u huU (R + n) le_add_self
    refine ⟨H (y0, τ), ⟨τ, ⟨hτ1, hτ2⟩, rfl⟩, ?_⟩
    have := hδ' (u, τ) ⟨Set.mem_univ _, z0 _, hτ2⟩ (y0, τ) ⟨Set.mem_univ _, z0 _, hτ2⟩
      (by rw [Prod.dist_eq]; simp only [dist_self]; rw [max_eq_left dist_nonneg]; exact hub)
    rw [hτ] at hzu
    calc dist z (H (y0, τ)) ≤ dist z (H (u, τ)) + dist (H (u, τ)) (H (y0, τ)) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hzu this
      _ = ε := add_halves ε
  -- h_{p0} is the identity
  have hid : ∀ z : X, H (z, p0) = z := by
    intro z
    obtain ⟨τ, ⟨hτ1, -⟩, rfl⟩ := hall z
    rw [← hflow, add_comm]
    exact hper H hflow y0 s0 p0 τ hp0 (le_trans hs0 hτ1)
  have hidk : ∀ (k : ℕ) (z : X), H (z, k * p0) = z := by
    intro k
    induction k with
    | zero => intro z; simp [h0]
    | succ k ih =>
      intro z
      have e : ((k + 1 : ℕ) : NNReal) * p0 = p0 + k * p0 := by push_cast; ring
      rw [e, hflow, ih, hid]
  -- contradiction with nontriviality
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd : 0 < dist x y := dist_pos.2 hxy
  obtain ⟨R, hR⟩ := hmix (Metric.ball x (dist x y / 2)) Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self (by positivity)⟩ (dist x y / 2) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / p0)
  have hkR : R ≤ k * p0 := by
    rw [div_lt_iff₀ hp0pos] at hk; exact hk.le
  obtain ⟨u, hu, hyu⟩ := hR (k * p0) hkR y
  rw [hidk] at hyu
  rw [Metric.mem_ball] at hu
  have := dist_triangle x u y
  rw [dist_comm u y] at this
  have := dist_comm u x
  linarith
