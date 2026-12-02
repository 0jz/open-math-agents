import OMAStatements.S_mo_445946
import Mathlib

namespace OMA.W263

open Function Set Metric

theorem grow1 {X : Type*} [MetricSpace X] (f : X → X) (lam δ₀ : ℝ) (hl : 1 < lam)
    (hexp : ∀ x y : X, dist x y ≤ δ₀ → lam * dist x y ≤ dist (f x) (f y))
    (hball : ∀ x : X, closure (ball (f x) δ₀) ⊆ interior (f '' ball x δ₀))
    (x : X) (s : ℝ) : ball (f x) (min (lam * s) δ₀) ⊆ f '' ball x s := by
  intro y hy
  have hy1 : y ∈ ball (f x) δ₀ := ball_subset_ball (min_le_right _ _) hy
  have hy2 : y ∈ f '' ball x δ₀ := interior_subset (hball x (subset_closure hy1))
  obtain ⟨z, hz, rfl⟩ := hy2
  refine ⟨z, ?_, rfl⟩
  rw [mem_ball] at hz hy ⊢
  have h1 := hexp z x hz.le
  have h2 : dist (f z) (f x) < lam * s := lt_of_lt_of_le hy (min_le_left _ _)
  have h3 : lam * dist z x < lam * s := lt_of_le_of_lt h1 h2
  exact lt_of_mul_lt_mul_left h3 (by linarith)

theorem growN {X : Type*} [MetricSpace X] (f : X → X) (lam δ₀ : ℝ) (hl : 1 < lam) (hδ : 0 < δ₀)
    (hexp : ∀ x y : X, dist x y ≤ δ₀ → lam * dist x y ≤ dist (f x) (f y))
    (hball : ∀ x : X, closure (ball (f x) δ₀) ⊆ interior (f '' ball x δ₀)) :
    ∀ (m : ℕ) (x : X) (s : ℝ), 0 < s →
      ball (f^[m] x) (min (lam ^ m * s) δ₀) ⊆ f^[m] '' ball x s := by
  intro m
  induction m with
  | zero =>
    intro x s hs
    simp only [iterate_zero, id_eq, pow_zero, one_mul, image_id]
    exact ball_subset_ball (min_le_left _ _)
  | succ m ih =>
    intro x s hs
    have hs' : 0 < min (lam * s) δ₀ := lt_min (by have : (0:ℝ) < lam := by linarith
                                                  positivity) hδ
    have hpow : (1:ℝ) ≤ lam ^ m := one_le_pow₀ hl.le
    have hsub : min (lam ^ (m + 1) * s) δ₀ ≤ min (lam ^ m * min (lam * s) δ₀) δ₀ := by
      refine le_min ?_ (min_le_right _ _)
      rcases le_total (lam * s) δ₀ with h | h
      · rw [min_eq_left h, pow_succ, mul_assoc]
        exact min_le_left _ _
      · rw [min_eq_right h]
        calc min (lam ^ (m + 1) * s) δ₀ ≤ δ₀ := min_le_right _ _
          _ = 1 * δ₀ := (one_mul _).symm
          _ ≤ lam ^ m * δ₀ := by
            have : 0 ≤ δ₀ := hδ.le
            exact mul_le_mul_of_nonneg_right hpow this
    rw [iterate_succ_apply]
    refine (ball_subset_ball hsub).trans ((ih (f x) _ hs').trans ?_)
    rw [iterate_succ, image_comp]
    exact image_mono (grow1 f lam δ₀ hl hexp hball x s)

end OMA.W263

open Function Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_445946.main := by
  intro X _ _ f hf ⟨lam, δ₀, hl, hδ, hexp, hball⟩
  have big : ∀ s : ℝ, 0 < s → ∃ M : ℕ, ∀ m, M ≤ m → ∀ x : X,
      ball (f^[m] x) δ₀ ⊆ f^[m] '' ball x s := by
    intro s hs
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (δ₀ / s) hl
    refine ⟨M, fun m hm x => ?_⟩
    have h1 : lam ^ M ≤ lam ^ m := pow_le_pow_right₀ hl.le hm
    have h2 : δ₀ ≤ lam ^ m * s := by
      rw [div_lt_iff₀ hs] at hM
      nlinarith
    have := OMA.W263.growN f lam δ₀ hl hδ hexp hball m x s hs
    rwa [min_eq_right h2] at this
  constructor
  · intro hmix U hU hUne
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨M1, hM1⟩ := big r hr
    have hU1 : ball (f^[M1] x) δ₀ ⊆ f^[M1] '' U :=
      (hM1 M1 le_rfl x).trans (image_mono hrU)
    set x' := f^[M1] x
    obtain ⟨K, hK⟩ := big (δ₀ / 2) (half_pos hδ)
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X))
      (half_pos hδ)
    have hev : ∀ᶠ n in Filter.atTop, ∀ y ∈ t,
        ((f^[n]) '' ball x' (δ₀ / 2) ∩ ball y (δ₀ / 2)).Nonempty := by
      rw [Filter.eventually_all_finite ht]
      intro y _
      obtain ⟨n₀, hn₀⟩ := hmix _ _ isOpen_ball ⟨x', mem_ball_self (half_pos hδ)⟩ isOpen_ball
        ⟨y, mem_ball_self (half_pos hδ)⟩
      exact Filter.eventually_atTop.2 ⟨n₀, hn₀⟩
    obtain ⟨n, hn, hnK⟩ := (hev.and (Filter.eventually_ge_atTop K)).exists
    refine ⟨n + M1, ?_⟩
    apply eq_univ_of_forall
    intro w
    have hw := hcov (mem_univ w)
    simp only [mem_iUnion] at hw
    obtain ⟨y, hy, hwy⟩ := hw
    obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hn y hy
    have hw2 : w ∈ ball (f^[n] z) δ₀ := by
      rw [mem_ball] at hwy hzy ⊢
      calc dist w (f^[n] z) ≤ dist w y + dist y (f^[n] z) := dist_triangle _ _ _
        _ < δ₀ / 2 + δ₀ / 2 := by rw [dist_comm y]; exact add_lt_add hwy hzy
        _ = δ₀ := by ring
    obtain ⟨v, hv, rfl⟩ := hK n hnK z hw2
    have hv' : v ∈ ball x' δ₀ := by
      rw [mem_ball] at hv hz ⊢
      calc dist v x' ≤ dist v z + dist z x' := dist_triangle _ _ _
        _ < δ₀ / 2 + δ₀ / 2 := add_lt_add hv hz
        _ = δ₀ := by ring
    obtain ⟨u, hu, hux⟩ := hU1 hv'
    refine ⟨u, hu, ?_⟩
    rw [iterate_add_apply, hux]
  · intro hex
    have hsurj : Surjective f := by
      by_cases h : ∃ a b : X, a ≠ b
      · obtain ⟨a, b, hab⟩ := h
        obtain ⟨n, hn⟩ := hex ({b}ᶜ) isOpen_compl_singleton ⟨a, hab⟩
        cases n with
        | zero =>
          exfalso
          have : b ∈ (f^[0]) '' ({b}ᶜ) := by rw [hn]; exact mem_univ b
          simp at this
        | succ k =>
          intro y
          have : y ∈ (f^[k + 1]) '' ({b}ᶜ) := by rw [hn]; exact mem_univ y
          obtain ⟨u, -, hu⟩ := this
          rw [iterate_succ_apply'] at hu
          exact ⟨_, hu⟩
      · push Not at h
        intro y
        exact ⟨y, h _ _⟩
    intro U V hU hUne hV hVne
    obtain ⟨n₀, hn₀⟩ := hex U hU hUne
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨w, hw⟩ := (hsurj.iterate k) v
    have : w ∈ (f^[n₀]) '' U := by rw [hn₀]; exact mem_univ w
    obtain ⟨u, hu, rfl⟩ := this
    refine ⟨v, ⟨u, hu, ?_⟩, hv⟩
    rw [add_comm, iterate_add_apply, hw]
