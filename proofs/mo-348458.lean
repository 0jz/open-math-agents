import OMAStatements.S_mo_348458
import Mathlib

open OMA.S_mo_348458 OMA.S_mo_348458.LexTriangle OMA.S_mo_348458.LexSharp

namespace OMA.Aux348458

lemma ext3 (x y : Point) (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

-- Barycentric description of the triangle.
lemma mem_P {t u : ℝ} {z : Point} (hz : z ∈ P t u) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      z 0 = a * t + c * u ∧ z 1 = b * t + c * u ∧ z 2 = c * (1 - 2 * u) := by
  unfold P at hz
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin] at hz
  obtain ⟨x, hx, y, hy, hz⟩ := hz
  rw [Set.mem_singleton_iff] at hx
  subst hx
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hy
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  refine ⟨p, q * r, q * s, hp, mul_nonneg hq hr, mul_nonneg hq hs, ?_, ?_, ?_, ?_⟩
  · have : q * r + q * s = q := by rw [← mul_add, hrs, mul_one]
    linarith
  · simp [A, B, D]
    ring
  · simp [A, B, D]
    ring
  · simp [A, B, D]
    ring

lemma A_mem (t u : ℝ) : A t ∈ P t u := subset_convexHull ℝ _ (by simp)

lemma B_mem (t u : ℝ) : B t ∈ P t u := subset_convexHull ℝ _ (by simp)

lemma D_mem (t u : ℝ) : D u ∈ P t u := subset_convexHull ℝ _ (by simp)

lemma P_nonneg {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) {z : Point}
    (hz : z ∈ P t u) : ∀ i, 0 ≤ z i := by
  obtain ⟨a, b, c, ha, hb, hc, habc, h0, h1, h2⟩ := mem_P hz
  have e1 := mul_nonneg ha ht
  have e2 := mul_nonneg hb ht
  have e3 := mul_nonneg hc hu
  have e4 : 0 ≤ c * (1 - 2 * u) := mul_nonneg hc (by linarith)
  intro i
  fin_cases i
  · show 0 ≤ z 0
    rw [h0]; linarith
  · show 0 ≤ z 1
    rw [h1]; linarith
  · show 0 ≤ z 2
    rw [h2]; exact e4

lemma P_eq_B {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {z : Point} (hz : z ∈ P t u)
    (h : z 0 ≤ 0) : z = B t := by
  obtain ⟨a, b, c, ha, hb, hc, habc, h0, h1, h2⟩ := mem_P hz
  have e1 := mul_nonneg ha ht.le
  have e3 := mul_nonneg hc hu.le
  have ha0 : a = 0 := by
    have : a * t = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hc0 : c = 0 := by
    have : c * u = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hb1 : b = 1 := by linarith
  apply ext3
  · rw [h0, ha0, hc0]; simp [B]
  · rw [h1, hb1, hc0]; simp [B]
  · rw [h2, hc0]; simp [B]

lemma P_eq_A {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {z : Point} (hz : z ∈ P t u)
    (h : z 1 ≤ 0) : z = A t := by
  obtain ⟨a, b, c, ha, hb, hc, habc, h0, h1, h2⟩ := mem_P hz
  have e1 := mul_nonneg hb ht.le
  have e3 := mul_nonneg hc hu.le
  have hb0 : b = 0 := by
    have : b * t = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hc0 : c = 0 := by
    have : c * u = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have ha1 : a = 1 := by linarith
  apply ext3
  · rw [h0, ha1, hc0]; simp [A]
  · rw [h1, hb0, hc0]; simp [A]
  · rw [h2, hc0]; simp [A]

lemma perm_cases (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∨ (σ 0 = 2 ∧ σ 1 = 0)) ∨ (σ 0 = 1 ∨ (σ 0 = 2 ∧ σ 1 = 1)) := by
  have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  generalize σ 0 = p at hne ⊢
  generalize σ 1 = q at hne ⊢
  revert p q
  decide

lemma B_zero (t : ℝ) : ∀ m : Fin 3, m ≠ 1 → B t m = 0 := by
  intro m hm
  fin_cases m
  · simp [B]
  · exact absurd rfl hm
  · simp [B]

lemma A_zero (t : ℝ) : ∀ m : Fin 3, m ≠ 0 → A t m = 0 := by
  intro m hm
  fin_cases m
  · exact absurd rfl hm
  · simp [A]
  · simp [A]

lemma lex_eq_B {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu2 : u < 1 / 2)
    {σ : Equiv.Perm (Fin 3)} {x : Point}
    (hx : OrderedMin (P t u) σ x) (h : σ 0 = 0 ∨ (σ 0 = 2 ∧ σ 1 = 0)) : x = B t := by
  have nlt : ∀ j : Fin 3, ¬ j < 0 := by decide
  have hvac : ∀ z : Point, ∀ j < (0 : Fin 3), z (σ j) = x (σ j) :=
    fun z j hj => absurd hj (nlt j)
  rcases h with h | ⟨h, h'⟩
  · have h0 := hx.2 0 (B t) (B_mem t u) (hvac _)
    rw [h] at h0
    exact P_eq_B ht hu hx.1 (by simpa [B] using h0)
  · have h0 := hx.2 0 (A t) (A_mem t u) (hvac _)
    rw [h] at h0
    have hx2 : x 2 = 0 :=
      le_antisymm (by simpa [A] using h0) (P_nonneg ht.le hu.le hu2.le hx.1 2)
    have key : ∀ j : Fin 3, j < 1 → j = 0 := by decide
    have h1 := hx.2 1 (B t) (B_mem t u) (fun j hj => by
      rw [key j hj, h, hx2]; simp [B])
    rw [h'] at h1
    exact P_eq_B ht hu hx.1 (by simpa [B] using h1)

lemma lex_eq_A {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu2 : u < 1 / 2)
    {σ : Equiv.Perm (Fin 3)} {x : Point}
    (hx : OrderedMin (P t u) σ x) (h : σ 0 = 1 ∨ (σ 0 = 2 ∧ σ 1 = 1)) : x = A t := by
  have nlt : ∀ j : Fin 3, ¬ j < 0 := by decide
  have hvac : ∀ z : Point, ∀ j < (0 : Fin 3), z (σ j) = x (σ j) :=
    fun z j hj => absurd hj (nlt j)
  rcases h with h | ⟨h, h'⟩
  · have h0 := hx.2 0 (A t) (A_mem t u) (hvac _)
    rw [h] at h0
    exact P_eq_A ht hu hx.1 (by simpa [A] using h0)
  · have h0 := hx.2 0 (A t) (A_mem t u) (hvac _)
    rw [h] at h0
    have hx2 : x 2 = 0 :=
      le_antisymm (by simpa [A] using h0) (P_nonneg ht.le hu.le hu2.le hx.1 2)
    have key : ∀ j : Fin 3, j < 1 → j = 0 := by decide
    have h1 := hx.2 1 (A t) (A_mem t u) (fun j hj => by
      rw [key j hj, h, hx2]; simp [A])
    rw [h'] at h1
    exact P_eq_A ht hu hx.1 (by simpa [A] using h1)

lemma lex_B {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu2 : u < 1 / 2)
    {σ : Equiv.Perm (Fin 3)} (h : σ 0 = 0 ∨ (σ 0 = 2 ∧ σ 1 = 0)) :
    OrderedMin (P t u) σ (B t) := by
  refine ⟨B_mem t u, fun i z hz hj => ?_⟩
  by_cases hi : σ i = 1
  · have hz0 : z 0 = B t 0 := by
      rcases h with h | ⟨h, h'⟩
      · have hi0 : i ≠ 0 := by
          rintro rfl
          rw [h] at hi
          exact absurd hi (by decide)
        have hpos : ∀ i : Fin 3, i ≠ 0 → 0 < i := by decide
        have := hj 0 (hpos i hi0)
        rwa [h] at this
      · have hi0 : i ≠ 0 := by
          rintro rfl
          rw [h] at hi
          exact absurd hi (by decide)
        have hi1 : i ≠ 1 := by
          rintro rfl
          rw [h'] at hi
          exact absurd hi (by decide)
        have hpos : ∀ i : Fin 3, i ≠ 0 → i ≠ 1 → 1 < i := by decide
        have := hj 1 (hpos i hi0 hi1)
        rwa [h'] at this
    have hzB : z = B t := P_eq_B ht hu hz (by rw [hz0]; simp [B])
    rw [hzB]
  · rw [B_zero t _ hi]
    exact P_nonneg ht.le hu.le hu2.le hz _

lemma lex_A {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu2 : u < 1 / 2)
    {σ : Equiv.Perm (Fin 3)} (h : σ 0 = 1 ∨ (σ 0 = 2 ∧ σ 1 = 1)) :
    OrderedMin (P t u) σ (A t) := by
  refine ⟨A_mem t u, fun i z hz hj => ?_⟩
  by_cases hi : σ i = 0
  · have hz1 : z 1 = A t 1 := by
      rcases h with h | ⟨h, h'⟩
      · have hi0 : i ≠ 0 := by
          rintro rfl
          rw [h] at hi
          exact absurd hi (by decide)
        have hpos : ∀ i : Fin 3, i ≠ 0 → 0 < i := by decide
        have := hj 0 (hpos i hi0)
        rwa [h] at this
      · have hi0 : i ≠ 0 := by
          rintro rfl
          rw [h] at hi
          exact absurd hi (by decide)
        have hi1 : i ≠ 1 := by
          rintro rfl
          rw [h'] at hi
          exact absurd hi (by decide)
        have hpos : ∀ i : Fin 3, i ≠ 0 → i ≠ 1 → 1 < i := by decide
        have := hj 1 (hpos i hi0 hi1)
        rwa [h'] at this
    have hzA : z = A t := P_eq_A ht hu hz (by rw [hz1]; simp [A])
    rw [hzA]
  · rw [A_zero t _ hi]
    exact P_nonneg ht.le hu.le hu2.le hz _

end OMA.Aux348458

open OMA.Aux348458

theorem OMA.solution : type_of% @OMA.S_mo_348458.main := by
  constructor
  · intro n S c b K t hb hbK ht hS hc H σ hK hcK x hx z hz
    have hK0 : 0 < K := lt_of_lt_of_le hb hbK
    have ht0 : 0 ≤ t := le_trans zero_le_one ht
    have hxk : x (σ 0) ≤ z (σ 0) :=
      hx.2 0 z hz (fun j hj => absurd hj (Fin.not_lt_zero j))
    have hsum := H σ x hx z hz
    have hx0 := hS x hx.1
    have hz0 := hS z hz
    have e1 : c (σ 0) * x (σ 0) + ∑ i ∈ Finset.univ.erase (σ 0), c i * x i = ∑ i, c i * x i :=
      Finset.add_sum_erase Finset.univ (fun i => c i * x i) (Finset.mem_univ (σ 0))
    have e2 : c (σ 0) * z (σ 0) + ∑ i ∈ Finset.univ.erase (σ 0), c i * z i = ∑ i, c i * z i :=
      Finset.add_sum_erase Finset.univ (fun i => c i * z i) (Finset.mem_univ (σ 0))
    have e3 : x (σ 0) + ∑ i ∈ Finset.univ.erase (σ 0), x i = ∑ i, x i :=
      Finset.add_sum_erase Finset.univ x (Finset.mem_univ (σ 0))
    have e4 : z (σ 0) + ∑ i ∈ Finset.univ.erase (σ 0), z i = ∑ i, z i :=
      Finset.add_sum_erase Finset.univ z (Finset.mem_univ (σ 0))
    have hCX : ∑ i ∈ Finset.univ.erase (σ 0), c i * x i
        ≤ K * ∑ i ∈ Finset.univ.erase (σ 0), x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hcK i (Finset.ne_of_mem_erase hi)) (hx0 i)
    have hCZ : b * ∑ i ∈ Finset.univ.erase (σ 0), z i
        ≤ ∑ i ∈ Finset.univ.erase (σ 0), c i * z i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hc i) (hz0 i)
    rw [← e1, ← e2]
    rw [← e3, ← e4] at hsum
    have hxk0 := hx0 (σ 0)
    have hzk0 := hz0 (σ 0)
    generalize (∑ i ∈ Finset.univ.erase (σ 0), c i * x i) = CX at *
    generalize (∑ i ∈ Finset.univ.erase (σ 0), c i * z i) = CZ at *
    generalize (∑ i ∈ Finset.univ.erase (σ 0), x i) = X at *
    generalize (∑ i ∈ Finset.univ.erase (σ 0), z i) = Z at *
    generalize c (σ 0) = ck at *
    generalize x (σ 0) = xk at *
    generalize z (σ 0) = zk at *
    have hKtK : K ≤ t * K := le_mul_of_one_le_left hK0.le ht
    have h1 : b * CX ≤ b * (K * X) := mul_le_mul_of_nonneg_left hCX hb.le
    have h2 : b * K * (xk + X) ≤ b * K * (t * (zk + Z)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hb.le hK0.le)
    have h3 : t * K * (b * Z) ≤ t * K * CZ :=
      mul_le_mul_of_nonneg_left hCZ (mul_nonneg ht0 hK0.le)
    have h4 : b * (ck - K) * xk ≤ b * (ck - K) * zk :=
      mul_le_mul_of_nonneg_left hxk (mul_nonneg hb.le (sub_nonneg.2 hK))
    have h5 : b * ((ck - K) * zk) ≤ (t * K) * ((ck - b) * zk) :=
      mul_le_mul (le_trans hbK hKtK)
        (mul_le_mul_of_nonneg_right (by linarith) hzk0)
        (mul_nonneg (sub_nonneg.2 hK) hzk0) (mul_nonneg ht0 hK0.le)
    linarith
  · intro b K M t C hb hbK hKM ht hC hCb
    have hK0 : 0 < K := lt_of_lt_of_le hb hbK
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    obtain ⟨u, hu0, hu2, hCu⟩ :
        ∃ u : ℝ, 0 < u ∧ u < 1 / 2 ∧ C * (b + (M + K - 2 * b) * u) < t * K := by
      obtain ⟨δ, hδdef⟩ : ∃ δ, δ = t * K - C * b := ⟨_, rfl⟩
      obtain ⟨E, hEdef⟩ : ∃ E, E = C * (M + K - 2 * b) := ⟨_, rfl⟩
      have hδ : 0 < δ := by rw [hδdef]; linarith
      have hE : 0 ≤ E := by rw [hEdef]; exact mul_nonneg hC (by linarith)
      have hd : 0 < 2 * (δ + E + 1) := by linarith
      refine ⟨δ / (2 * (δ + E + 1)), div_pos hδ hd, ?_, ?_⟩
      · rw [div_lt_iff₀ hd]; linarith
      · have h1 : E / (2 * (δ + E + 1)) < 1 := by rw [div_lt_one hd]; linarith
        have h2 := mul_lt_mul_of_pos_left h1 hδ
        have h3 : C * (b + (M + K - 2 * b) * (δ / (2 * (δ + E + 1))))
            = C * b + δ * (E / (2 * (δ + E + 1))) := by rw [hEdef]; ring
        rw [h3]; linarith
    have hu2' : 0 < 1 - 2 * u := by linarith
    have hcostD : cost (weights b K M) (D u) = b + (M + K - 2 * b) * u := by
      simp [cost, weights, D, Fin.sum_univ_three] <;> ring
    refine ⟨u, hu0, hu2, ?_, D_mem t u, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx i
      exact P_nonneg ht0.le hu0.le hu2.le hx i
    · simp [D, Fin.sum_univ_three] <;> ring
    · intro z hz
      obtain ⟨a, b', c, ha, hb', hc, habc, h0, h1, h2⟩ := mem_P hz
      rw [Fin.sum_univ_three, h0, h1, h2]
      nlinarith [mul_nonneg (add_nonneg ha hb') (sub_nonneg.2 ht)]
    · rw [hcostD]
      nlinarith [mul_pos (lt_of_lt_of_le hK0 hKM) hu0, mul_pos hK0 hu0, mul_pos hb hu2']
    · intro σ
      rcases perm_cases σ with h | h
      · exact ExistsUnique.intro (B t) (lex_B ht0 hu0 hu2 h)
          (fun y hy => lex_eq_B ht0 hu0 hu2 hy h)
      · exact ExistsUnique.intro (A t) (lex_A ht0 hu0 hu2 h)
          (fun y hy => lex_eq_A ht0 hu0 hu2 hy h)
    · intro σ x hx
      rcases perm_cases σ with h | h
      · have hxB := lex_eq_B ht0 hu0 hu2 hx h
        subst hxB
        have hc : cost (weights b K M) (B t) = K * t := by
          simp [cost, weights, B, Fin.sum_univ_three]
        refine ⟨by simp [B, Fin.sum_univ_three], ?_⟩
        rw [hcostD, hc]; linarith
      · have hxA := lex_eq_A ht0 hu0 hu2 hx h
        subst hxA
        have hc : cost (weights b K M) (A t) = M * t := by
          simp [cost, weights, A, Fin.sum_univ_three]
        refine ⟨by simp [A, Fin.sum_univ_three], ?_⟩
        rw [hcostD, hc]
        nlinarith [mul_le_mul_of_nonneg_left hKM ht0.le]
