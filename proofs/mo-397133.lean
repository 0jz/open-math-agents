import OMAStatements.S_mo_397133
import Mathlib

namespace OMA.W239

open OMA.S_mo_397133

lemma entry_cont {n : ℕ} (c : Coord n) : Continuous (entry c) := by
  unfold entry
  by_cases h : c.2.2
  · simp only [h, if_true]
    exact Complex.continuous_im.comp (continuous_id.matrix_elem c.1 c.2.1)
  · simp only [h]
    exact Complex.continuous_re.comp (continuous_id.matrix_elem c.1 c.2.1)

lemma minima_sub {n : ℕ} : ∀ (cs : List (Coord n)) (s : Set (Mat n)), minima cs s ⊆ s
  | [], s => by simp [minima]
  | c :: cs, s => by
    simp only [minima]
    exact (minima_sub cs _).trans (fun A hA => hA.1)

lemma minima_agree {n : ℕ} : ∀ (cs : List (Coord n)) (s : Set (Mat n)) (N N' : Mat n),
    N ∈ minima cs s → N' ∈ minima cs s → ∀ c ∈ cs, entry c N = entry c N'
  | [], s, N, N', _, _, c, hc => by simp at hc
  | c :: cs, s, N, N', hN, hN', d, hd => by
    simp only [minima] at hN hN'
    rcases List.mem_cons.1 hd with rfl | hd
    · have h1 := minima_sub cs _ hN
      have h2 := minima_sub cs _ hN'
      exact le_antisymm (h1.2 N' h2.1) (h2.2 N h1.1)
    · exact minima_agree cs _ N N' hN hN' d hd

lemma minima_ne {n : ℕ} : ∀ (cs : List (Coord n)) (s : Set (Mat n)),
    IsCompact s → s.Nonempty → (minima cs s).Nonempty
  | [], s, _, hne => by simpa [minima] using hne
  | c :: cs, s, hs, hne => by
    simp only [minima]
    apply minima_ne cs
    · have : {A ∈ s | ∀ B ∈ s, entry c A ≤ entry c B} =
          s ∩ ⋂ B ∈ s, {A | entry c A ≤ entry c B} := by
        ext A; simp
      rw [this]
      apply hs.inter_right
      apply isClosed_biInter
      intro B _
      exact isClosed_le (entry_cont c) continuous_const
    · obtain ⟨A, hA, hmin⟩ := hs.exists_isMinOn hne (entry_cont c).continuousOn
      exact ⟨A, hA, fun B hB => hmin hB⟩

lemma coords_mem {n : ℕ} (i j : Fin n) (b : Bool) : (i, j, b) ∈ coords n := by
  simp only [coords, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨i, j, by cases b <;> simp⟩

lemma ext_of_entries {n : ℕ} (N N' : Mat n) (h : ∀ c ∈ coords n, entry c N = entry c N') :
    N = N' := by
  ext i j
  apply Complex.ext
  · have := h (i, j, false) (coords_mem i j false)
    simpa [entry] using this
  · have := h (i, j, true) (coords_mem i j true)
    simpa [entry] using this

lemma unitary_compact (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin n =>
      Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  apply hK.of_isClosed_subset
  · have : (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) =
        (fun U : Mat n => star U * U) ⁻¹' {1} := by
      ext U
      simp [Matrix.mem_unitaryGroup_iff']
    rw [this]
    apply IsClosed.preimage _ isClosed_singleton
    exact (continuous_id.matrix_conjTranspose).matrix_mul continuous_id
  · intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    exact entry_norm_bound_of_unitary hU i j

lemma orbit_compact {n : ℕ} (A : Mat n) : IsCompact (orbit A) := by
  apply (unitary_compact n).image
  exact (continuous_id.matrix_mul continuous_const).matrix_mul
    (continuous_id.matrix_conjTranspose)

lemma self_mem_orbit {n : ℕ} (A : Mat n) : A ∈ orbit A :=
  ⟨1, one_mem _, by simp⟩

lemma orbit_sub {n : ℕ} (A B : Mat n) (hB : B ∈ orbit A) : orbit B ⊆ orbit A := by
  obtain ⟨U, hU, rfl⟩ := hB
  rintro _ ⟨V, hV, rfl⟩
  refine ⟨V * U, mul_mem hV hU, ?_⟩
  simp only [star_mul]
  simp only [mul_assoc]

lemma orbit_eq {n : ℕ} (A B : Mat n) (hB : B ∈ orbit A) : orbit B = orbit A := by
  apply (orbit_sub A B hB).antisymm
  apply orbit_sub
  obtain ⟨U, hU, rfl⟩ := hB
  refine ⟨star U, Unitary.star_mem hU, ?_⟩
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  simp only [star_star]
  calc star U * (U * A * star U) * U = (star U * U) * A * (star U * U) := by
        simp only [mul_assoc]
    _ = A := by rw [h1]; simp

end OMA.W239

open OMA.S_mo_397133 in
theorem OMA.solution : type_of% @OMA.S_mo_397133.main := by
  intro n A _
  obtain ⟨N, hN⟩ := OMA.W239.minima_ne (coords n) (orbit A) (OMA.W239.orbit_compact A)
    ⟨A, OMA.W239.self_mem_orbit A⟩
  refine ⟨N, ⟨OMA.W239.minima_sub _ _ hN, fun B hB => ?_⟩, ?_⟩
  · rw [OMA.W239.orbit_eq A B hB]
    exact hN
  · rintro N' ⟨_, hN'⟩
    have h := hN' A (OMA.W239.self_mem_orbit A)
    exact OMA.W239.ext_of_entries N' N (OMA.W239.minima_agree _ _ N' N h hN)

