import OMAStatements.S_mo_359409
import Mathlib

namespace OMA.S_mo_359409.Aux

def vZ : Fin 7 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![-1, -1, 0, 0, 0], ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![0, 0, -1, -1, -1]]

noncomputable def v : Fin 7 → Fin 5 → ℝ := fun i k => (vZ i k : ℝ)

theorem vZ_inj : Function.Injective vZ := by decide

theorem v_inj : Function.Injective v := by
  intro i j h
  apply vZ_inj
  funext k
  have := congrFun h k
  simp only [v] at this
  exact_mod_cast this

noncomputable def L (w : Fin 5 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := ∑ k, w k • LinearMap.proj k

theorem L_apply (w : Fin 5 → ℝ) (x : Fin 5 → ℝ) :
    L w x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2 + w 3 * x 3 + w 4 * x 4 := by
  simp [L, Fin.sum_univ_five]

theorem span_top : affineSpan ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hm : ∀ i, v i ∈ affineSpan ℝ (Set.range v) := fun i => subset_affineSpan _ _ ⟨i, rfl⟩
  have h5 := AffineSubspace.smul_vsub_vadd_mem _ (x 4) (hm 5) (hm 2) (hm 2)
  have h4 := AffineSubspace.smul_vsub_vadd_mem _ (x 3) (hm 4) (hm 2) h5
  have h3 := AffineSubspace.smul_vsub_vadd_mem _ (x 2) (hm 3) (hm 2) h4
  have h1 := AffineSubspace.smul_vsub_vadd_mem _
    ((2 * (x 1 + 1 - (x 2 + x 3 + x 4)) - (x 0 + 1 - (x 2 + x 3 + x 4))) / 3) (hm 1) (hm 2) h3
  have h0 := AffineSubspace.smul_vsub_vadd_mem _
    ((2 * (x 0 + 1 - (x 2 + x 3 + x 4)) - (x 1 + 1 - (x 2 + x 3 + x 4))) / 3) (hm 0) (hm 2) h1
  convert h0 using 1
  ext k
  fin_cases k <;> simp [v, vZ] <;> ring

theorem blockT (P0 P1 P2 : Prop) (h : ¬ (P0 ∧ P1 ∧ P2)) :
    ∃ t0 t1 t2 : ℝ, t0 + t1 + t2 = 0 ∧
      (P0 → t0 = 1) ∧ (¬ P0 → t0 < 1) ∧
      (P1 → t1 = 1) ∧ (¬ P1 → t1 < 1) ∧
      (P2 → t2 = 1) ∧ (¬ P2 → t2 < 1) := by
  by_cases h0 : P0 <;> by_cases h1 : P1 <;> by_cases h2 : P2
  · exact absurd ⟨h0, h1, h2⟩ h
  · refine ⟨1, 1, (-2), by norm_num, ?_⟩
    norm_num [h0, h1, h2]
  · refine ⟨1, (-2), 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2]
  · refine ⟨1, (-1 / 2), (-1 / 2), by norm_num, ?_⟩
    norm_num [h0, h1, h2]
  · refine ⟨(-2), 1, 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2]
  · refine ⟨(-1 / 2), 1, (-1 / 2), by norm_num, ?_⟩
    norm_num [h0, h1, h2]
  · refine ⟨(-1 / 2), (-1 / 2), 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2]
  · refine ⟨(0), (0), (0), by norm_num, ?_⟩
    norm_num [h0, h1, h2]

theorem blockQ (P0 P1 P2 P3 : Prop) (h : ¬ (P0 ∧ P1 ∧ P2 ∧ P3)) :
    ∃ t0 t1 t2 t3 : ℝ, t0 + t1 + t2 + t3 = 0 ∧
      (P0 → t0 = 1) ∧ (¬ P0 → t0 < 1) ∧
      (P1 → t1 = 1) ∧ (¬ P1 → t1 < 1) ∧
      (P2 → t2 = 1) ∧ (¬ P2 → t2 < 1) ∧
      (P3 → t3 = 1) ∧ (¬ P3 → t3 < 1) := by
  by_cases h0 : P0 <;> by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3
  · exact absurd ⟨h0, h1, h2, h3⟩ h
  · refine ⟨1, 1, 1, (-3), by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨1, 1, (-3), 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨1, 1, (-1), (-1), by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨1, (-3), 1, 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨1, (-1), 1, (-1), by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨1, (-1), (-1), 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨1, (-1 / 3), (-1 / 3), (-1 / 3), by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨(-3), 1, 1, 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨(-1), 1, 1, (-1), by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨(-1), 1, (-1), 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨(-1 / 3), 1, (-1 / 3), (-1 / 3), by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨(-1), (-1), 1, 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨(-1 / 3), (-1 / 3), 1, (-1 / 3), by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨(-1 / 3), (-1 / 3), (-1 / 3), 1, by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]
  · refine ⟨(0), (0), (0), (0), by norm_num, ?_⟩
    norm_num [h0, h1, h2, h3]

theorem face_of (S : Set (Fin 7)) (hT : ¬ (0 ∈ S ∧ 1 ∈ S ∧ 2 ∈ S))
    (hQ : ¬ (3 ∈ S ∧ 4 ∈ S ∧ 5 ∈ S ∧ 6 ∈ S)) : S ∈ OMA.S_mo_359409.vertexFaces v := by
  obtain ⟨t0, t1, t2, hsT, a0, b0, a1, b1, a2, b2⟩ := blockT _ _ _ hT
  obtain ⟨t3, t4, t5, t6, hsQ, a3, b3, a4, b4, a5, b5, a6, b6⟩ := blockQ _ _ _ _ hQ
  have hL : ∀ i, L ![t0, t1, t3, t4, t5] (v i) = ![t0, t1, t2, t3, t4, t5, t6] i := by
    intro i
    rw [L_apply]
    fin_cases i <;> simp [v, vZ] <;> linarith
  have hval : ∀ i, (i ∈ S → ![t0, t1, t2, t3, t4, t5, t6] i = 1) ∧
      (i ∉ S → ![t0, t1, t2, t3, t4, t5, t6] i < 1) := by
    intro i
    fin_cases i
    · exact ⟨a0, b0⟩
    · exact ⟨a1, b1⟩
    · exact ⟨a2, b2⟩
    · exact ⟨a3, b3⟩
    · exact ⟨a4, b4⟩
    · exact ⟨a5, b5⟩
    · exact ⟨a6, b6⟩
  refine ⟨L ![t0, t1, t3, t4, t5], 1, ?_, ?_⟩
  · intro i
    rw [hL]
    by_cases hi : i ∈ S
    · exact le_of_eq ((hval i).1 hi)
    · exact le_of_lt ((hval i).2 hi)
  · ext i
    simp only [Set.mem_ofPred_eq]
    rw [hL]
    constructor
    · exact (hval i).1
    · intro h
      by_contra hi
      exact absurd h (ne_of_lt ((hval i).2 hi))

theorem face_pair (x y : Fin 7) : ({x, y} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v := by
  apply face_of
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y; decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y; decide

theorem face_single (x : Fin 7) : ({x} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v := by
  have := face_pair x x
  rwa [Set.pair_eq_singleton] at this

theorem face_triple (x y : Fin 7) :
    ({3, x, y} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v := by
  apply face_of
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y; decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y; decide

theorem face_univ : (Set.univ : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v :=
  ⟨0, 0, fun i => le_refl _, by ext i; simp⟩

theorem face_big (S : Set (Fin 7)) (hS : S ∈ OMA.S_mo_359409.vertexFaces v)
    (h0 : (0 : Fin 7) ∈ S) (h1 : (1 : Fin 7) ∈ S) (h2 : (2 : Fin 7) ∈ S) : S = Set.univ := by
  obtain ⟨L', c, hle, rfl⟩ := hS
  simp only [Set.mem_ofPred_eq] at h0 h1 h2
  have hsum : v 0 + v 1 + v 2 = 0 := by
    ext k; fin_cases k <;> simp [v, vZ]
  have hsum' : v 3 + v 4 + v 5 + v 6 = 0 := by
    ext k; fin_cases k <;> simp [v, vZ]
  have e1 := congrArg L' hsum
  have e2 := congrArg L' hsum'
  simp only [map_add, map_zero] at e1 e2
  have hc : c = 0 := by linarith
  subst hc
  have g3 := hle 3
  have g4 := hle 4
  have g5 := hle 5
  have g6 := hle 6
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show L' (v 3) = 0
    linarith
  · show L' (v 4) = 0
    linarith
  · show L' (v 5) = 0
    linarith
  · show L' (v 6) = 0
    linarith

theorem pig : ∀ a b : Fin 7, ((0 : Fin 7) = 3 ∨ (0 : Fin 7) = a ∨ (0 : Fin 7) = b) →
    ((1 : Fin 7) = 3 ∨ (1 : Fin 7) = a ∨ (1 : Fin 7) = b) →
    ((2 : Fin 7) = 3 ∨ (2 : Fin 7) = a ∨ (2 : Fin 7) = b) → False := by decide

/-- the image of an edge at vertex `0` is an edge at vertex `3` -/
theorem edge_img (e : ↥(OMA.S_mo_359409.vertexFaces v) ≃o ↥(OMA.S_mo_359409.vertexFaces v))
    (he : (e ⟨{0}, face_single 0⟩).val = ({3} : Set (Fin 7))) (t : Fin 7) (ht : t ≠ 0) :
    ∃ a : Fin 7, (e ⟨{0, t}, face_pair 0 t⟩).val = ({3, a} : Set (Fin 7)) := by
  set x0 : ↥(OMA.S_mo_359409.vertexFaces v) := ⟨{0}, face_single 0⟩ with hx0
  set y : ↥(OMA.S_mo_359409.vertexFaces v) := ⟨{0, t}, face_pair 0 t⟩ with hy
  have hxy : x0 ≤ y := by
    show ({0} : Set (Fin 7)) ⊆ {0, t}
    simp
  have h1 : (e x0).val ⊆ (e y).val := e.monotone hxy
  have h3 : (3 : Fin 7) ∈ (e y).val := h1 (by rw [he]; rfl)
  have hne : (e y).val ≠ {3} := by
    intro h
    have : e y = e x0 := Subtype.ext (h.trans he.symm)
    have h' : y = x0 := e.injective this
    have h'' : ({0, t} : Set (Fin 7)) = {0} := congrArg Subtype.val h'
    have : t ∈ ({0} : Set (Fin 7)) := by rw [← h'']; simp
    exact ht this
  obtain ⟨a, ha, ha3⟩ : ∃ a, a ∈ (e y).val ∧ a ≠ 3 := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext z
    constructor
    · intro hz; exact hcon z hz
    · intro hz; rw [Set.mem_singleton_iff.1 hz]; exact h3
  refine ⟨a, ?_⟩
  set p : ↥(OMA.S_mo_359409.vertexFaces v) := ⟨{3, a}, face_pair 3 a⟩ with hp
  have hpy : p ≤ e y := by
    show ({3, a} : Set (Fin 7)) ⊆ (e y).val
    intro z hz
    rcases hz with rfl | hz
    · exact h3
    · rw [Set.mem_singleton_iff.1 hz]; exact ha
  have hxp : e x0 ≤ p := by
    show (e x0).val ⊆ ({3, a} : Set (Fin 7))
    rw [he]; simp
  have k1 : e.symm p ≤ y := by
    have := e.symm.monotone hpy
    simpa using this
  have k2 : x0 ≤ e.symm p := by
    have := e.symm.monotone hxp
    simpa using this
  by_cases htm : t ∈ (e.symm p).val
  · have : e.symm p = y := by
      apply le_antisymm k1
      show ({0, t} : Set (Fin 7)) ⊆ (e.symm p).val
      intro z hz
      rcases hz with rfl | hz
      · exact k2 rfl
      · rw [Set.mem_singleton_iff.1 hz]; exact htm
    have : p = e y := by rw [← this]; simp
    rw [← this]
  · exfalso
    have : e.symm p = x0 := by
      apply le_antisymm _ k2
      show (e.symm p).val ⊆ ({0} : Set (Fin 7))
      intro z hz
      have hz' : z ∈ ({0, t} : Set (Fin 7)) := k1 hz
      rcases hz' with rfl | hz'
      · rfl
      · rw [Set.mem_singleton_iff.1 hz'] at hz; exact absurd hz htm
    have hpe : p = e x0 := by rw [← this]; simp
    have : ({3, a} : Set (Fin 7)) = {3} := (congrArg Subtype.val hpe).trans he
    have : a ∈ ({3} : Set (Fin 7)) := by rw [← this]; simp
    exact ha3 this

end OMA.S_mo_359409.Aux

open OMA.S_mo_359409.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359409.main) := by
  intro h
  obtain ⟨e, he⟩ := h 5 7 v v_inj span_top face_single
    (fun i j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j,
      fun a b _ => ⟨fun _ => face_pair _ _, fun _ => face_pair _ _⟩⟩) 0 3
  obtain ⟨a, ha⟩ := edge_img e he 1 (by decide)
  obtain ⟨b, hb⟩ := edge_img e he 2 (by decide)
  set w : ↥(OMA.S_mo_359409.vertexFaces v) := ⟨{3, a, b}, face_triple a b⟩ with hw
  have h1 : e ⟨{0, 1}, face_pair 0 1⟩ ≤ w := by
    show (e ⟨{0, 1}, face_pair 0 1⟩).val ⊆ ({3, a, b} : Set (Fin 7))
    rw [ha]; intro z hz
    rcases hz with rfl | hz
    · simp
    · rw [Set.mem_singleton_iff.1 hz]; simp
  have h2 : e ⟨{0, 2}, face_pair 0 2⟩ ≤ w := by
    show (e ⟨{0, 2}, face_pair 0 2⟩).val ⊆ ({3, a, b} : Set (Fin 7))
    rw [hb]; intro z hz
    rcases hz with rfl | hz
    · simp
    · rw [Set.mem_singleton_iff.1 hz]; simp
  have k1 : (⟨{0, 1}, face_pair 0 1⟩ : ↥(OMA.S_mo_359409.vertexFaces v)) ≤ e.symm w := by
    have := e.symm.monotone h1
    simpa using this
  have k2 : (⟨{0, 2}, face_pair 0 2⟩ : ↥(OMA.S_mo_359409.vertexFaces v)) ≤ e.symm w := by
    have := e.symm.monotone h2
    simpa using this
  have m0 : (0 : Fin 7) ∈ (e.symm w).val := k1 (by simp)
  have m1 : (1 : Fin 7) ∈ (e.symm w).val := k1 (by simp)
  have m2 : (2 : Fin 7) ∈ (e.symm w).val := k2 (by simp)
  have hu : (e.symm w).val = Set.univ := face_big _ (e.symm w).2 m0 m1 m2
  have htop : e.symm ⟨Set.univ, face_univ⟩ ≤ e.symm w := by
    show (e.symm ⟨Set.univ, face_univ⟩).val ⊆ (e.symm w).val
    rw [hu]; exact Set.subset_univ _
  have hsub : (Set.univ : Set (Fin 7)) ⊆ {3, a, b} := e.symm.le_iff_le.1 htop
  have q0 : (0 : Fin 7) ∈ ({3, a, b} : Set (Fin 7)) := hsub (Set.mem_univ _)
  have q1 : (1 : Fin 7) ∈ ({3, a, b} : Set (Fin 7)) := hsub (Set.mem_univ _)
  have q2 : (2 : Fin 7) ∈ ({3, a, b} : Set (Fin 7)) := hsub (Set.mem_univ _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at q0 q1 q2
  exact pig a b q0 q1 q2
