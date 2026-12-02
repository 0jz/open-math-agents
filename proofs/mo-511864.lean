import OMAStatements.S_mo_511864
import Mathlib

namespace OMA.W223

abbrev T := SetSemiring (Multiplicative (ZMod 2))
abbrev A := Fin 4 → T

noncomputable def gg : T := Set.up {Multiplicative.ofAdd (1 : ZMod 2)}

theorem gg_mul : gg * gg = 1 := by
  rw [gg, ← Set.up_mul, SetSemiring.one_def, Set.singleton_mul_singleton]
  rfl

theorem gg_ne : gg ≠ 1 := by
  intro h
  rw [gg, SetSemiring.one_def] at h
  have h2 := congrArg SetSemiring.down h
  rw [SetSemiring.down_up, SetSemiring.down_up, ← Set.singleton_one, Set.singleton_eq_singleton_iff] at h2
  exact absurd h2 (by decide)

theorem zero_ne_one' : (0 : T) ≠ 1 := by
  intro h
  have h3 := congrArg SetSemiring.down h
  rw [SetSemiring.down_zero, SetSemiring.down_one] at h3
  rw [← Set.singleton_one] at h3
  exact Set.singleton_ne_empty _ h3.symm

theorem le_one_unit {e e' : T} (he : e * e' = 1) (h : e ≤ 1) : e = 1 := by
  rw [← SetSemiring.down_subset_down, SetSemiring.down_one, ← Set.singleton_one,
    Set.subset_singleton_iff_eq] at h
  rcases h with h | h
  · have : e = 0 := by
      rw [← SetSemiring.up_down e, h, Set.up_empty]
    rw [this, zero_mul] at he
    exact absurd he zero_ne_one'
  · rw [← SetSemiring.up_down e, h, SetSemiring.one_def, Set.singleton_one]

theorem unit_le {w z w' z' : T} (hw : w * w' = 1) (hz : z * z' = 1) (h : w ≤ z) : w = z := by
  have h1 : w * z' ≤ 1 := by
    have := mul_le_mul_left h z'
    simpa [hz] using this
  have h2 : (w * z') * (w' * z) = 1 := by
    calc (w * z') * (w' * z) = (w * w') * (z * z') := by ring
      _ = 1 := by rw [hw, hz, one_mul]
  have h3 := le_one_unit h2 h1
  calc w = w * (z' * z) := by rw [mul_comm z' z, hz, mul_one]
    _ = (w * z') * z := by ring
    _ = z := by rw [h3, one_mul]

theorem step {x0 x2 v0 v2 c : T} (h0 : x0 * v0 = 1) (h2 : x2 * v2 = c) (hle : x0 ≤ x2) :
    v2 ≤ c * v0 :=
  calc v2 = (x0 * v0) * v2 := by rw [h0, one_mul]
    _ = x0 * (v0 * v2) := mul_assoc _ _ _
    _ ≤ x2 * (v0 * v2) := by gcongr
    _ = (x2 * v2) * v0 := by ring
    _ = c * v0 := by rw [h2]

noncomputable def RS : Subsemiring A where
  carrier := {f | f 0 ≤ f 2 ∧ f 0 ≤ f 3 ∧ f 1 ≤ f 2 ∧ f 1 ≤ f 3}
  mul_mem' := by
    rintro f g ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    exact ⟨mul_le_mul' h1 k1, mul_le_mul' h2 k2, mul_le_mul' h3 k3, mul_le_mul' h4 k4⟩
  one_mem' := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  add_mem' := by
    rintro f g ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    exact ⟨add_le_add h1 k1, add_le_add h2 k2, add_le_add h3 k3, add_le_add h4 k4⟩
  zero_mem' := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

abbrev R := ↥RS


noncomputable def av : A := ![1, 0, 1, 1]
noncomputable def cv : A := ![0, 1, 1, gg]

noncomputable def II : Submodule R A := Submodule.span R {av, cv}

theorem av_mem : av ∈ RS := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [av]

theorem one_add_one' : (1 : T) + 1 = 1 := add_idem 1

theorem II_sq : II * II = 1 := by
  have haa : av * av = av := by
    funext i; fin_cases i <;> simp [av]
  have hcc : cv * cv = ![0, 1, 1, 1] := by
    funext i; fin_cases i <;> simp [cv, gg_mul]
  have hac : av * cv = ![0, 0, 1, gg] := by
    funext i; fin_cases i <;> simp [av, cv]
  have hca : cv * av = ![0, 0, 1, gg] := by rw [mul_comm, hac]
  apply le_antisymm
  · rw [II, Submodule.span_mul_span, Submodule.span_le]
    rintro z ⟨p, hp, q, hq, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_one]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact ⟨⟨av, av_mem⟩, haa.symm⟩
    · refine ⟨⟨![0, 0, 1, gg], ?_⟩, hac.symm⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · refine ⟨⟨![0, 0, 1, gg], ?_⟩, hca.symm⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · refine ⟨⟨![0, 1, 1, 1], ?_⟩, hcc.symm⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  · rw [Submodule.one_le, II, Submodule.span_mul_span]
    have h1 : (1 : A) = av * av + cv * cv := by
      rw [haa, hcc]; funext i; fin_cases i <;> simp [av, one_add_one']
    rw [h1]
    refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
    · exact Set.mul_mem_mul (by simp) (by simp)
    · exact Set.mul_mem_mul (by simp) (by simp)

theorem not_principal (v : Aˣ) (hv : Submodule.span R {(v : A)} = II) : False := by
  have hvi : ∀ i, (v : A) i * (↑v⁻¹ : A) i = 1 := fun i => by
    have := congrFun v.mul_inv i
    simpa using this
  have ha : av ∈ Submodule.span R {(v : A)} := hv ▸ Submodule.subset_span (by simp)
  have hc : cv ∈ Submodule.span R {(v : A)} := hv ▸ Submodule.subset_span (by simp)
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hc
  have hx' : ∀ i, (x : A) i * (v : A) i = av i := fun i => by rw [← hx]; rfl
  have hy' : ∀ i, (y : A) i * (v : A) i = cv i := fun i => by rw [← hy]; rfl
  obtain ⟨x1, x2, _, _⟩ := x.2
  obtain ⟨_, _, y3, y4⟩ := y.2
  have ex0 : (x : A) 0 * (v : A) 0 = 1 := by rw [hx']; simp [av]
  have ex2 : (x : A) 2 * (v : A) 2 = 1 := by rw [hx']; simp [av]
  have ex3 : (x : A) 3 * (v : A) 3 = 1 := by rw [hx']; simp [av]
  have ey1 : (y : A) 1 * (v : A) 1 = 1 := by rw [hy']; simp [cv]
  have ey2 : (y : A) 2 * (v : A) 2 = 1 := by rw [hy']; simp [cv]
  have ey3 : (y : A) 3 * (v : A) 3 = gg := by rw [hy']; simp [cv]
  have e20 : (v : A) 2 = (v : A) 0 :=
    unit_le (hvi 2) (hvi 0) (by simpa using step ex0 ex2 x1)
  have e30 : (v : A) 3 = (v : A) 0 :=
    unit_le (hvi 3) (hvi 0) (by simpa using step ex0 ex3 x2)
  have e21 : (v : A) 2 = (v : A) 1 :=
    unit_le (hvi 2) (hvi 1) (by simpa using step ey1 ey2 y3)
  have hg1 : (gg * (v : A) 1) * (gg * (↑v⁻¹ : A) 1) = 1 := by
    calc (gg * (v : A) 1) * (gg * (↑v⁻¹ : A) 1) = (gg * gg) * ((v : A) 1 * (↑v⁻¹ : A) 1) := by
          ring
      _ = 1 := by rw [gg_mul, hvi 1, one_mul]
  have e31 : (v : A) 3 = gg * (v : A) 1 :=
    unit_le (hvi 3) hg1 (step ey1 ey3 y4)
  have hgv : gg * (v : A) 1 = (v : A) 1 := by rw [← e31, e30, ← e20, e21]
  apply gg_ne
  calc gg = (gg * (v : A) 1) * (↑v⁻¹ : A) 1 := by rw [mul_assoc, hvi 1, mul_one]
    _ = 1 := by rw [hgv, hvi 1]

instance fin_T : Finite T := Finite.of_equiv _ SetSemiring.down.symm

theorem fin_max : Finite (MaximalSpectrum R) :=
  Finite.of_injective (fun m : MaximalSpectrum R => (m.asIdeal : Set R))
    (fun _ _ h => MaximalSpectrum.ext (SetLike.coe_injective h))

end OMA.W223

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511864.main) := by
  intro h
  have hs := h OMA.W223.R OMA.W223.fin_max
  have hu : IsUnit OMA.W223.II := isUnit_iff_exists_inv.mpr ⟨_, OMA.W223.II_sq⟩
  have h1 : Submodule.unitsToPic OMA.W223.R OMA.W223.A hu.unit = 1 := Subsingleton.elim _ _
  have h2 : hu.unit ∈ (Submodule.unitsToPic OMA.W223.R OMA.W223.A).ker := h1
  rw [Submodule.ker_unitsToPic] at h2
  obtain ⟨v, hv⟩ := h2
  have hv' := congrArg Units.val hv
  simp only [Units.coe_map, IsUnit.unit_spec] at hv'
  exact OMA.W223.not_principal v hv'

