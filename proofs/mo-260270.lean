import OMAStatements.S_mo_260270
import Mathlib

theorem OMA.W288.aux (G : Type) [Group G] [Finite G] (g : G) :
      (∃ P : Subgroup G, P ≠ ⊥ ∧ IsPGroup 2 P ∧ g ∈ Subgroup.normalizer (P : Set G)) ↔
      (∃ E : Subgroup G, E ≠ ⊥ ∧ (∀ x ∈ E, x ^ 2 = 1) ∧
        g ∈ Subgroup.normalizer (E : Set G)) := by
  constructor
  · rintro ⟨P, hP, hp, hg⟩
    let E : Subgroup G :=
      { carrier := {x | x ∈ P ∧ x ^ 2 = 1 ∧ ∀ y ∈ P, y * x = x * y}
        one_mem' := ⟨P.one_mem, by simp, by simp⟩
        mul_mem' := by
          rintro a b ⟨ha, ha2, hac⟩ ⟨hb, hb2, hbc⟩
          refine ⟨P.mul_mem ha hb, ?_, ?_⟩
          · have : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
              rw [pow_two, pow_two, pow_two]
              calc a * b * (a * b) = a * (b * a) * b := by group
                _ = a * (a * b) * b := by rw [hac b hb]
                _ = a * a * (b * b) := by group
            rw [this, ha2, hb2, one_mul]
          · intro y hy
            calc y * (a * b) = (y * a) * b := by group
              _ = a * (y * b) := by rw [hac y hy]; group
              _ = a * b * y := by rw [hbc y hy]; group
        inv_mem' := by
          rintro a ⟨ha, ha2, hac⟩
          refine ⟨P.inv_mem ha, by rw [inv_pow, ha2, inv_one], ?_⟩
          intro y hy
          have := hac y hy
          calc y * a⁻¹ = a⁻¹ * (a * y) * a⁻¹ := by group
            _ = a⁻¹ * (y * a) * a⁻¹ := by rw [this]
            _ = a⁻¹ * y := by group }
    have hEmem : ∀ x, x ∈ E ↔ (x ∈ P ∧ x ^ 2 = 1 ∧ ∀ y ∈ P, y * x = x * y) := fun x => Iff.rfl
    have conj : ∀ h : G, (∀ n, n ∈ P ↔ h * n * h⁻¹ ∈ P) → ∀ n, n ∈ E → h * n * h⁻¹ ∈ E := by
      intro h hh n hn
      rw [hEmem] at hn ⊢
      obtain ⟨hnP, hn2, hnc⟩ := hn
      refine ⟨(hh n).mp hnP, ?_, ?_⟩
      · rw [conj_pow, hn2]; group
      · intro y hy
        have hy' : h⁻¹ * y * h ∈ P := by
          rw [hh]; convert hy using 1; group
        have := hnc _ hy'
        calc y * (h * n * h⁻¹) = h * ((h⁻¹ * y * h) * n) * h⁻¹ := by group
          _ = h * (n * (h⁻¹ * y * h)) * h⁻¹ := by rw [this]
          _ = h * n * h⁻¹ * y := by group
    refine ⟨E, ?_, fun x hx => ((hEmem x).mp hx).2.1, ?_⟩
    · have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hP
      have := IsPGroup.center_nontrivial hp
      obtain ⟨⟨z, hzc⟩, hz⟩ := exists_ne (1 : Subgroup.center P)
      have hz1 : z ≠ 1 := fun h => hz (Subtype.ext h)
      have hex := hp z
      classical
      have hk0 : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0] at this
        exact hz1 (by simpa using this)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hw1 : z ^ 2 ^ m ≠ 1 := Nat.find_min hex (by omega)
      have hw2 : (z ^ 2 ^ m) ^ 2 = 1 := by
        have := Nat.find_spec hex
        rw [hm, Nat.succ_eq_add_one, pow_succ, pow_mul] at this
        exact this
      have hwc : z ^ 2 ^ m ∈ Subgroup.center P := Subgroup.pow_mem _ hzc _
      intro hbot
      have hmem : ((z ^ 2 ^ m : P) : G) ∈ E := by
        rw [hEmem]
        refine ⟨(z ^ 2 ^ m).2, ?_, ?_⟩
        · have := congrArg (Subtype.val) hw2
          simpa using this
        · intro y hy
          have := (Subgroup.mem_center_iff.mp hwc) ⟨y, hy⟩
          exact congrArg Subtype.val this
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hw1 (Subtype.ext hmem)
    · have h1 : ∀ n, n ∈ P ↔ g * n * g⁻¹ ∈ P := Subgroup.mem_normalizer_iff.mp hg
      have h2 : ∀ n, n ∈ P ↔ g⁻¹ * n * g⁻¹⁻¹ ∈ P :=
        Subgroup.mem_normalizer_iff.mp (inv_mem hg)
      rw [Subgroup.mem_normalizer_iff]
      intro n
      refine ⟨conj g h1 n, fun hn => ?_⟩
      have := conj g⁻¹ h2 _ hn
      convert this using 1; group
  · rintro ⟨E, hE, hE2, hg⟩
    refine ⟨E, hE, ?_, hg⟩
    intro x
    refine ⟨1, ?_⟩
    apply Subtype.ext
    simpa using hE2 x x.2

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := OMA.W288.aux
