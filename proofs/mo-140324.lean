import OMAStatements.S_mo_140324

namespace OMA.S_mo_140324

def alternating (n : ℕ) : ℚ := if n % 2 = 0 then 1 else 2

lemma alternating_rec : ∃ r : LinearRecurrence ℚ, 0 < r.order ∧ r.IsSolution alternating := by
  refine ⟨⟨2, ![1, 0]⟩, by norm_num, ?_⟩
  intro n
  change alternating (n + 2) = ∑ i : Fin 2, (![1, 0] : Fin 2 → ℚ) i * alternating (n + i.val)
  have h : (n + 2) % 2 = n % 2 := by omega
  simp [Fin.sum_univ_two, alternating, h]

lemma alternating_ne (n : ℕ) : alternating n ≠ 0 := by
  unfold alternating
  split <;> norm_num

lemma alternating_int (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (Nat.choose (2 * n) n : ℚ) / alternating n := by
  unfold alternating
  split
  · exact ⟨(Nat.choose (2 * n) n : ℤ), by simp⟩
  · rename_i hn
    have hp : 0 < n := by omega
    obtain ⟨m, hm⟩ := Nat.two_dvd_centralBinom_of_one_le hp
    change Nat.choose (2 * n) n = 2 * m at hm
    refine ⟨(m : ℤ), ?_⟩
    rw [hm]
    push_cast
    ring

lemma alternating_finite : Algebra.FiniteType ℤ
    ↥(Subring.closure (Set.range fun n : ℕ => (Nat.choose (2 * n) n : ℚ) / alternating n)) := by
  let S := Subring.closure (Set.range fun n : ℕ => (Nat.choose (2 * n) n : ℚ) / alternating n)
  change Algebra.FiniteType ℤ ↥S
  have hS : S ≤ (Int.castRingHom ℚ).range := by
    apply Subring.closure_le.mpr
    rintro x ⟨n, rfl⟩
    exact alternating_int n
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_surjective
  intro x
  obtain ⟨z, hz⟩ := hS x.property
  refine ⟨z, Subtype.ext ?_⟩
  change (z : ℚ) = (x : ℚ)
  exact hz

lemma alternating_not_poly (p : Polynomial ℚ) (h : ∀ n : ℕ, alternating n = p.eval (n : ℚ)) : False := by
  have hinj : Function.Injective (fun n : ℕ => (2 : ℚ) * (n : ℚ)) := by
    intro a b hab
    have he : (a : ℚ) = (b : ℚ) := by dsimp at hab; linarith
    exact_mod_cast he
  have heq : p = Polynomial.C 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective hinj).mono
    rintro x ⟨n, rfl⟩
    have hn := h (2 * n)
    simpa [alternating] using hn.symm
  have ho := h 1
  norm_num [heq, alternating] at ho

end OMA.S_mo_140324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140324.main) := by
  intro h
  obtain ⟨p, _, hp⟩ := h OMA.S_mo_140324.alternating OMA.S_mo_140324.alternating_rec
    OMA.S_mo_140324.alternating_ne OMA.S_mo_140324.alternating_finite
  exact OMA.S_mo_140324.alternating_not_poly p hp
