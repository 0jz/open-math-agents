import OMAStatements.S_mo_363869

namespace OMA.S_mo_363869

open scoped BigOperators

lemma colorDisjointSupports {m b : ℕ} (hb : 0 < b) (S : Set (Set (Fin m)))
    (hc : ∀ s ∈ S, s.ncard = b)
    (hd : ∀ s ∈ S, ∀ t ∈ S, (s ∩ t).Nonempty → s = t) :
    ∃ f : Fin m → Fin b, ∀ s ∈ S, ∀ c : Fin b, ∃! a, a ∈ s ∧ f a = c := by
  classical
  let e (s : Set (Fin m)) (hs : s ∈ S) : s ≃ Fin b := by
    letI := Fintype.ofFinite s
    exact Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard s).trans (hc s hs))
  let f (a : Fin m) : Fin b :=
    if h : ∃ s ∈ S, a ∈ s then e h.choose h.choose_spec.1 ⟨a, h.choose_spec.2⟩
    else ⟨0, hb⟩
  have hf (s : Set (Fin m)) (hs : s ∈ S) (a : s) : f a = e s hs a := by
    have h : ∃ t ∈ S, (a : Fin m) ∈ t := ⟨s, hs, a.property⟩
    have he := hd h.choose h.choose_spec.1 s hs ⟨a, h.choose_spec.2, a.property⟩
    dsimp only [f]
    rw [dif_pos h]
    have aux (t : Set (Fin m)) (ht : t ∈ S) (ha : (a : Fin m) ∈ t) (he : t = s) :
        e t ht ⟨a, ha⟩ = e s hs a := by
      subst t
      rfl
    exact aux h.choose h.choose_spec.1 h.choose_spec.2 he
  refine ⟨f, fun s hs c => ⟨(e s hs).symm c, ⟨((e s hs).symm c).property, ?_⟩, ?_⟩⟩
  · rw [hf s hs, Equiv.apply_symm_apply]
  · intro a ha
    have h := (hf s hs ⟨a, ha.1⟩).symm.trans (ha.2.trans ((e s hs).apply_symm_apply c).symm)
    exact congrArg Subtype.val ((e s hs).injective h)

def differenceSensing : Matrix (Fin 3) (Fin 4) ℝ :=
  fun i j => (if j = i.castSucc then 1 else 0) - (if j = Fin.last 3 then 1 else 0)

lemma differenceSensing_apply (x : Fin 4 → ℝ) (i : Fin 3) :
    differenceSensing.mulVec x i = x i.castSucc - x (Fin.last 3) := by
  simp [differenceSensing, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
    ite_mul, Finset.sum_ite_eq']

lemma differenceSensing_collision {x z : Fin 4 → ℝ} (h : differenceSensing.mulVec x = differenceSensing.mulVec z)
    (j : Fin 4) : x j - z j = x (Fin.last 3) - z (Fin.last 3) := by
  refine Fin.lastCases rfl (fun i => ?_) j
  have hi := congrFun h i
  rw [differenceSensing_apply, differenceSensing_apply] at hi
  linarith

lemma differenceSensing_partition : AllowsPartition 2 differenceSensing := by
  classical
  have aux (y : Fin 3 → ℝ) : ∃ f : Fin 4 → Fin 2, ∀ x : Fin 4 → ℝ,
      ExactlySparse 2 x → differenceSensing.mulVec x = y →
      ∀ c : Fin 2, ∃! a, x a ≠ 0 ∧ f a = c := by
    let S : Set (Set (Fin 4)) := {s | ∃ x, ExactlySparse 2 x ∧
      differenceSensing.mulVec x = y ∧ Function.support x = s}
    have hc : ∀ s ∈ S, s.ncard = 2 := by
      rintro s ⟨x, hx, _, rfl⟩
      exact hx
    have hd : ∀ s ∈ S, ∀ t ∈ S, (s ∩ t).Nonempty → s = t := by
      rintro s ⟨x, hx, hxy, rfl⟩ t ⟨z, hz, hzy, rfl⟩ hst
      have hp := (Set.ncard_pos (Set.toFinite _)).mpr hst
      have he := Set.ncard_union_add_ncard_inter (Function.support x) (Function.support z)
      change (Function.support x).ncard = 2 at hx
      change (Function.support z).ncard = 2 at hz
      have hj : ∃ j : Fin 4, j ∉ Function.support x ∪ Function.support z := by
        by_contra! hn
        rw [Set.eq_univ_of_forall hn] at he
        simp at he
        omega
      obtain ⟨j, hj⟩ := hj
      have hzero := not_or.mp (show ¬ (j ∈ Function.support x ∨ j ∈ Function.support z) from hj)
      have hx0 : x j = 0 := not_ne_iff.mp hzero.1
      have hz0 : z j = 0 := not_ne_iff.mp hzero.2
      have hj' := differenceSensing_collision (hxy.trans hzy.symm) j
      rw [hx0, hz0, sub_self] at hj'
      have hxz : x = z := funext fun i => sub_eq_zero.mp
        ((differenceSensing_collision (hxy.trans hzy.symm) i).trans hj'.symm)
      rw [hxz]
    obtain ⟨f, hf⟩ := colorDisjointSupports (by omega) S hc hd
    exact ⟨f, fun x hx he c => hf (Function.support x) ⟨x, hx, he, rfl⟩ c⟩
  choose decode hdecode using aux
  exact ⟨decode, fun x hx => hdecode _ x hx rfl⟩

lemma realizeTwoSupports {v : Fin 4 → ℝ} {s t : Set (Fin 4)}
    (hs : s.ncard = 2) (ht : t.ncard = 2)
    (hu : Function.support v ⊆ s ∪ t)
    (hd : (s \ t) ∪ (t \ s) ⊆ Function.support v) :
    ∃ x z : Fin 4 → ℝ, ExactlySparse 2 x ∧ ExactlySparse 2 z ∧ x - z = v := by
  classical
  let x (i : Fin 4) := if i ∈ s then if i ∈ t then |v i| + 1 else v i else 0
  let z := x - v
  have hxz : Function.support x = s ∧ Function.support z = t := by
    apply And.intro <;> ext i
    all_goals
      have ha : v i ≤ |v i| := le_abs_self _
      have hb : 0 ≤ |v i| := abs_nonneg _
      have hp : |v i| + 1 ≠ 0 := by linarith
      have hq : |v i| + 1 - v i ≠ 0 := by linarith
      by_cases his : i ∈ s <;> by_cases hit : i ∈ t
      · simp [Function.mem_support, x, z, his, hit, hp, hq]
      · have hv : v i ≠ 0 := hd (Or.inl ⟨his, hit⟩)
        simp [Function.mem_support, x, z, his, hit, hv]
      · have hv : v i ≠ 0 := hd (Or.inr ⟨hit, his⟩)
        simp [Function.mem_support, x, z, his, hit, hv]
      · have hv : v i = 0 := by
          by_contra hn
          exact (hu hn).elim his hit
        simp [Function.mem_support, x, z, his, hit, hv]
  exact ⟨x, z, by unfold ExactlySparse; rw [hxz.1, hs],
    by unfold ExactlySparse; rw [hxz.2, ht], by dsimp [z]; abel⟩

lemma differenceTwoSparse (v : Fin 4 → ℝ) :
    ∃ x z : Fin 4 → ℝ, ExactlySparse 2 x ∧ ExactlySparse 2 z ∧ x - z = v := by
  have hv : (Function.support v).ncard ≤ 4 := by
    simpa using Set.ncard_le_ncard (Set.subset_univ (Function.support v))
  by_cases h₂ : (Function.support v).ncard ≤ 2
  · have hU : 2 ≤ (Set.univ : Set (Fin 4)).ncard := by simp
    obtain ⟨s, hvs, _, hs⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ (Function.support v)) h₂ hU
    exact realizeTwoSupports hs hs (by simpa using hvs) (by simp)
  · by_cases h₃ : (Function.support v).ncard = 3
    · obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Set.ncard_eq_three.mp h₃
      apply realizeTwoSupports (s := {a, b}) (t := {b, c}) (Set.ncard_eq_two.mpr ⟨a, b, hab, rfl⟩)
        (Set.ncard_eq_two.mpr ⟨b, c, hbc, rfl⟩)
      all_goals
        rw [he]
        intro i hi
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff] at *
        tauto
    · have h₄ : (Function.support v).ncard = 4 := by omega
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he⟩ := Set.ncard_eq_four.mp h₄
      apply realizeTwoSupports (s := {a, b}) (t := {c, d}) (Set.ncard_eq_two.mpr ⟨a, b, hab, rfl⟩)
        (Set.ncard_eq_two.mpr ⟨c, d, hcd, rfl⟩)
      all_goals
        rw [he]
        intro i hi
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff] at *
        tauto

lemma noRecoveryFour {r : ℕ} (hr : r ≤ 3) (B : Matrix (Fin r) (Fin 4) ℝ) :
    ¬ AllowsRecovery 2 B := by
  intro hB
  let L := Matrix.mulVecLin B
  have hn : ¬ Function.Injective L := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hh
    omega
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hn
  have hk : B.mulVec (a - b) = 0 := by
    change L (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨x, z, hx, hz, he⟩ := differenceTwoSparse (a - b)
  have hxz : B.mulVec x = B.mulVec z := by
    apply sub_eq_zero.mp
    rw [← Matrix.mulVec_sub, he, hk]
  exact hne (sub_eq_zero.mp (by rw [← he, hB hx hz hxz, sub_self]))

end OMA.S_mo_363869

open OMA.S_mo_363869

theorem OMA.solution : type_of% @OMA.S_mo_363869.main := by
  exact ⟨2, 4, 3, by omega, by omega, by omega,
    ⟨differenceSensing, differenceSensing_partition⟩, fun _ => noRecoveryFour⟩
