import OMAStatements.S_mo_207083
import Mathlib

private abbrev Plane := Fin 2 → ℝ

private lemma cutCell {S : Set Plane} (hS : S.Infinite) (hc : Convex ℝ S) :
    ∃ A B : Set Plane, A.Nonempty ∧ B.Nonempty ∧ Convex ℝ A ∧ Convex ℝ B ∧ Disjoint A B ∧ A ∪ B = S := by
  obtain ⟨x,hx⟩ := hS.nonempty
  have hn : ¬ S ⊆ {x} := fun h => hS ((Set.finite_singleton x).subset h)
  obtain ⟨y,hy,hne⟩ := Set.not_subset.mp hn
  have hcoord : ∃ k, x k ≠ y k := by
    by_contra! h
    exact hne (Set.mem_singleton_iff.mpr (funext h).symm)
  obtain ⟨k,hk⟩ := hcoord
  let c := (x k + y k) / 2
  let A := S ∩ {z : Plane | z k ≤ c}
  let B := S ∩ {z : Plane | c < z k}
  refine ⟨A,B,?_,?_,?_,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨x,hx,show x k ≤ (x k + y k) / 2 by linarith⟩
    · exact ⟨y,hy,show y k ≤ (x k + y k) / 2 by linarith⟩
  · rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨y,hy,show (x k + y k) / 2 < y k by linarith⟩
    · exact ⟨x,hx,show (x k + y k) / 2 < x k by linarith⟩
  · apply hc.inter
    intro u hu v hv a b ha hb hab
    change (a • u + b • v) k ≤ c
    simp only [Pi.add_apply, Pi.smul_apply]
    have h1 : a * u k ≤ a * c := mul_le_mul_of_nonneg_left hu ha
    have h2 : b * v k ≤ b * c := mul_le_mul_of_nonneg_left hv hb
    calc
      a * u k + b * v k ≤ a * c + b * c := add_le_add h1 h2
      _ = c := by rw [← add_mul, hab, one_mul]
  · apply hc.inter
    intro u hu v hv a b ha hb hab
    change c < (a • u + b • v) k
    simp only [Pi.add_apply, Pi.smul_apply]
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simpa [hb1] using hv
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * c < a * u k := mul_lt_mul_of_pos_left hu hap
      have h2 : b * c ≤ b * v k := mul_le_mul_of_nonneg_left (le_of_lt hv) hb
      calc
        c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ < a * u k + b * v k := add_lt_add_of_lt_of_le h1 h2
  · exact Set.disjoint_left.mpr fun z hz hz' => by
      grind
  · ext z
    change (z ∈ S ∧ z k ≤ c ∨ z ∈ S ∧ c < z k) ↔ z ∈ S
    rcases le_or_gt (z k) c with h | h <;> tauto

private def Valid {n : ℕ} (P : Fin n → Set Plane) (X : Set Plane) (Q : Finset (Set Plane)) :=
  (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
  (Q : Set (Set Plane)).PairwiseDisjoint id ∧ ⋃₀ (Q : Set (Set Plane)) = X

private lemma grow {n : ℕ} {P : Fin n → Set Plane} {X : Set Plane} (hi : X.Infinite)
    {Q : Finset (Set Plane)} (h : Valid P X Q) : ∃ R : Finset (Set Plane), R.card = Q.card + 1 ∧ Valid P X R := by
  classical
  obtain ⟨hp,hd,hu⟩ := h
  have hex : ∃ s ∈ Q, s.Infinite := by
    by_contra! hn
    apply hi
    rw [← hu]
    exact Q.finite_toSet.sUnion hn
  obtain ⟨s,hs,hsinf⟩ := hex
  obtain ⟨_,hc,i,hsub⟩ := hp s hs
  obtain ⟨a,b,ha,hb,hac,hbc,hdab,hub⟩ := cutCell hsinf hc
  have has : a ⊆ s := hub ▸ Set.subset_union_left
  have hbs : b ⊆ s := hub ▸ Set.subset_union_right
  let T := Q.erase s
  have H (t) (ht : t ∈ T) : Disjoint s t := hd hs (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm
  have hna : a ∉ T := fun ht => (Set.disjoint_left.mp (H a ht)) (has ha.choose_spec) ha.choose_spec
  have hnb : b ∉ T := fun ht => (Set.disjoint_left.mp (H b ht)) (hbs hb.choose_spec) hb.choose_spec
  have hab : a ≠ b := by
    intro he
    exact Set.disjoint_left.mp hdab ha.choose_spec (he ▸ hb.choose_spec)
  refine ⟨insert a (insert b T), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simpa using And.intro hab hna), Finset.card_insert_of_notMem hnb]
    dsimp [T]
    rw [Finset.card_erase_of_mem hs]
    have hpos := Finset.card_pos.mpr ⟨s,hs⟩
    omega
  · intro t ht
    simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · exact ⟨ha,hac,i,has.trans hsub⟩
    · exact ⟨hb,hbc,i,hbs.trans hsub⟩
    · exact hp t (Finset.mem_erase.mp ht).2
  · have hT : (T : Set (Set Plane)).PairwiseDisjoint id := fun t ht u hu htu => hd (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp hu).2 htu
    simp only [Finset.coe_insert]
    apply (hT.insert (i := b) (fun t ht _ => (H t ht).mono_left hbs)).insert
    intro t ht _
    rcases ht with he | ht
    · subst t; exact hdab
    · exact (H t ht).mono_left has
  · have he : insert s T = Q := Finset.insert_erase hs
    rw [← hu, ← he]
    simp only [Finset.coe_insert, Set.sUnion_insert]
    rw [← Set.union_assoc, hub]

theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  classical
  intro n X Y P hi hc _ hxy hp hd hu
  let I := Finset.univ.filter (fun i : Fin n => (X ∩ P i).Nonempty)
  let Q := I.image (fun i => X ∩ P i)
  have hq : Valid P X Q := by
    refine ⟨?_,?_,?_⟩
    · intro s hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact ⟨(Finset.mem_filter.mp hi).2, hc.inter (hp i).2, i, Set.inter_subset_right⟩
    · intro s hs t ht hst
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      exact (hd (show i ≠ j by rintro rfl; exact hst rfl)).mono Set.inter_subset_right Set.inter_subset_right
    · ext z
      constructor
      · rintro ⟨s,hs,hz⟩
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
        exact hz.1
      · intro hz
        have hzY : z ∈ Y := hxy hz
        have hzU : z ∈ ⋃ i, P i := by rw [hu]; exact hzY
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hzU
        exact ⟨X ∩ P i, Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨z,hz,hi⟩⟩,rfl⟩,hz,hi⟩
  have small : Q.card ≤ n := calc
    Q.card ≤ I.card := Finset.card_image_le
    _ ≤ _ := by simpa using Finset.card_le_univ I
  have iter (k : ℕ) : ∃ R : Finset (Set Plane), R.card = Q.card + k ∧ Valid P X R := by
    induction k with
    | zero => exact ⟨Q,by simp,hq⟩
    | succ k ih =>
      obtain ⟨R,hR,hv⟩ := ih
      obtain ⟨U,hU,hu⟩ := grow hi hv
      exact ⟨U,by omega,hu⟩
  obtain ⟨R,hR,hv⟩ := iter (n-Q.card)
  exact ⟨R,by omega,hv⟩
