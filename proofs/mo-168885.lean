import OMAStatements.S_mo_168885

open Equiv Equiv.Perm Finset
open scoped Classical

namespace OMA.S_mo_168885

variable {n : ℕ}

def Outside (p : Perm (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ x, x ∉ s → p x = x

def Regular (d : ℕ) (p : Perm (Fin n)) : Prop :=
  ∀ x y, x ≠ y → p.SameCycle x y → LabelSeparated d x y

abbrev Good (d : ℕ) (s : Finset (Fin n)) := {p : Perm (Fin n) // Outside p s ∧ Regular d p}
abbrev Cyc (c : Finset (Fin n)) := {p : Perm (Fin n) // Outside p c ∧ p.IsCycleOn (c : Set (Fin n))}

lemma unfold_count (d : ℕ) (s : Finset (Fin n)) : subsetCount d s =
    if hs : s.Nonempty then
      s.powerset.sum (fun c => if s.min' hs ∈ c ∧ (c : Set (Fin n)).Pairwise (LabelSeparated d) then
        (c.card - 1).factorial * subsetCount d (s \ c) else 0)
    else 1 := by
  classical
  conv_lhs => unfold subsetCount; rw [WellFounded.fix_eq]
  simp only [dite_eq_ite, subsetCount]

lemma outside_invar {p : Perm (Fin n)} {s : Finset (Fin n)} (h : Outside p s) (x : Fin n) :
    p x ∈ s ↔ x ∈ s := by
  constructor
  · intro hx
    by_contra hn
    exact hn (h x hn ▸ hx)
  · intro hx
    by_contra hn
    have e : p x = x := p.injective (h (p x) hn)
    exact hn (e.symm ▸ hx)

noncomputable def fullEquiv (c : Finset (Fin n)) : Cyc c ≃
    {p : Perm c // ∀ x y, p.SameCycle x y} := by
  classical
  refine Equiv.ofBijective (fun p => ⟨p.1.subtypePerm (fun _ => p.2.2.apply_mem_iff),
    fun x y => sameCycle_subtypePerm.mpr (p.2.2.2 x.2 y.2)⟩) ⟨?_, ?_⟩
  · intro p q h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ c
    · exact congrArg (fun r : {r : Perm c // ∀ x y, r.SameCycle x y} =>
        ((r.1 ⟨x, hx⟩ : c) : Fin n)) h
    · rw [p.2.1 x hx, q.2.1 x hx]
  · intro p
    let q : Perm (Fin n) := ofSubtype p.1
    have hq : Outside q c := fun x hx => ofSubtype_apply_of_not_mem _ hx
    have hs : q.IsCycleOn (c : Set (Fin n)) := by
      refine ⟨q.bijOn (outside_invar hq), fun x hx y hy => ?_⟩
      exact (p.2 ⟨x, hx⟩ ⟨y, hy⟩).extendDomain (f := Equiv.refl _)
    refine ⟨⟨q, hq, hs⟩, Subtype.ext ?_⟩
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change q x = (p.1 x).1
    exact ofSubtype_apply_of_mem _ x.2

lemma full_iff {α : Type*} [Fintype α] [DecidableEq α]
    (h : 2 ≤ Fintype.card α) (p : Perm α) :
    (∀ x y, p.SameCycle x y) ↔ p.cycleType = {Fintype.card α} := by
  have hn : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp h
  constructor
  · intro hp
    have hm : ∀ x, p x ≠ x := by
      intro x hx
      obtain ⟨y, hy⟩ := exists_ne x
      obtain ⟨k, hk⟩ := hp x y
      exact hy (hk.symm.trans (Function.IsFixedPt.perm_zpow hx k))
    obtain ⟨x⟩ := hn.to_nonempty
    have hcy : p.IsCycle := ⟨x, hm x, fun y _ => hp x y⟩
    have hu : p.support = univ := by ext x; simp [hm x]
    rw [hcy.cycleType, hu, card_univ]
  · intro hp
    have hcy : p.IsCycle := card_cycleType_eq_one.mp (by simp [hp])
    have hs : p.support.card = Fintype.card α := by
      rw [← sum_cycleType, hp]; simp
    have hu : p.support = univ := eq_univ_of_card p.support hs
    have hm : ∀ x, p x ≠ x := fun x => mem_support.mp (hu ▸ mem_univ x)
    exact fun x y => hcy.sameCycle (hm x) (hm y)

lemma cycle_card (c : Finset (Fin n)) (hc : c.Nonempty) :
    Nat.card (Cyc c) = (c.card - 1).factorial := by
  classical
  rw [Nat.card_congr (fullEquiv c)]
  by_cases h : 2 ≤ c.card
  · have h' : 2 ≤ Fintype.card c := by simpa using h
    let := Fintype.ofFinite {p : Perm c // ∀ x y, p.SameCycle x y}
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [full_iff h']
    rw [card_of_cycleType_singleton h' le_rfl, Nat.choose_self, mul_one, Fintype.card_coe]
  · have H : c.card = 1 := by have := hc.card_pos; omega
    have : Subsingleton c := by
      apply Fintype.card_le_one_iff_subsingleton.mp
      simp [H]
    let _ : Unique {p : Perm c // ∀ x y, p.SameCycle x y} :=
      ⟨⟨⟨1, fun x y => (Subsingleton.elim x y).sameCycle _⟩⟩,
        fun p => Subtype.ext (Equiv.ext (fun _ => Subsingleton.elim _ _))⟩
    rw [Nat.card_unique, H]; rfl

noncomputable def cut (p : Perm (Fin n)) (s : Finset (Fin n)) (h : ∀ x, p x ∈ s ↔ x ∈ s) :
    Perm (Fin n) := ofSubtype (p.subtypePerm h : Perm s)

lemma cut_on (p : Perm (Fin n)) (s : Finset (Fin n)) (h : ∀ x, p x ∈ s ↔ x ∈ s)
    {x : Fin n} (hx : x ∈ s) : cut p s h x = p x := by
  exact ofSubtype_apply_of_mem _ hx

lemma cut_off (p : Perm (Fin n)) (s : Finset (Fin n)) (h : ∀ x, p x ∈ s ↔ x ∈ s) :
    Outside (cut p s h) s := by
  intro x hx
  exact ofSubtype_apply_of_not_mem _ hx

lemma pow_on {p q : Perm (Fin n)} {s : Finset (Fin n)}
    (hp : ∀ x ∈ s, p x ∈ s) (he : ∀ x ∈ s, q x = p x) (x : Fin n) (hx : x ∈ s) (k : ℕ) :
    (p ^ k) x ∈ s ∧ (q ^ k) x = (p ^ k) x := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simpa only [pow_succ', mul_apply, ih.2] using ⟨hp _ ih.1, he _ ih.1⟩

lemma same_on {p q : Perm (Fin n)} {s : Finset (Fin n)}
    (hp : ∀ x ∈ s, p x ∈ s) (he : ∀ x ∈ s, q x = p x) {x y : Fin n} (hx : x ∈ s) :
    q.SameCycle x y ↔ p.SameCycle x y := by
  constructor <;> intro h <;> obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  · exact ⟨(k : ℤ), by simpa using (pow_on hp he x hx k).2.symm.trans hk⟩
  · exact ⟨(k : ℤ), by simpa using (pow_on hp he x hx k).2.trans hk⟩

lemma moved_mem {p : Perm (Fin n)} {s : Finset (Fin n)} (h : Outside p s)
    {x y : Fin n} (hne : x ≠ y) (hxy : p.SameCycle x y) : x ∈ s := by
  by_contra hx
  obtain ⟨k, hk⟩ := hxy
  exact hne ((Function.IsFixedPt.perm_zpow (h x hx) k).symm.trans hk)

noncomputable def blocks (d : ℕ) (s : Finset (Fin n)) (a : Fin n) : Finset (Finset (Fin n)) :=
  s.powerset.filter (fun c => a ∈ c ∧ (c : Set (Fin n)).Pairwise (LabelSeparated d))

lemma mem_blocks {d : ℕ} {s c : Finset (Fin n)} {a : Fin n} : c ∈ blocks d s a ↔
    c ⊆ s ∧ a ∈ c ∧ (c : Set (Fin n)).Pairwise (LabelSeparated d) := by
  simp [blocks]

lemma join_on {s c : Finset (Fin n)} {q r : Perm (Fin n)} (hr : Outside r (s \ c))
    {x : Fin n} (hx : x ∈ c) : (q * r) x = q x := by
  rw [mul_apply, hr x (fun h => (mem_sdiff.mp h).2 hx)]

lemma join_off {s c : Finset (Fin n)} {q r : Perm (Fin n)} (hq : Outside q c)
    (hr : Outside r (s \ c)) {x : Fin n} (hx : x ∉ c) : (q * r) x = r x := by
  rw [mul_apply]
  apply hq
  intro h
  have e : r x = x := r.injective (hr (r x) (fun h' => (mem_sdiff.mp h').2 h))
  exact hx (e ▸ h)

lemma join_out {s c : Finset (Fin n)} {q r : Perm (Fin n)} (hq : Outside q c)
    (hr : Outside r (s \ c)) (hsub : c ⊆ s) : Outside (q * r) s := by
  intro x hx
  rw [join_off hq hr (fun h => hx (hsub h)), hr x (fun h => hx (mem_sdiff.mp h).1)]

lemma join_reg {d : ℕ} {s c : Finset (Fin n)} {q r : Perm (Fin n)}
    (hq : Outside q c) (hr : Outside r (s \ c)) (hsub : c ⊆ s)
    (hpair : (c : Set (Fin n)).Pairwise (LabelSeparated d)) (hreg : Regular d r) :
    Regular d (q * r) := by
  intro x y hne hxy
  by_cases hxc : x ∈ c
  · have hs := (same_on (fun z hz => (outside_invar hq z).2 hz)
        (fun _ hz => join_on (q := q) hr hz) hxc).1 hxy
    exact hpair hxc (moved_mem hq hne.symm hs.symm) hne
  · have hxs := moved_mem (join_out hq hr hsub) hne hxy
    apply hreg x y hne
    exact (same_on (fun z hz => (outside_invar hr z).2 hz)
      (fun _ hz => join_off hq hr (mem_sdiff.mp hz).2) (mem_sdiff.mpr ⟨hxs, hxc⟩)).1 hxy

noncomputable def glue (d : ℕ) (s : Finset (Fin n)) (a : Fin n)
    (v : Σ c : blocks d s a, Cyc c.1 × Good d (s \ c.1)) : Good d s :=
  ⟨v.2.1.1 * v.2.2.1,
    join_out v.2.1.2.1 v.2.2.2.1 (mem_blocks.mp v.1.2).1,
    join_reg v.2.1.2.1 v.2.2.2.1 (mem_blocks.mp v.1.2).1 (mem_blocks.mp v.1.2).2.2 v.2.2.2.2⟩

lemma glue_orbit (d : ℕ) (s : Finset (Fin n)) (a : Fin n)
    (v : Σ c : blocks d s a, Cyc c.1 × Good d (s \ c.1)) (x : Fin n) :
    (glue d s a v).1.SameCycle a x ↔ x ∈ v.1.1 := by
  obtain ⟨c, q, r⟩ := v
  obtain ⟨_, ha, _⟩ := mem_blocks.mp c.2
  change (q.1 * r.1).SameCycle a x ↔ x ∈ c.1
  rw [same_on (fun z hz => (outside_invar q.2.1 z).2 hz)
      (fun _ hz => join_on (q := q.1) r.2.1 hz) ha]
  refine ⟨fun h => ?_, fun hx => q.2.2.2 ha hx⟩
  by_cases hax : a = x
  · exact hax ▸ ha
  · exact moved_mem q.2.1 (Ne.symm hax) h.symm

noncomputable def blockEquiv (d : ℕ) (s : Finset (Fin n)) (a : Fin n) (ha : a ∈ s) :
    (Σ c : blocks d s a, Cyc c.1 × Good d (s \ c.1)) ≃ Good d s := by
  classical
  refine Equiv.ofBijective (glue d s a) ⟨?_, ?_⟩
  · rintro ⟨c, q, r⟩ ⟨c', q', r'⟩ h
    have he : c = c' := by
      apply Subtype.ext
      ext x
      rw [← glue_orbit d s a ⟨c, q, r⟩, ← glue_orbit d s a ⟨c', q', r'⟩, h]
    subst c'
    have hqr : q.1 * r.1 = q'.1 * r'.1 := congrArg Subtype.val h
    have hq : q = q' := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ c.1
      · rw [← join_on (q := q.1) r.2.1 hx, ← join_on (q := q'.1) r'.2.1 hx, hqr]
      · rw [q.2.1 x hx, q'.2.1 x hx]
    subst q'
    have hr := mul_left_cancel hqr
    cases (Subtype.ext hr : r = r')
    rfl
  · intro p
    let c := s.filter (fun x => p.1.SameCycle a x)
    have hm (x : Fin n) : x ∈ c ↔ x ∈ s ∧ p.1.SameCycle a x := by simp [c]
    have hc : c ∈ blocks d s a := mem_blocks.mpr ⟨fun x hx => ((hm x).1 hx).1,
      (hm a).2 ⟨ha, SameCycle.rfl⟩, fun x hx y hy hn =>
        p.2.2 x y hn (((hm x).1 hx).2.symm.trans ((hm y).1 hy).2)⟩
    have i₁ : ∀ x, p.1 x ∈ c ↔ x ∈ c := by
      intro x
      rw [hm, hm, outside_invar p.2.1, sameCycle_apply_right]
    have i₂ : ∀ x, p.1 x ∈ s \ c ↔ x ∈ s \ c := by
      intro x
      simp only [mem_sdiff, outside_invar p.2.1, i₁]
    let q := cut p.1 c i₁
    let r := cut p.1 (s \ c) i₂
    have hq : Outside q c ∧ q.IsCycleOn (c : Set (Fin n)) := ⟨cut_off _ _ _, by
      refine ⟨q.bijOn (outside_invar (cut_off _ _ _)), fun x hx y hy => ?_⟩
      exact (same_on (fun z hz => (i₁ z).2 hz) (fun _ hz => cut_on _ _ _ hz) hx).2
        (((hm x).1 hx).2.symm.trans ((hm y).1 hy).2)⟩
    have hr : Outside r (s \ c) ∧ Regular d r := ⟨cut_off _ _ _, by
      intro x y hne hxy
      have hx := moved_mem (cut_off _ _ _) hne hxy
      exact p.2.2 x y hne ((same_on (fun z hz => (i₂ z).2 hz)
        (fun _ hz => cut_on _ _ _ hz) hx).1 hxy)⟩
    refine ⟨⟨⟨c, hc⟩, ⟨q, hq⟩, ⟨r, hr⟩⟩, Subtype.ext ?_⟩
    change q * r = p.1
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ c
    · rw [join_on (q := q) hr.1 hx, cut_on _ _ _ hx]
    · rw [join_off hq.1 hr.1 hx]
      by_cases hs : x ∈ s
      · exact cut_on _ _ _ (mem_sdiff.mpr ⟨hs, hx⟩)
      · rw [hr.1 x (fun h => hs (mem_sdiff.mp h).1), p.2.1 x hs]

lemma good_count (d : ℕ) (s : Finset (Fin n)) : Nat.card (Good d s) = subsetCount d s := by
  classical
  induction s using (measure (fun t : Finset (Fin n) => t.card)).wf.induction with
  | h s ih =>
    rw [unfold_count]
    by_cases hs : s.Nonempty
    · rw [dif_pos hs]
      let a := s.min' hs
      have ha : a ∈ s := min'_mem s hs
      rw [Nat.card_congr (blockEquiv d s a ha).symm, Nat.card_sigma]
      change (∑ c ∈ (blocks d s a).attach, Nat.card (Cyc c.1 × Good d (s \ c.1))) = _
      simp_rw [Nat.card_prod]
      calc
        _ = ∑ c ∈ (blocks d s a).attach, (c.1.card - 1).factorial * subsetCount d (s \ c.1) := by
          apply sum_congr rfl
          intro c _
          have hac := (mem_blocks.mp c.2).2.1
          rw [cycle_card _ ⟨a, hac⟩, ih]
          apply card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => (mem_sdiff.mp hx).1, ?_⟩
          intro e
          have hm : a ∈ s \ c.1 := by rw [e]; exact ha
          exact (mem_sdiff.mp hm).2 hac
        _ = ∑ c ∈ blocks d s a, (c.card - 1).factorial * subsetCount d (s \ c) :=
          sum_attach (blocks d s a) (fun c : Finset (Fin n) =>
            (c.card - 1).factorial * subsetCount d (s \ c))
        _ = _ := by unfold blocks; rw [sum_filter]
    · rw [dif_neg hs]
      have h0 : s = ∅ := not_nonempty_iff_eq_empty.mp hs
      subst s
      let _ : Unique (Good d (∅ : Finset (Fin n))) :=
        ⟨⟨⟨1, by simp [Outside], fun _ _ hne hxy => (hne (sameCycle_one.mp hxy)).elim⟩⟩,
          fun p => Subtype.ext (Equiv.ext (fun x => p.2.1 x (notMem_empty x)))⟩
      exact Nat.card_unique

end OMA.S_mo_168885

open OMA.S_mo_168885

theorem OMA.solution : type_of% @OMA.S_mo_168885.main := by
  intro n d hd
  rw [← good_count]
  apply Nat.card_congr
  exact ⟨fun p => ⟨p.1, (by simp [Outside]), p.2⟩, fun p => ⟨p.1, p.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩