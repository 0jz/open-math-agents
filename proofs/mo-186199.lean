import OMAStatements.S_mo_186199

open OMA.S_mo_186199

lemma oma186199_normalize {n : ℕ} {d : I n → I n → ℕ} (t : GoodCoord d) :
    ∃ v : Board d, ∃ h : Admissible d v,
      (shiftSetoid d).r ⟨fun i => (v i).val, h.1⟩ t := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ t.val
    ⟨(0 : I n), Finset.mem_univ _⟩
  have hmin (i : I n) : t.val j ≤ t.val i := hj i (Finset.mem_univ _)
  have hbound (i : I n) : d i j ≤ bound d := by
    unfold bound
    exact Finset.le_sup (f := fun p : I n × I n => d p.1 p.2) (Finset.mem_univ (i, j))
  let v : Board d := fun i => ⟨t.val i - t.val j, by
    have hi := (t.property i j).1
    have hb := hbound i
    omega⟩
  have hv : Admissible d v := by
    refine ⟨?_, ⟨j, Nat.sub_self _⟩⟩
    intro i k
    change t.val i - t.val j ≤ t.val k - t.val j + d i k ∧
      t.val k - t.val j ≤ t.val i - t.val j + d i k
    have hi := hmin i
    have hk := hmin k
    have hh := t.property i k
    omega
  refine ⟨v, hv, ⟨-(t.val j : ℤ), fun i => ?_⟩⟩
  change ((t.val i - t.val j : ℕ) : ℤ) = (t.val i : ℤ) + -(t.val j : ℤ)
  have hi := hmin i
  omega

lemma oma186199_unique {n : ℕ} {d : I n → I n → ℕ} {v w : Board d}
    (hv : Admissible d v) (hw : Admissible d w)
    (hr : (shiftSetoid d).r ⟨fun i => (v i).val, hv.1⟩ ⟨fun i => (w i).val, hw.1⟩) :
    v = w := by
  obtain ⟨c, hc⟩ := hr
  change ∀ i, ((v i).val : ℤ) = ((w i).val : ℤ) + c at hc
  obtain ⟨i, hi⟩ := hv.2
  obtain ⟨j, hj⟩ := hw.2
  have hci := hc i
  have hcj := hc j
  have hz : c = 0 := by omega
  funext k
  apply Fin.ext
  have hck := hc k
  omega

theorem OMA.solution : type_of% @OMA.S_mo_186199.main := by
  classical
  intro n d _ _ _
  let s : Finset (Board d) := Finset.univ.filter (Admissible d)
  have hs (x : ↥s) : Admissible d x.val := (Finset.mem_filter.mp x.property).2
  let f : ↥s → Quotient (shiftSetoid d) := fun x =>
    Quotient.mk _ ⟨fun i => (x.val i).val, (hs x).1⟩
  have hinj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    exact oma186199_unique (hs v) (hs w) (Quotient.exact h)
  have hsurj : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn q ?_
    intro t
    obtain ⟨v, hv, hvt⟩ := oma186199_normalize t
    exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩, Quotient.sound hvt⟩
  calc
    Nat.card (Quotient (shiftSetoid d)) = Nat.card ↥s :=
      Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm
    _ = answer d := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rfl
