import OMAStatements.S_mo_109856

namespace PackingCounter

open OMA.S_mo_109856

abbrev C := Multiplicative (ZMod 8)
abbrev Q := QuaternionGroup 2

def c : C := Multiplicative.ofAdd 4
def q : Q := QuaternionGroup.a 2

def Good {G : Type*} [Group G] (z : G) : Prop :=
  z ≠ 1 ∧ z * z = 1 ∧ (∀ g : G, z * g = g * z) ∧
    (∀ g : G, g = 1 ∨ ∃ k : Fin 8, g ^ k.val = z) ∧
    ∀ g : G, g ≠ 1 → g * g = 1 → g = z

lemma goodC : Good c := by
  unfold Good
  decide

lemma goodQ : Good q := by
  unfold Good
  decide

def tab (x : C) : Q :=
  if x.toAdd.val % 4 < 2 then QuaternionGroup.a (x.toAdd.val % 4 + 2 * (x.toAdd.val / 4) : ℕ)
  else QuaternionGroup.xa (x.toAdd.val % 4 - 2 + 2 * (x.toAdd.val / 4) : ℕ)

lemma tab_bij : Function.Bijective tab := by
  constructor
  · change ∀ x y : C, tab x = tab y → x = y
    decide
  · change ∀ y : Q, ∃ x : C, tab x = y
    decide

lemma tab_mul (x : C) : tab (c * x) = q * tab x := by
  suffices ∀ x : C, tab (c * x) = q * tab x from this x
  decide

lemma not_iso : ¬ Nonempty (C ≃* Q) := by
  rintro ⟨e⟩
  have ht (x : Q) : x ^ 4 = 1 := by
    suffices ∀ x : Q, x ^ 4 = 1 from this x
    decide
  have hh : (Multiplicative.ofAdd (1 : ZMod 8) : C) ^ 4 = 1 := by
    apply e.injective
    exact (map_pow e _ _).trans ((ht _).trans (map_one e).symm)
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 8) : C) ^ 4 ≠ 1) hh

-- Transport the regular action on each orbit moved by the marked element.
lemma transfer {A B X : Type*} [Group A] [Group B] {a : A} (ha : Good a)
    {b : B} (e : A ≃ B) (he : ∀ t, e (a * t) = b * e t)
    (f : A →* Equiv.Perm X) (hf : Function.Injective f) :
    ∃ g : B →* Equiv.Perm X, Function.Injective g ∧ g b = f a := by
  classical
  let _ : MulAction A X :=
    { smul := fun t x => f t x
      one_smul := by
        intro x
        change f 1 x = x
        rw [map_one]
        rfl
      mul_smul := by
        intro t u x
        change f (t * u) x = f t (f u x)
        rw [map_mul]
        rfl }
  have free (x : X) (hx : a • x ≠ x) : Function.Injective (fun t : A => t • x) := by
    intro t u htu
    change t • x = u • x at htu
    have hfix : (t⁻¹ * u) • x = x := by rw [mul_smul, ← htu, inv_smul_smul]
    rcases ha.2.2.2.1 (t⁻¹ * u) with h | ⟨k, hk⟩
    · exact inv_mul_eq_one.mp h
    · exfalso
      apply hx
      rw [← hk]
      have hpow (m : ℕ) : (t⁻¹ * u) ^ m • x = x := by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, mul_smul, hfix, ih]
      exact hpow _
  let π : X → Quotient (MulAction.orbitRel A X) := Quotient.mk _
  let r (x : X) := (π x).out
  have horb (x : X) : ∃ t : A, t • r x = x := by
    exact Quotient.exact (Quotient.out_eq (π x)).symm
  let u (x : X) : A := (horb x).choose
  have hu (x : X) : u x • r x = x := (horb x).choose_spec
  have hr (t : A) (x : X) : r (t • r x) = r x := by
    have h : π (t • r x) = π (r x) := Quotient.sound (show ∃ s : A, s • r x = t • r x from ⟨t, rfl⟩)
    exact congrArg Quotient.out (h.trans (Quotient.out_eq (π x)))
  let F (v : B) (x : X) : X := if a • r x = r x then x else e.symm (v * e (u x)) • r x
  have move (v : B) (x : X) (hx : a • r x ≠ r x) :
      r (F v x) = r x ∧ u (F v x) = e.symm (v * e (u x)) := by
    have hF : F v x = e.symm (v * e (u x)) • r x := if_neg hx
    have hR : r (F v x) = r x := hF ▸ hr _ _
    refine ⟨hR, free (r x) hx ?_⟩
    change u (F v x) • r x = e.symm (v * e (u x)) • r x
    rw [← hR, hu, hR, hF]
  let _ : MulAction B X :=
    { smul := F
      one_smul := by
        intro x
        change F 1 x = x
        by_cases hx : a • r x = r x <;> simp [F, hx, hu]
      mul_smul := by
        intro v w x
        change F (v * w) x = F v (F w x)
        by_cases hx : a • r x = r x
        · simp [F, hx]
        · obtain ⟨hR, hU⟩ := move w x hx
          unfold F at ⊢
          rw [if_neg hx, if_neg (by rwa [hR]), hR, hU, e.apply_symm_apply, mul_assoc] }
  let g := MulAction.toPermHom B X
  refine ⟨g, ?_, ?_⟩
  · have hex : ∃ x : X, a • r x ≠ r x := by
      by_contra! h
      apply ha.1
      apply hf
      rw [map_one]
      ext x
      change a • x = x
      calc
        a • x = a • (u x • r x) := by rw [hu]
        _ = u x • (a • r x) := by rw [← mul_smul, ha.2.2.1, mul_smul]
        _ = x := by rw [h, hu]
    obtain ⟨x, hx⟩ := hex
    intro v w hvw
    have hval : F v x = F w x := DFunLike.congr_fun hvw x
    have hh := (move v x hx).2.symm.trans ((congrArg u hval).trans (move w x hx).2)
    exact mul_right_cancel (e.symm.injective hh)
  · ext x
    change F b x = a • x
    by_cases hx : a • r x = r x
    · rw [show F b x = x from if_pos hx]
      calc
        x = u x • (a • r x) := by rw [hx, hu]
        _ = a • x := by rw [← mul_smul, ← ha.2.2.1, mul_smul, hu]
    · rw [show F b x = e.symm (b * e (u x)) • r x from if_neg hx,
        ← he, e.symm_apply_apply, mul_smul, hu]

lemma range_inter {B P : Type*} [Group B] [Group P] {b : B} (hb : Good b)
    (g j : B →* P) (hg : Function.Injective g) (hj : Function.Injective j) (hd : g b ≠ j b) :
    g.range ⊓ j.range = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x ∈ g.range ∧ x ∈ j.range at hx
  rw [Subgroup.mem_bot]
  by_contra hn
  obtain ⟨v, hv⟩ := MonoidHom.mem_range.mp hx.1
  have hvn : v ≠ 1 := fun h => hn (by rw [← hv, h, map_one])
  obtain ⟨k, hk⟩ := (hb.2.2.2.1 v).resolve_left hvn
  have hpow : g b = x ^ k.val := by rw [← hk, map_pow, hv]
  have hmem : g b ∈ j.range := hpow ▸ j.range.pow_mem hx.2 k.val
  obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp hmem
  have hgn : g b ≠ 1 := fun h => hb.1 (hg (h.trans (map_one g).symm))
  have hwb : w = b := hb.2.2.2.2 w (fun h => hgn (by rw [← hw, h, map_one])) (by
    apply hj
    rw [map_mul, hw, ← map_mul, hb.2.1, map_one, map_one])
  exact hd (hw.symm.trans (congrArg j hwb))

lemma pack_le {A B : Type*} [Group A] [Group B] {a : A} {b : B}
    (ha : Good a) (hb : Good b) (e : A ≃ B) (he : ∀ x, e (a * x) = b * e x)
    (n : ℕ) : packingNumber A n ≤ packingNumber B n := by
  classical
  unfold packingNumber
  apply Finset.sup_le
  intro s hs
  obtain ⟨hiso, hpair⟩ := (Finset.mem_filter.mp hs).2
  let i (K : ↥s) : A ≃* ↥K.val := (hiso K.val K.property).some
  let f (K : ↥s) := K.val.subtype.comp (i K).toMonoidHom
  have hf (K : ↥s) : Function.Injective (f K) := Subtype.val_injective.comp (i K).injective
  choose g hg hm using fun K : ↥s => transfer ha e he (f K) (hf K)
  have disj (K L : ↥s) (hne : K ≠ L) : (g K).range ⊓ (g L).range = ⊥ := by
    apply range_inter hb _ _ (hg K) (hg L)
    rw [hm, hm]
    intro hh
    have hk : f K a ∈ K.val := (i K a).property
    have hl : f K a ∈ L.val := hh ▸ (i L a).property
    have hp : K.val ⊓ L.val = ⊥ := hpair K.property L.property (fun h => hne (Subtype.ext h))
    have hx : f K a ∈ K.val ⊓ L.val := ⟨hk, hl⟩
    rw [hp, Subgroup.mem_bot] at hx
    exact ha.1 (hf K (hx.trans (map_one (f K)).symm))
  let j : ↥s ↪ Subgroup (Equiv.Perm (Fin n)) := ⟨fun K => (g K).range, by
    intro K L h
    by_contra hne
    have hd := disj K L hne
    change (g K).range = (g L).range at h
    rw [← h, inf_idem] at hd
    have hk : g K b ∈ (g K).range := MonoidHom.mem_range.mpr ⟨b, rfl⟩
    rw [hd, Subgroup.mem_bot] at hk
    exact hb.1 (hg K (hk.trans (map_one (g K)).symm))⟩
  let t := s.attach.map j
  have ht : ∀ U ∈ t, Nonempty (B ≃* ↥U) := by
    intro U hU
    obtain ⟨K, _, rfl⟩ := Finset.mem_map.mp hU
    exact ⟨MonoidHom.ofInjective (hg K)⟩
  have htp : (t : Set (Subgroup (Equiv.Perm (Fin n)))).Pairwise (fun U V => U ⊓ V = ⊥) := by
    intro U hU V hV hUV
    obtain ⟨K, _, rfl⟩ := Finset.mem_map.mp (show U ∈ t from hU)
    obtain ⟨L, _, rfl⟩ := Finset.mem_map.mp (show V ∈ t from hV)
    exact disj K L (fun h => hUV (congrArg j h))
  calc
    s.card = t.card := by simp [t]
    _ ≤ _ := by
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, htp⟩

lemma pack_eq : packingNumber C = packingNumber Q := by
  classical
  let e := Equiv.ofBijective tab tab_bij
  have he (x : C) : e (c * x) = q * e x := tab_mul x
  funext n
  apply le_antisymm (pack_le goodC goodQ e he n)
  apply pack_le goodQ goodC e.symm _ n
  intro x
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

lemma pack_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    packingNumber A = packingNumber B := by
  classical
  funext n
  unfold packingNumber
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_left'
  constructor
  · intro h K hK
    exact ⟨e.symm.trans (h K hK).some⟩
  · intro h K hK
    exact ⟨e.trans (h K hK).some⟩

end PackingCounter

open PackingCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109856.main) := by
  intro h
  have hh := h.1 (ULift C) (ULift Q) ((pack_congr MulEquiv.ulift).trans (pack_eq.trans (pack_congr MulEquiv.ulift).symm))
  obtain ⟨e⟩ := hh
  exact not_iso ⟨MulEquiv.ulift.symm.trans (e.trans MulEquiv.ulift)⟩
