import OMAStatements.S_mo_171574

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
namespace OMA.S_mo_171574
variable {R : Type*} [Ring R]

lemma cyIso {X Y : Ch R} (i : X ≅ Y) : IsIso (cyclesMap i.hom 0) := by
  rw [← cyclesMapIso_hom]
  infer_instance

lemma respectE : (E R).RespectsIso := by
  apply MorphismProperty.RespectsIso.mk
  · intro X Y Z i f hf
    have := cyIso i
    refine ⟨?_, fun n hn => ?_⟩
    · rw [cyclesMap_comp, comp_f]
      exact (IsPushout.of_horiz_isIso ⟨cyclesMap_i i.hom 0⟩).paste_horiz hf.1
    · rw [comp_f]
      have := hf.2 n hn
      infer_instance
  · intro X Y Z i f hf
    have := cyIso i
    refine ⟨?_, fun n hn => ?_⟩
    · rw [cyclesMap_comp, comp_f]
      exact hf.1.paste_horiz (IsPushout.of_horiz_isIso ⟨cyclesMap_i i.hom 0⟩)
    · rw [comp_f]
      have := hf.2 n hn
      infer_instance

lemma respectM : (M R).RespectsIso := by
  apply MorphismProperty.RespectsIso.mk
  · intro X Y Z i f hf
    have := cyIso i
    refine ⟨?_, fun n hn => ?_⟩
    · rw [cyclesMap_comp]
      have := hf.1
      infer_instance
    · rw [comp_f]
      have := hf.2 n hn
      infer_instance
  · intro X Y Z i f hf
    have := cyIso i
    refine ⟨?_, fun n hn => ?_⟩
    · rw [cyclesMap_comp]
      have := hf.1
      infer_instance
    · rw [comp_f]
      have := hf.2 n hn
      infer_instance

lemma orthog {X Y A B : Ch R} (e : X ⟶ Y) (m : A ⟶ B)
    (he : E R e) (hm : M R m) (a : X ⟶ A) (b : Y ⟶ B) (sq : CommSq a e m b) :
    ∃! d : Y ⟶ A, e ≫ d = a ∧ d ≫ m = b := by
  have hsq (i : ℤ) : a.f i ≫ m.f i = e.f i ≫ b.f i :=
    congrArg (fun f : X ⟶ B => f.f i) sq.w
  have hcy : cyclesMap a 0 ≫ cyclesMap m 0 = cyclesMap e 0 ≫ cyclesMap b 0 := by
    simpa only [cyclesMap_comp] using congrArg (fun f : X ⟶ B => cyclesMap f 0) sq.w
  have _ := hm.1
  let c : Y.cycles 0 ⟶ A.cycles 0 := cyclesMap b 0 ≫ inv (cyclesMap m 0)
  have hc : cyclesMap e 0 ≫ c = cyclesMap a 0 := by
    simp [c, ← reassoc_of% hcy]
  let d0 : Y.X 0 ⟶ A.X 0 := he.1.desc (c ≫ A.iCycles 0) (a.f 0) (by
    rw [← assoc, hc, cyclesMap_i])
  have hl : Y.iCycles 0 ≫ d0 = c ≫ A.iCycles 0 := he.1.inl_desc ..
  have hr : e.f 0 ≫ d0 = a.f 0 := he.1.inr_desc ..
  have hcm : c ≫ cyclesMap m 0 = cyclesMap b 0 := by simp [c]
  have h0 : d0 ≫ m.f 0 = b.f 0 := by
    apply he.1.hom_ext
    · rw [← assoc, hl, assoc, ← cyclesMap_i, ← assoc, hcm, cyclesMap_i]
    · rw [← assoc, hr, hsq]
  let d (i : ℤ) : Y.X i ⟶ A.X i :=
    if hn : i < 0 then (letI := he.2 i hn; inv (e.f i) ≫ a.f i)
    else if hp : 0 < i then (letI := hm.2 i hp; b.f i ≫ inv (m.f i))
    else eqToHom (congrArg Y.X (show i = 0 by omega)) ≫ d0 ≫
      eqToHom (congrArg A.X (show 0 = i by omega))
  have hd0 : d 0 = d0 := by simp [d]
  have L (i : ℤ) : e.f i ≫ d i = a.f i := by
    rcases lt_trichotomy i 0 with h | rfl | h
    · have := he.2 i h
      simp [d, h]
    · simpa only [hd0] using hr
    · have := hm.2 i h
      simp [d, h, not_lt_of_gt h, ← reassoc_of% (hsq i)]
  have H (i : ℤ) : d i ≫ m.f i = b.f i := by
    rcases lt_trichotomy i 0 with h | rfl | h
    · have := he.2 i h
      simp [d, h, hsq]
    · simpa only [hd0] using h0
    · have := hm.2 i h
      simp [d, h, not_lt_of_gt h]
  let D : Y ⟶ A := ⟨d, by
    intro i j hij
    change j + 1 = i at hij
    by_cases hn : i < 0
    · have := he.2 i hn
      apply (cancel_epi (e.f i)).mp
      rw [reassoc_of% (e.comm i j), L, ← assoc, L, a.comm]
    by_cases hp : 0 < j
    · have := hm.2 j hp
      apply (cancel_mono (m.f j)).mp
      rw [assoc (Y.d i j), H, ← b.comm, assoc, ← m.comm, ← assoc, H]
    have hh : (i = 0 ∧ j = -1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hd0]
      apply he.1.hom_ext
      · rw [reassoc_of% (Y.iCycles_d 0 (-1)), zero_comp, ← assoc, hl]
        simp
      · rw [reassoc_of% (e.comm 0 (-1)), L, ← assoc, hr, a.comm]
    · rw [hd0, ← Y.toCycles_i 1 0, assoc, hl, ← assoc]
      have hh : Y.toCycles 1 0 ≫ c = d 1 ≫ A.toCycles 1 0 := by
        apply (cancel_mono (cyclesMap m 0 ≫ B.iCycles 0)).mp
        calc
          _ = Y.d 1 0 ≫ b.f 0 := by
            rw [assoc, reassoc_of% hcm, cyclesMap_i, toCycles_i_assoc]
          _ = d 1 ≫ m.f 1 ≫ B.d 1 0 := by rw [← b.comm, ← H 1, assoc]
          _ = _ := by simp only [assoc, cyclesMap_i, toCycles_i_assoc, m.comm]
      rw [hh, assoc, toCycles_i]⟩
  refine ⟨D, ⟨Hom.ext (funext L), Hom.ext (funext H)⟩, ?_⟩
  rintro g ⟨gL, gH⟩
  have gl (i : ℤ) : e.f i ≫ g.f i = a.f i := congrArg (fun k : X ⟶ A => k.f i) gL
  have gh (i : ℤ) : g.f i ≫ m.f i = b.f i := congrArg (fun k : Y ⟶ B => k.f i) gH
  apply Hom.ext
  funext i
  change g.f i = d i
  rcases lt_trichotomy i 0 with hn | rfl | hp
  · have := he.2 i hn
    exact (cancel_epi (e.f i)).mp ((gl i).trans (L i).symm)
  · rw [hd0]
    apply he.1.hom_ext
    · rw [hl, ← cyclesMap_i]
      congr 1
      apply (cancel_mono (cyclesMap m 0)).mp
      rw [← cyclesMap_comp, gH, hcm]
    · exact (gl 0).trans hr.symm
  · have := hm.2 i hp
    exact (cancel_mono (m.f i)).mp ((gh i).trans (H i).symm)

lemma pushed_kernel {X Y : Ch R} (f : X ⟶ Y) {P : ModuleCat R}
    {k : Y.cycles 0 ⟶ P} {j : X.X 0 ⟶ P}
    (hp : IsPushout (cyclesMap f 0) (X.iCycles 0) k j)
    (δ : P ⟶ X.X (-1)) (hk : k ≫ δ = 0) (hj : j ≫ δ = X.d 0 (-1))
    {T : ModuleCat R} (u : T ⟶ P) (hu : u ≫ δ = 0) : ∃ v, v ≫ k = u := by
  have : Mono k := Abelian.mono_inl_of_isColimit _ _ hp.isColimit
  obtain ⟨T', π, hπ, y, x, h⟩ := hp.hom_eq_add_up_to_refinements u
  have hx : x ≫ X.d 0 (-1) = 0 := by
    have hh := congrArg (fun z => z ≫ δ) h
    simpa only [assoc, hu, comp_zero, Preadditive.add_comp, hk, zero_add, hj] using hh.symm
  let z := X.liftCycles' x (-1) (by decide) hx
  have hz : z ≫ X.iCycles 0 = x := X.liftCycles_i ..
  have hh : π ≫ u = (y + z ≫ cyclesMap f 0) ≫ k := by
    rw [h, Preadditive.add_comp, assoc, hp.w, ← assoc, hz]
  have hu' : u ≫ cokernel.π k = 0 := by
    apply (cancel_epi π).mp
    rw [← assoc, hh, assoc, cokernel.condition, comp_zero, comp_zero]
  exact ⟨Abelian.monoLift k u hu', Abelian.monoLift_comp _ _ _⟩

set_option maxHeartbeats 3000000 in
lemma factor : MorphismProperty.HasFactorization (E R) (M R) := by
  constructor
  intro X Y f
  let P := pushout (cyclesMap f 0) (X.iCycles 0)
  let k : Y.cycles 0 ⟶ P := pushout.inl _ _
  let j : X.X 0 ⟶ P := pushout.inr _ _
  have hp : IsPushout (cyclesMap f 0) (X.iCycles 0) k j := IsPushout.of_hasPushout _ _
  let δ : P ⟶ X.X (-1) := hp.desc 0 (X.d 0 (-1)) (by simp)
  have hk : k ≫ δ = 0 := hp.inl_desc ..
  have hj : j ≫ δ = X.d 0 (-1) := hp.inr_desc ..
  let q : P ⟶ Y.X 0 := hp.desc (Y.iCycles 0) (f.f 0) (cyclesMap_i f 0)
  have hqk : k ≫ q = Y.iCycles 0 := hp.inl_desc ..
  have hqj : j ≫ q = f.f 0 := hp.inr_desc ..
  have hδ : δ ≫ X.d (-1) (-2) = 0 := by
    apply hp.hom_ext
    · simp [← assoc, hk]
    · simp [← assoc, hj]
  have hq : q ≫ Y.d 0 (-1) = δ ≫ f.f (-1) := by
    apply hp.hom_ext
    · simp [← assoc, hqk, hk]
    · rw [← assoc, ← assoc, hqj, hj, f.comm]
  have hnat : X.toCycles 1 0 ≫ cyclesMap f 0 = f.f 1 ≫ Y.toCycles 1 0 := by
    apply (cancel_mono (Y.iCycles 0)).mp
    simp only [assoc, cyclesMap_i, toCycles_i_assoc, toCycles_i, f.comm]
  have ht : X.d 1 0 ≫ j = f.f 1 ≫ Y.toCycles 1 0 ≫ k := by
    rw [← X.toCycles_i 1 0, assoc, ← hp.w, ← assoc, hnat, assoc]
  let W (n : ℤ) := if n < 0 then X.X n else if 0 < n then Y.X n else P
  let l (n : ℤ) (hn : n < 0) : W n ≅ X.X n := eqToIso (by simp [W, hn])
  let r (n : ℤ) (hn : 0 < n) : W n ≅ Y.X n := eqToIso (by simp [W, hn, not_lt_of_gt hn])
  let z : W 0 ≅ P := eqToIso (by simp [W])
  let D (i n : ℤ) : W i ⟶ W n :=
    if h : n + 1 = i then
      if hi : i < 0 then (l i hi).hom ≫ X.d i n ≫ (l n (by omega)).inv
      else if hn : 0 < n then (r i (by omega)).hom ≫ Y.d i n ≫ (r n hn).inv
      else if hi0 : i = 0 then
        eqToHom (congrArg W hi0) ≫ z.hom ≫ δ ≫
          eqToHom (congrArg X.X (show (-1 : ℤ) = n by omega)) ≫ (l n (by omega)).inv
      else (r i (by omega)).hom ≫ Y.toCycles i 0 ≫ k ≫ z.inv ≫
        eqToHom (congrArg W (show 0 = n by omega))
    else 0
  have dl (i n : ℤ) (h : n + 1 = i) (hi : i < 0) (hn : n < 0) :
      D i n = (l i hi).hom ≫ X.d i n ≫ (l n hn).inv := by simp [D, h, hi]
  have dr (i n : ℤ) (h : n + 1 = i) (hi : 0 < i) (hn : 0 < n) :
      D i n = (r i hi).hom ≫ Y.d i n ≫ (r n hn).inv := by simp [D, h, not_lt_of_gt hi, hn]
  have dzl : D 0 (-1) = z.hom ≫ δ ≫ (l (-1) (by omega)).inv := by
    simp [D, show (-1 : ℤ) + 1 = 0 by decide]
  have drz : D 1 0 = (r 1 (by omega)).hom ≫ Y.toCycles 1 0 ≫ k ≫ z.inv := by simp [D]
  let Z : Ch R := ⟨W, D, by
    intro i n h
    change ¬ n + 1 = i at h
    simp [D, h], by
    intro i n p hi hn
    change n + 1 = i at hi
    change p + 1 = n at hn
    by_cases h : i < 0
    · rw [dl i n hi h (by omega), dl n p hn (by omega) (by omega)]
      simp
    by_cases h' : 0 < p
    · rw [dr i n hi (by omega) (by omega), dr n p hn (by omega) h']
      simp
    have hh : (i = 0 ∧ n = -1 ∧ p = -2) ∨ (i = 1 ∧ n = 0 ∧ p = -1) ∨
        (i = 2 ∧ n = 1 ∧ p = 0) := by omega
    rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [dzl, dl (-1) (-2) hn (by omega) (by omega)]
      simp [reassoc_of% hδ]
    · rw [drz, dzl]
      simp [reassoc_of% hk]
    · rw [dr 2 1 hi (by omega) (by omega), drz]
      simp⟩
  let ef (n : ℤ) : X.X n ⟶ W n :=
    if hn : n < 0 then (l n hn).inv
    else if hn' : 0 < n then f.f n ≫ (r n hn').inv
    else eqToHom (congrArg X.X (show n = 0 by omega)) ≫ j ≫ z.inv ≫
      eqToHom (congrArg W (show 0 = n by omega))
  let mf (n : ℤ) : W n ⟶ Y.X n :=
    if hn : n < 0 then (l n hn).hom ≫ f.f n
    else if hn' : 0 < n then (r n hn').hom
    else eqToHom (congrArg W (show n = 0 by omega)) ≫ z.hom ≫ q ≫
      eqToHom (congrArg Y.X (show 0 = n by omega))
  have el (n : ℤ) (hn : n < 0) : ef n = (l n hn).inv := by simp [ef, hn]
  have er (n : ℤ) (hn : 0 < n) : ef n = f.f n ≫ (r n hn).inv := by simp [ef, hn, not_lt_of_gt hn]
  have ez : ef 0 = j ≫ z.inv := by simp [ef]
  have ml (n : ℤ) (hn : n < 0) : mf n = (l n hn).hom ≫ f.f n := by simp [mf, hn]
  have mr (n : ℤ) (hn : 0 < n) : mf n = (r n hn).hom := by simp [mf, hn, not_lt_of_gt hn]
  have mz : mf 0 = z.hom ≫ q := by simp [mf]
  let e : X ⟶ Z := ⟨ef, by
    intro i n h
    change n + 1 = i at h
    change ef i ≫ D i n = X.d i n ≫ ef n
    by_cases hi : i < 0
    · have hn : n < 0 := by omega
      simp [el i hi, el n hn, dl i n h hi hn]
    by_cases hn : 0 < n
    · have hi' : 0 < i := by omega
      simp only [er i hi', er n hn, dr i n h hi' hn, assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% (f.comm i n)]
    have hh : (i = 0 ∧ n = -1) ∨ (i = 1 ∧ n = 0) := by omega
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ez, dzl, el (-1) (by omega), assoc, Iso.inv_hom_id_assoc, reassoc_of% hj]
    · simp only [er 1 (by omega), drz, ez, assoc, Iso.inv_hom_id_assoc]
      rw [← reassoc_of% ht]⟩
  let m : Z ⟶ Y := ⟨mf, by
    intro i n h
    change n + 1 = i at h
    change mf i ≫ Y.d i n = D i n ≫ mf n
    by_cases hi : i < 0
    · have hn : n < 0 := by omega
      simp [ml i hi, ml n hn, dl i n h hi hn, f.comm]
    by_cases hn : 0 < n
    · have hi' : 0 < i := by omega
      simp [mr i hi', mr n hn, dr i n h hi' hn]
    have hh : (i = 0 ∧ n = -1) ∨ (i = 1 ∧ n = 0) := by omega
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [mz, dzl, ml (-1) (by omega), hq]
    · simp only [mr 1 (by omega), drz, mz, assoc, Iso.inv_hom_id_assoc]
      rw [hqk, toCycles_i]⟩
  have fac : e ≫ m = f := by
    apply Hom.ext
    funext n
    change ef n ≫ mf n = f.f n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [el n hn, ml n hn]
    · simp [ez, mz, hqj]
    · simp [er n hn, mr n hn]
  have hz : (k ≫ z.inv) ≫ Z.d 0 (-1) = 0 := by
    change (k ≫ z.inv) ≫ D 0 (-1) = 0
    simp [dzl, reassoc_of% hk]
  let t : Y.cycles 0 ⟶ Z.cycles 0 := Z.liftCycles' (k ≫ z.inv) (-1) (by decide) hz
  have ht' : t ≫ Z.iCycles 0 = k ≫ z.inv := Z.liftCycles_i ..
  have ti : t ≫ cyclesMap m 0 = 𝟙 _ := by
    apply (cancel_mono (Y.iCycles 0)).mp
    rw [assoc, cyclesMap_i, ← assoc, ht', assoc]
    change k ≫ z.inv ≫ mf 0 = _
    simp [mz, hqk]
  have hz' : (Z.iCycles 0 ≫ z.hom) ≫ δ = 0 := by
    apply (cancel_mono ((l (-1) (by omega)).inv)).mp
    rw [assoc, assoc, ← dzl]
    simpa only [zero_comp] using Z.iCycles_d 0 (-1)
  obtain ⟨v, hv⟩ := pushed_kernel f hp δ hk hj _ hz'
  have hv' : v = cyclesMap m 0 := by
    apply (cancel_mono (Y.iCycles 0)).mp
    rw [cyclesMap_i, ← hqk, ← assoc, hv, assoc]
    rw [show m.f 0 = z.hom ≫ q from mz]
  have it : cyclesMap m 0 ≫ t = 𝟙 _ := by
    apply (cancel_mono (Z.iCycles 0)).mp
    rw [assoc, ht', ← assoc, ← hv', hv]
    simp
  let iso : Z.cycles 0 ≅ Y.cycles 0 := ⟨cyclesMap m 0, t, it, ti⟩
  refine ⟨⟨Z, e, m, fac, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · refine hp.of_iso' (Iso.refl _) iso (Iso.refl _) z ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, id_comp]
      change cyclesMap f 0 = cyclesMap e 0 ≫ cyclesMap m 0
      rw [← cyclesMap_comp, fac]
    · simp
    · change cyclesMap m 0 ≫ k = Z.iCycles 0 ≫ z.hom
      rwa [← hv']
    · change 𝟙 _ ≫ j = ef 0 ≫ z.hom
      simp [ez]
  · intro n hn
    change IsIso (ef n)
    rw [el n hn]
    infer_instance
  · exact iso.isIso_hom
  · intro n hn
    change IsIso (mf n)
    rw [mr n hn]
    infer_instance
end OMA.S_mo_171574

theorem OMA.solution : type_of% @OMA.S_mo_171574.main := by
  intro R inst
  exact ⟨OMA.S_mo_171574.factor, OMA.S_mo_171574.respectE, OMA.S_mo_171574.respectM,
    fun e m he hm a b h => OMA.S_mo_171574.orthog e m he hm a b h⟩