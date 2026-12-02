import OMAStatements.S_mo_101602

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace OMA.Strong

lemma glueTwo {U A : Scheme.{u}} (f g : U ⟶ A) [IsOpenImmersion f] [IsOpenImmersion g] :
    ∃ (X : Scheme.{u}) (l r : A ⟶ X), IsOpenImmersion l ∧ IsOpenImmersion r ∧ f ≫ l = g ≫ r := by
  let a : Bool → (U ⟶ A) := fun b => if b = true then g else f
  let F := WidePushoutShape.wideSpan U (fun _ : Bool => A) a
  have hmap : ∀ {i j : WidePushoutShape Bool} (h : i ⟶ j), IsOpenImmersion (F.map h) := by
    intro i j h
    change IsOpenImmersion (F.map (show WidePushoutShape.Hom i j from h))
    cases (show WidePushoutShape.Hom i j from h) with
    | id i =>
      change IsOpenImmersion (F.map (𝟙 i))
      rw [F.map_id]
      infer_instance
    | init b => change IsOpenImmersion (a b); cases b <;> simp only [a, Bool.false_eq_true, if_false, if_true] <;> infer_instance
  have : (F ⋙ Scheme.forget).IsLocallyDirected := inferInstance
  have : HasColimit F := inferInstance
  let l : A ⟶ colimit F := colimit.ι F (some false)
  let r : A ⟶ colimit F := colimit.ι F (some true)
  refine ⟨colimit F, l, r, ?_, ?_, ?_⟩
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι F (some false)))
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι F (some true)))
  · have hh := (colimit.w F (WidePushoutShape.Hom.init false)).trans (colimit.w F (WidePushoutShape.Hom.init true)).symm
    change a false ≫ l = a true ≫ r at hh
    simpa only [a, Bool.false_eq_true, if_false, if_true] using hh

lemma forceFactor {R : CommRingCat.{u}} {Rₙ : ℕ → CommRingCat.{u}}
    (p : ∀ n, R ⟶ Rₙ n) (hp : ∀ a : R, (∀ n, p n a = 0) → a = 0)
    {Y Z : Scheme.{u}} (j : Z ⟶ Y) [IsClosedImmersion j] (q : Spec R ⟶ Y)
    (h : ∀ n, ∃ l : Spec (Rₙ n) ⟶ Z, l ≫ j = Spec.map (p n) ≫ q) :
    ∃ l : Spec R ⟶ Z, l ≫ j = q := by
  let f := pullback.fst q j
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (show IsClosedImmersion f by dsimp [f]; infer_instance)
  let k : R ⟶ CommRingCat.of (R ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hI : I = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro a ha
    apply hp a
    intro n
    obtain ⟨l, hl⟩ := h n
    let m := pullback.lift (Spec.map (p n)) l hl.symm
    let φ := Spec.homEquiv (m ≫ e.hom)
    have hm : Spec.map φ = m ≫ e.hom := by simp [φ]
    have hh : k ≫ φ = p n := Spec.map_injective (by
      rw [Spec.map_comp, hm, Category.assoc, ← he]
      exact pullback.lift_fst _ _ _)
    have hz : k a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [← hh, CommRingCat.comp_apply, hz, map_zero]
  have hk : IsIso k := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨?_, Ideal.Quotient.mk_surjective⟩
    apply (injective_iff_map_eq_zero k.hom).mpr
    intro a ha
    have ha' : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
    simpa [hI] using ha'
  have hf : IsIso f := by rw [he]; infer_instance
  refine ⟨inv f ≫ pullback.snd q j, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  simp [← show f = pullback.fst q j from rfl]

set_option maxHeartbeats 3000000 in
noncomputable def patch {A : Scheme.{u}} {J : Type v} (W : J → A.Opens)
    (hW : Pairwise fun i j => Disjoint (W i : Set A) (W j : Set A))
    (a : ∀ i, (W i).toScheme ⟶ (W i).toScheme) : (⨆ i, W i : A.Opens).toScheme ⟶ (⨆ i, W i : A.Opens).toScheme := by
  let C := Scheme.Opens.iSupOpenCover W
  have hc (i : J) : C.f i ≫ (⨆ i, W i : A.Opens).ι = (W i).ι := Scheme.homOfLE_ι _ (le_iSup W i)
  refine C.glueMorphisms (fun i => a i ≫ C.f i) ?_
  intro i j
  by_cases h : i = j
  · subst j
    rw [show pullback.fst (C.f i) (C.f i) = pullback.snd (C.f i) (C.f i) from
      (cancel_mono (C.f i)).mp pullback.condition]
  · let α := pullback.fst (C.f i) (C.f j)
    let β := pullback.snd (C.f i) (C.f j)
    have he : α ≫ (W i).ι = β ≫ (W j).ι := calc
      _ = α ≫ C.f i ≫ (⨆ i, W i : A.Opens).ι := congrArg (fun t => α ≫ t) (hc i).symm
      _ = β ≫ C.f j ≫ (⨆ i, W i : A.Opens).ι := pullback.condition_assoc _
      _ = _ := congrArg (fun t => β ≫ t) (hc j)
    apply Scheme.hom_ext_of_forall
    intro x
    have he' := congrArg (fun f : pullback (C.f i) (C.f j) ⟶ A => f x) he
    change (α x).val = (β x).val at he'
    exact (Set.disjoint_left.mp (hW h) (α x).property (he' ▸ (β x).property)).elim

set_option maxHeartbeats 2000000 in
lemma patch_fac {A : Scheme.{u}} {J : Type v} (W : J → A.Opens)
    (hW : Pairwise fun i j => Disjoint (W i : Set A) (W j : Set A))
    (a : ∀ i, (W i).toScheme ⟶ (W i).toScheme) (i : J) :
    (Scheme.Opens.iSupOpenCover W).f i ≫ patch W hW a = a i ≫ (Scheme.Opens.iSupOpenCover W).f i := by
  unfold patch
  exact (Scheme.Opens.iSupOpenCover W).ι_glueMorphisms _ _ i

lemma patch_invol {A : Scheme.{u}} {J : Type v} (W : J → A.Opens)
    (hW : Pairwise fun i j => Disjoint (W i : Set A) (W j : Set A))
    (a : ∀ i, (W i).toScheme ⟶ (W i).toScheme) (ha : ∀ i, a i ≫ a i = 𝟙 _) :
    patch W hW a ≫ patch W hW a = 𝟙 _ := by
  apply (Scheme.Opens.iSupOpenCover W).hom_ext
  intro i
  let f : (W i).toScheme ⟶ (⨆ i, W i : A.Opens).toScheme := (Scheme.Opens.iSupOpenCover W).f i
  change f ≫ patch W hW a ≫ patch W hW a = f ≫ 𝟙 _
  have hf : f ≫ patch W hW a = a i ≫ f := patch_fac W hW a i
  rw [← Category.assoc, hf, Category.assoc, hf, ← Category.assoc, ha i, Category.id_comp, Category.comp_id]

lemma obstruct {A T S X Z : Scheme.{u}} (F : A ⟶ A) (a : T ⟶ A) (red : S ⟶ A)
    (hred : Function.Surjective red) (hrF : red ≫ F = red)
    (l r : A ⟶ X) [Mono r] (ha : a ≫ l = a ≫ r)
    (i : X ⟶ Z) (j : Z ⟶ prod X X) [IsOpenImmersion i] [IsClosedImmersion j]
    (hij : i ≫ j = prod.lift (𝟙 X) (𝟙 X))
    (m : A ⟶ Z) (hm : m ≫ j = prod.lift l (F ≫ r)) : a ≫ F = a := by
  let d := pullback.fst a red
  have hd : Function.Surjective d := by
    intro x
    obtain ⟨y, hy⟩ := hred (a x)
    obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback a red) x y hy.symm
    exact ⟨z, hz⟩
  have hda : d ≫ a ≫ F = d ≫ a := by
    rw [← Category.assoc, pullback.condition, Category.assoc, hrF]
  have eqz : d ≫ a ≫ m = d ≫ a ≫ l ≫ i := by
    apply (cancel_mono j).mp
    simp only [Category.assoc, hm, hij]
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, Category.comp_id]
    · simp only [Category.assoc, prod.lift_snd, Category.comp_id]
      rw [← Category.assoc d a, ← Category.assoc (d ≫ a) F, Category.assoc d a F, hda,
        Category.assoc, ← ha]
  have hr : Set.range (a ≫ m) ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hd x
    refine ⟨(a ≫ l) (d y), ?_⟩
    exact (congrArg (fun f : pullback a red ⟶ Z => f y) eqz).symm
  let v := IsOpenImmersion.lift i (a ≫ m) hr
  have hv : v ≫ prod.lift (𝟙 X) (𝟙 X) = a ≫ prod.lift l (F ≫ r) := by
    rw [← hij, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hm]
  have hl : v = a ≫ l := by
    simpa only [Category.assoc, prod.lift_fst, Category.comp_id] using
      congrArg (fun f : T ⟶ prod X X => f ≫ prod.fst) hv
  have hr' : v = a ≫ F ≫ r := by
    simpa only [Category.assoc, prod.lift_snd, Category.comp_id] using
      congrArg (fun f : T ⟶ prod X X => f ≫ prod.snd) hv
  apply (cancel_mono r).mp
  simpa only [Category.assoc, ← ha, ← hl] using hr'.symm

abbrev B (n : ℕ) := ULift.{u} (ZMod (3 ^ (n + 1)))
abbrev R := ∀ n, B.{u} n
abbrev D := DualNumber R.{u}

def p (n : ℕ) : D.{u} →+* DualNumber (B.{u} n) where
  toFun x := ⟨x.fst n, x.snd n⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma p_detect (x : D.{u}) (h : ∀ n, p n x = 0) : x = 0 := by
  apply TrivSqZeroExt.ext <;> funext n
  · exact congrArg TrivSqZeroExt.fst (h n)
  · exact congrArg TrivSqZeroExt.snd (h n)

def flip : D.{u} →+* D.{u} where
  toFun x := ⟨x.fst, -x.snd⟩
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext; rfl; exact neg_add _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change -(x.fst * y.snd + x.snd * y.fst) = x.fst * (-y.snd) + (-x.snd) * y.fst
      rw [mul_neg, neg_mul, neg_add]

lemma flip_sq : flip.{u}.comp flip = RingHom.id _ := by
  apply RingHom.ext
  intro x
  exact TrivSqZeroExt.ext rfl (neg_neg x.snd)

def e (n : ℕ) : D.{u} := TrivSqZeroExt.inl fun k => if k = n then 1 else 0

def s : D.{u} := TrivSqZeroExt.inl (3 : R.{u})

lemma ep (n : ℕ) : p.{u} n (e n) = 1 := by
  apply TrivSqZeroExt.ext
  · change (if n = n then (1 : B.{u} n) else 0) = 1
    simp
  · rfl

lemma e_orth {n m : ℕ} (h : n ≠ m) : e.{u} n * e m = 0 := by
  apply TrivSqZeroExt.ext
  · funext k
    change (if k = n then (1 : B.{u} k) else 0) * (if k = m then 1 else 0) = 0
    by_cases hk : k = n
    · subst k; simp [h]
    · simp [hk]
  · simp [e]

lemma e_nil (n : ℕ) : s.{u} ^ (n+1) * e n = 0 := by
  apply TrivSqZeroExt.ext
  · funext k
    change (3 : B.{u} k) ^ (n+1) * (if k = n then 1 else 0) = 0
    by_cases hk : k = n
    · subst k
      simp only [if_true, mul_one]
      apply ULift.ext
      change (3 : ZMod (3 ^ (n+1))) ^ (n+1) = 0
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (n+1))
    · simp [hk]
  · simp [s, e]

set_option maxHeartbeats 2000000 in
lemma not_flip_local :
    (algebraMap D.{u} (Localization.Away s.{u})).comp flip ≠ algebraMap _ _ := by
  intro h
  have he : algebraMap D.{u} (Localization.Away s.{u}) (flip DualNumber.eps) =
      algebraMap D.{u} (Localization.Away s.{u}) DualNumber.eps := DFunLike.congr_fun h (DualNumber.eps : D.{u})
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s.{u}) (Localization.Away s.{u})).mp he
  change s ^ n * flip DualNumber.eps = s ^ n * DualNumber.eps at hn
  have hn' := congrArg (fun z : D.{u} => (z.snd n).down) hn
  have hfp : (s.{u} ^ n).fst n = (3 : B.{u} n) ^ n := rfl
  have hs : (s.{u} ^ n).snd = 0 := by simp [s]
  have hf : (flip (DualNumber.eps : D.{u})).snd = -1 := rfl
  simp only [DualNumber.snd_mul, hs, zero_mul, add_zero, hf, DualNumber.snd_eps] at hn'
  change (((s.{u} ^ n).fst n) * (-1 : B.{u} n)).down = (((s.{u} ^ n).fst n) * 1).down at hn'
  rw [hfp] at hn'
  change (3 : ZMod (3 ^ (n+1))) ^ n * (-1) = (3 : ZMod (3 ^ (n+1))) ^ n * 1 at hn'
  have hz : (2 : ZMod (3 ^ (n+1))) * 3 ^ n = 0 := by linear_combination -hn'
  have hz' : (3 ^ (n+1)) ∣ 2 * 3 ^ n := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hz)
  have hpos : 0 < 2 * 3 ^ n := by positivity
  have hlt : 2 * 3 ^ n < 3 ^ (n+1) := by rw [pow_succ]; omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hz')

noncomputable abbrev A := Spec (.of D.{u})
noncomputable def F : A.{u} ⟶ A.{u} := Spec.map (CommRingCat.ofHom flip)
noncomputable def red : Spec (.of R.{u}) ⟶ A.{u} := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)

lemma F_sq : F.{u} ≫ F = 𝟙 _ := by
  rw [F, ← Spec.map_comp, ← CommRingCat.ofHom_comp, flip_sq]
  simp

lemma red_flip : red.{u} ≫ F = red := by
  rw [F, red, ← Spec.map_comp]
  rfl

lemma red_surj : Function.Surjective red.{u} := by
  intro x
  use PrimeSpectrum.comap (TrivSqZeroExt.inlHom R R) x
  apply PrimeSpectrum.ext
  ext z
  change TrivSqZeroExt.inl z.fst ∈ x.asIdeal ↔ z ∈ x.asIdeal
  have hn : TrivSqZeroExt.inr z.snd ∈ x.asIdeal := by
    apply (show PrimeSpectrum D.{u} from x).isPrime.mem_of_pow_mem (n := 2)
    simpa only [pow_two, TrivSqZeroExt.inr_mul_inr] using x.asIdeal.zero_mem
  have hsum : TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr z.snd = z := by
    apply TrivSqZeroExt.ext <;> simp
  constructor
  · intro hz
    rw [← hsum]
    exact x.asIdeal.add_mem hz hn
  · intro hz
    rw [← hsum] at hz
    exact (x.asIdeal.add_mem_iff_left hn).mp hz

lemma F_pts (x : A.{u}) : F x = x := by
  obtain ⟨y, rfl⟩ := red_surj x
  exact congrArg (fun f : Spec (.of R.{u}) ⟶ A.{u} => f y) red_flip

noncomputable def W : Option ℕ → A.{u}.Opens
  | none => PrimeSpectrum.basicOpen s.{u}
  | some n => PrimeSpectrum.basicOpen (e.{u} n)

lemma W_disj : Pairwise fun i j => Disjoint (W.{u} i : Set A.{u}) (W.{u} j : Set A.{u}) := by
  have hse (n : ℕ) : Disjoint (W.{u} none : Set A.{u}) (W.{u} (some n) : Set A.{u}) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change s.{u} ∉ x.asIdeal at hx
    change e.{u} n ∉ x.asIdeal at hy
    have hn : s.{u} ^ (n+1) * e n ∈ x.asIdeal := e_nil n ▸ x.asIdeal.zero_mem
    have hp := (show PrimeSpectrum D.{u} from x).isPrime
    exact hx (hp.mem_of_pow_mem (n+1) ((hp.mem_or_mem hn).resolve_right hy))
  intro i j hij
  cases i with
  | none => cases j with
    | none => exact (hij rfl).elim
    | some n => exact hse n
  | some m => cases j with
    | none => exact (hse m).symm
    | some n =>
      apply Set.disjoint_left.mpr
      intro x hx hy
      change e.{u} m ∉ x.asIdeal at hx
      change e.{u} n ∉ x.asIdeal at hy
      have hn : e.{u} m * e n ∈ x.asIdeal := e_orth (fun h => hij (congrArg some h)) ▸ x.asIdeal.zero_mem
      exact ((show PrimeSpectrum D.{u} from x).isPrime.mem_or_mem hn).elim hx hy

noncomputable def b (n : ℕ) : Spec (.of (DualNumber (B.{u} n))) ⟶ A.{u} := Spec.map (CommRingCat.ofHom (p n))

lemma b_range (n : ℕ) : Set.range (b.{u} n) ⊆ Set.range (W.{u} (some n)).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  change p n (e n) ∉ x.asIdeal
  rw [ep]
  intro h
  exact (show PrimeSpectrum (DualNumber (B.{u} n)) from x).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)

noncomputable def a : Spec (.of (Localization.Away s.{u})) ⟶ A.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap D.{u} (Localization.Away s.{u})))

lemma a_range : Set.range a.{u} ⊆ Set.range (W.{u} none).ι := by
  rw [Scheme.Opens.range_ι]
  exact le_of_eq (PrimeSpectrum.localization_away_comap_range (Localization.Away s.{u}) s.{u})

lemma a_ne : a.{u} ≫ F ≠ a := by
  intro h
  have he : Spec.map (CommRingCat.ofHom ((algebraMap D.{u} (Localization.Away s.{u})).comp flip)) = a := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    exact h
  exact not_flip_local (congrArg CommRingCat.Hom.hom (Spec.map_injective he))

noncomputable def localFlip (V : A.{u}.Opens) : V.toScheme ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι (V.ι ≫ F) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (F_pts x.val).symm⟩)

lemma localFlip_fac (V : A.{u}.Opens) : localFlip V ≫ V.ι = V.ι ≫ F := by
  unfold localFlip
  apply IsOpenImmersion.lift_fac

lemma localFlip_sq (V : A.{u}.Opens) : localFlip V ≫ localFlip V = 𝟙 _ := by
  apply (cancel_mono V.ι).mp
  rw [Category.assoc, localFlip_fac, ← Category.assoc, localFlip_fac, Category.assoc, F_sq]
  simp

noncomputable def pieces : (t : Option ℕ) → (W.{u} t).toScheme ⟶ (W.{u} t).toScheme
  | none => 𝟙 _
  | some n => localFlip (W (some n))

noncomputable abbrev V : A.{u}.Opens := ⨆ i, W i

noncomputable def warp : V.{u}.toScheme ⟶ V.{u}.toScheme := patch W W_disj pieces

instance : IsIso warp.{u} := by
  have hh : warp.{u} ≫ warp = 𝟙 _ := patch_invol W W_disj pieces (by
    intro t
    cases t with
    | none => exact Category.id_comp _
    | some n => exact localFlip_sq (W (some n)))
  exact ⟨⟨warp, hh, hh⟩⟩

lemma warp_fac (t : Option ℕ) :
    A.{u}.homOfLE (le_iSup W t) ≫ warp ≫ V.ι = pieces t ≫ (W t).ι := by
  have hc : A.{u}.homOfLE (le_iSup W t) ≫ warp = pieces t ≫ A.homOfLE (le_iSup W t) :=
    patch_fac W W_disj pieces t
  rw [← Category.assoc, hc, Category.assoc, Scheme.homOfLE_ι]

lemma pieces_glue {X : Scheme.{u}} (l r : A.{u} ⟶ X)
    (h : V.ι ≫ l = (warp ≫ V.ι) ≫ r) (t : Option ℕ) :
    (W t).ι ≫ l = (pieces t ≫ (W t).ι) ≫ r := by
  let d : (W t).toScheme ⟶ V.toScheme := A.homOfLE (le_iSup W t)
  calc
    _ = d ≫ (V.ι ≫ l) := (Scheme.homOfLE_ι_assoc A (le_iSup W t) l).symm
    _ = d ≫ ((warp ≫ V.ι) ≫ r) := congrArg (fun f => d ≫ f) h
    _ = (d ≫ warp ≫ V.ι) ≫ r := by simp only [Category.assoc]
    _ = _ := congrArg (fun f => f ≫ r) (warp_fac t)

lemma a_glue {X : Scheme.{u}} (l r : A.{u} ⟶ X)
    (h : V.ι ≫ l = (warp ≫ V.ι) ≫ r) : a ≫ l = a ≫ r := by
  let c := IsOpenImmersion.lift (W.{u} none).ι a a_range
  have hc : c ≫ (W.{u} none).ι = a := IsOpenImmersion.lift_fac _ _ _
  calc
    _ = c ≫ ((W none).ι ≫ l) := by rw [← Category.assoc, hc]
    _ = c ≫ ((pieces none ≫ (W none).ι) ≫ r) := congrArg (fun f => c ≫ f) (pieces_glue l r h none)
    _ = _ := by rw [show pieces none = 𝟙 _ from rfl, Category.id_comp, ← Category.assoc, hc]

lemma b_glue {X : Scheme.{u}} (l r : A.{u} ⟶ X)
    (h : V.ι ≫ l = (warp ≫ V.ι) ≫ r) (n : ℕ) : b n ≫ l = b n ≫ F ≫ r := by
  let c := IsOpenImmersion.lift (W.{u} (some n)).ι (b n) (b_range n)
  have hc : c ≫ (W.{u} (some n)).ι = b n := IsOpenImmersion.lift_fac _ _ _
  calc
    _ = c ≫ ((W (some n)).ι ≫ l) := by rw [← Category.assoc, hc]
    _ = c ≫ ((pieces (some n) ≫ (W (some n)).ι) ≫ r) :=
      congrArg (fun f => c ≫ f) (pieces_glue l r h (some n))
    _ = _ := by
      rw [show pieces (some n) = localFlip (W (some n)) from rfl, localFlip_fac,
        Category.assoc (W (some n)).ι, ← Category.assoc c, hc]

end OMA.Strong

open OMA.Strong

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101602.main) := by
  intro h
  obtain ⟨X, l, r, hl, hr, hg⟩ := glueTwo V.ι (warp ≫ V.ι)
  obtain ⟨Z, i, j, hi, hj, hij⟩ := h X
  let q : A ⟶ prod X X := prod.lift l (F ≫ r)
  have hb (n : ℕ) : (b n ≫ l ≫ i) ≫ j = b n ≫ q := by
    simp only [Category.assoc, hij, q]
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, Category.comp_id]
    · simp only [Category.assoc, prod.lift_snd, Category.comp_id]
      exact b_glue l r hg n
  obtain ⟨m, hm⟩ := forceFactor (fun n => CommRingCat.ofHom (p n)) p_detect j q (fun n => ⟨b n ≫ l ≫ i, hb n⟩)
  exact a_ne (obstruct F a red red_surj red_flip l r (a_glue l r hg) i j hij m hm)
