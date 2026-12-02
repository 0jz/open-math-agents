import OMAStatements.S_mo_207014

namespace OMA.P_mo_207014

open CategoryTheory OMA.S_mo_207014

instance instCatZ : Category ℤ where
  Hom a b := PLift (a ≤ b)
  id a := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance instSubsingletonHomZ (a b : ℤ) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by cases f; cases g; rfl⟩

def shiftZ (d : ℤ) : ℤ ⥤ ℤ where
  obj n := n + d
  map f := ⟨Int.add_le_add_right f.down d⟩

def P : EndCat where
  cat := Cat.of ℤ
  endo := Cat.Hom.ofFunctor (shiftZ (-1))

def adjShiftZ : shiftZ 1 ⊣ shiftZ (-1) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        ⟨fun f => ⟨by have := f.down; dsimp [shiftZ] at *; omega⟩,
         fun g => ⟨by have := g.down; dsimp [shiftZ] at *; omega⟩,
         fun _ => rfl, fun _ => rfl⟩ }

def adjShiftZ' : shiftZ (-1) ⊣ shiftZ 1 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        ⟨fun f => ⟨by have := f.down; dsimp [shiftZ] at *; omega⟩,
         fun g => ⟨by have := g.down; dsimp [shiftZ] at *; omega⟩,
         fun _ => rfl, fun _ => rfl⟩ }

lemma P_mem_F : CatF P := ⟨shiftZ 1, ⟨adjShiftZ⟩, ⟨adjShiftZ'⟩⟩

structure IndiscreteNat where
  val : ℕ

instance instCatIndiscrete : Category IndiscreteNat where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

instance instSubsingletonHomIndiscrete (a b : IndiscreteNat) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => rfl⟩

def predFunctor : IndiscreteNat ⥤ IndiscreteNat where
  obj n := ⟨n.val - 1⟩
  map _ := ()

def Q : EndCat where
  cat := Cat.of IndiscreteNat
  endo := Cat.Hom.ofFunctor predFunctor

def adjIdPred : 𝟭 IndiscreteNat ⊣ predFunctor :=
  Adjunction.mkOfHomEquiv { homEquiv := fun _ _ => Equiv.refl Unit }

def adjPredId : predFunctor ⊣ 𝟭 IndiscreteNat :=
  Adjunction.mkOfHomEquiv { homEquiv := fun _ _ => Equiv.refl Unit }

lemma Q_mem_F : CatF Q := ⟨𝟭 IndiscreteNat, ⟨adjIdPred⟩, ⟨adjPredId⟩⟩

def H₁ : P ⟶ Q where
  hom := Cat.Hom.ofFunctor { obj := fun _ => ⟨0⟩, map := fun _ => () }
  comm := by
    apply Cat.Hom.ext
    exact Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)

def H₂ : P ⟶ Q where
  hom := Cat.Hom.ofFunctor { obj := fun n => ⟨Int.toNat n⟩, map := fun _ => () }
  comm := by
    apply Cat.Hom.ext
    refine Functor.ext (fun n => ?_) (fun _ _ _ => rfl)
    let m : ℤ := n
    change IndiscreteNat.mk (Int.toNat (m + (-1))) = IndiscreteNat.mk (Int.toNat m - 1)
    congr 1; omega

abbrev NonPosInt := {n : ℤ // n ≤ 0}

instance instCatNonPos : Category NonPosInt where
  Hom a b := PLift (a.1 ≤ b.1)
  id a := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance instSubsingletonHomNonPos (a b : NonPosInt) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by cases f; cases g; rfl⟩

def shiftNonPos : NonPosInt ⥤ NonPosInt where
  obj n := ⟨n.1 - 1, by have := n.2; omega⟩
  map f := ⟨Int.sub_le_sub_right f.down 1⟩

def E : EndCat where
  cat := Cat.of NonPosInt
  endo := Cat.Hom.ofFunctor shiftNonPos

def eIncl : E ⟶ P where
  hom := Cat.Hom.ofFunctor { obj := fun n => n.1, map := fun f => f }
  comm := by
    apply Cat.Hom.ext
    exact Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)

lemma eIncl_eq : eIncl ≫ H₁ = eIncl ≫ H₂ := by
  have hhom : (eIncl ≫ H₁).hom = (eIncl ≫ H₂).hom := by
    apply Cat.Hom.ext
    refine Functor.ext (fun n => ?_) (fun _ _ _ => rfl)
    change IndiscreteNat.mk 0 = IndiscreteNat.mk (Int.toNat n.1)
    congr 1; have := n.2; omega
  cases h1 : eIncl ≫ H₁
  cases h2 : eIncl ≫ H₂
  simp_all

lemma eIncl_mono {Z : EndCat} (f g : Z ⟶ E) (h : f ≫ eIncl = g ≫ eIncl) : f = g := by
  have hhom : f.hom = g.hom := by
    apply Cat.Hom.ext
    refine Functor.ext (fun z => Subtype.ext ?_) (fun {x y} u => ?_)
    · exact congrArg (fun (k : Z ⟶ P) => k.hom.toFunctor.obj z) h
    · exact instSubsingletonHomNonPos _ _ |>.elim _ _
  cases f; cases g; simp at hhom; subst hhom; rfl

def eLift {Z : EndCat} (k : Z ⟶ P) (hk : k ≫ H₁ = k ≫ H₂) : Z ⟶ E where
  hom := Cat.Hom.ofFunctor
    { obj := fun z => ⟨k.hom.toFunctor.obj z, by
        have hobj := congrArg (fun (f : Z ⟶ Q) => (f.hom.toFunctor.obj z).val) hk
        change (0 : ℕ) = Int.toNat (k.hom.toFunctor.obj z) at hobj
        omega⟩
      map := fun f => k.hom.toFunctor.map f
      map_id := fun z => k.hom.toFunctor.map_id z
      map_comp := fun f g => k.hom.toFunctor.map_comp f g }
  comm := by
    apply Cat.Hom.ext
    refine Functor.ext (fun z => Subtype.ext ?_)
      (fun _ _ _ => instSubsingletonHomNonPos _ _ |>.elim _ _)
    exact congrArg (fun (h : Z.cat ⟶ P.cat) => h.toFunctor.obj z) k.comm

lemma eLift_comp {Z : EndCat} (k : Z ⟶ P) (hk : k ≫ H₁ = k ≫ H₂) :
    eLift k hk ≫ eIncl = k := by
  have hhom : (eLift k hk ≫ eIncl).hom = k.hom := by
    apply Cat.Hom.ext
    refine Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    exact instSubsingletonHomZ _ _ |>.elim _ _
  cases h1 : eLift k hk ≫ eIncl
  cases k
  simp_all

lemma no_left_adjoint_iso {Y : EndCat} (η : E ⟶ Y) (s : Y ⟶ E)
    (hηs : η ≫ s = 𝟙 E) (hsη : s ≫ η = 𝟙 Y)
    {F : Y.cat ⥤ Y.cat} (adj : F ⊣ Y.endo.toFunctor) : False := by
  let x₀ : E.cat := ⟨0, le_rfl⟩
  let y₀ : E.cat := s.hom.toFunctor.obj (F.obj (η.hom.toFunctor.obj x₀))
  have hobj1 : η.hom.toFunctor.obj y₀ = F.obj (η.hom.toFunctor.obj x₀) :=
    congrArg (fun (f : Y ⟶ Y) => f.hom.toFunctor.obj (F.obj (η.hom.toFunctor.obj x₀))) hsη
  let m₁ : F.obj (η.hom.toFunctor.obj x₀) ⟶ η.hom.toFunctor.obj x₀ :=
    eqToHom hobj1.symm ≫ η.hom.toFunctor.map ⟨y₀.2⟩
  let m₂ : η.hom.toFunctor.obj x₀ ⟶ Y.endo.toFunctor.obj (η.hom.toFunctor.obj x₀) :=
    adj.homEquiv _ _ m₁
  have hobj2 : Y.endo.toFunctor.obj (η.hom.toFunctor.obj x₀) =
      η.hom.toFunctor.obj (E.endo.toFunctor.obj x₀) :=
    (congrArg (fun (h : E.cat ⟶ Y.cat) => h.toFunctor.obj x₀) η.comm).symm
  have hobj3 : s.hom.toFunctor.obj (η.hom.toFunctor.obj x₀) = x₀ :=
    congrArg (fun (f : E ⟶ E) => f.hom.toFunctor.obj x₀) hηs
  have hobj4 : s.hom.toFunctor.obj (η.hom.toFunctor.obj (E.endo.toFunctor.obj x₀)) =
      E.endo.toFunctor.obj x₀ :=
    congrArg (fun (f : E ⟶ E) => f.hom.toFunctor.obj (E.endo.toFunctor.obj x₀)) hηs
  let m₃ : x₀ ⟶ E.endo.toFunctor.obj x₀ :=
    eqToHom hobj3.symm ≫ s.hom.toFunctor.map (m₂ ≫ eqToHom hobj2) ≫ eqToHom hobj4
  have hle : (0 : ℤ) ≤ -1 := m₃.down
  omega

lemma not_reflective (R : ObjectProperty EndCat) (hP : R P) (hQ : R Q)
    (h_left : ∀ X : EndCat, R X → ∃ F : X.cat ⥤ X.cat, Nonempty (F ⊣ X.endo.toFunctor)) :
    ¬ Nonempty (Reflective R.ι) := by
  rintro ⟨_⟩
  let η : E ⟶ R.ι.obj ((reflector R.ι).obj E) := (reflectorAdjunction R.ι).unit.app E
  let E' := R.ι.obj ((reflector R.ι).obj E)
  have hP_ess : R.ι.essImage P := R.ι.obj_mem_essImage ⟨P, hP⟩
  have hQ_ess : R.ι.essImage Q := R.ι.obj_mem_essImage ⟨Q, hQ⟩
  let p' : E' ⟶ P := unitCompPartialBijective E hP_ess eIncl
  have hp' : η ≫ p' = eIncl := by
    have h := unitCompPartialBijective_symm_apply E hP_ess p'
    simpa [p', η, E'] using h.symm
  have heq : p' ≫ H₁ = p' ≫ H₂ := by
    apply (unitCompPartialBijective E hQ_ess).symm.injective
    rw [unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply,
      ← Category.assoc, ← Category.assoc]
    change (η ≫ p') ≫ H₁ = (η ≫ p') ≫ H₂
    rw [hp']
    exact eIncl_eq
  let s : E' ⟶ E := eLift p' heq
  have hs : s ≫ eIncl = p' := eLift_comp p' heq
  have hηs : η ≫ s = 𝟙 E :=
    eIncl_mono _ _ (by rw [Category.assoc, hs, hp', Category.id_comp])
  have hE'_ess : R.ι.essImage E' := R.ι.obj_mem_essImage ((reflector R.ι).obj E)
  have hsη : s ≫ η = 𝟙 E' := by
    apply (unitCompPartialBijective E hE'_ess).symm.injective
    rw [unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply,
      ← Category.assoc]
    change (η ≫ s) ≫ η = η ≫ 𝟙 E'
    rw [hηs, Category.id_comp, Category.comp_id]
  obtain ⟨F, ⟨adj⟩⟩ := h_left E' ((reflector R.ι).obj E).property
  exact no_left_adjoint_iso η s hηs hsη adj

end OMA.P_mo_207014

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207014.main) := by
  rintro ⟨hF, _⟩
  exact OMA.P_mo_207014.not_reflective OMA.S_mo_207014.CatF
    OMA.P_mo_207014.P_mem_F OMA.P_mo_207014.Q_mem_F
    (fun _ ⟨F, ⟨h1⟩, _⟩ => ⟨F, ⟨h1⟩⟩) hF
