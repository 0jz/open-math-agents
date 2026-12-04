import OMAStatements.S_arxiv_1801_06334

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ hAdd hMod p preLie
  letI : Bracket V V := ⟨fun x y => p x y - p y x⟩
  let L : LieRing V :=
    { toAddCommGroup := hAdd
      toBracket := inferInstance
      add_lie := fun x y z => by
        change p (x + y) z - p z (x + y) = (p x z - p z x) + (p y z - p z y)
        rw [map_add, LinearMap.add_apply, map_add]
        abel
      lie_add := fun x y z => by
        change p x (y + z) - p (y + z) x = (p x y - p y x) + (p x z - p z x)
        rw [map_add, map_add, LinearMap.add_apply]
        abel
      lie_self := fun x => by
        change p x x - p x x = 0
        exact sub_self _
      leibniz_lie := fun x y z => by
        change p x (p y z - p z y) - p (p y z - p z y) x =
          (p (p x y - p y x) z - p z (p x y - p y x)) +
          (p y (p x z - p z x) - p (p x z - p z x) y)
        simp only [map_sub, LinearMap.sub_apply]
        have h1 : p x (p y z) - p (p x y) z - (p y (p x z) - p (p y x) z) = 0 :=
          sub_eq_zero.mpr (preLie x y z)
        have h2 : p z (p x y) - p (p z x) y - (p x (p z y) - p (p x z) y) = 0 :=
          sub_eq_zero.mpr (preLie z x y)
        have h3 : p y (p z x) - p (p y z) x - (p z (p y x) - p (p z y) x) = 0 :=
          sub_eq_zero.mpr (preLie y z x)
        have hsum :
            (p x (p y z) - p (p x y) z - (p y (p x z) - p (p y x) z)) +
            (p z (p x y) - p (p z x) y - (p x (p z y) - p (p x z) y)) +
            (p y (p z x) - p (p y z) x - (p z (p y x) - p (p z y) x)) = 0 := by
          rw [h1, h2, h3, add_zero, add_zero]
        apply sub_eq_zero.mp
        rw [← hsum]
        abel }
  let M : @LieAlgebra K V _ L :=
    { toModule := hMod
      lie_smul := fun a x y => by
        change p x (a • y) - p (a • y) x = a • (p x y - p y x)
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_sub] }
  exact ⟨L, M, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
