import OMAStatements.S_mo_93538

namespace OMA.Case93538

open scoped BigOperators
universe u

abbrev K0 := CyclotomicField 8 ℚ
abbrev K := ULift.{u} K0
instance cycl0 : IsCyclotomicExtension ({8} : Set ℕ) ℚ K0 := by
  let : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 8 ℚ
instance : NumberField K0 := IsCyclotomicExtension.numberField {8} ℚ K0
instance : NumberField K.{u} := NumberField.of_ringEquiv K0 K.{u} ULift.ringEquiv.symm
instance cycl : IsCyclotomicExtension ({8} : Set ℕ) ℚ K.{u} :=
  IsCyclotomicExtension.equiv {8} ℚ K0 (ULift.algEquiv (R := ℚ) (A := K0)).symm
instance : IsAbelianGalois ℚ K.{u} := IsCyclotomicExtension.isAbelianGalois {8} ℚ K.{u}

noncomputable def z : K.{u} := IsCyclotomicExtension.zeta 8 ℚ K.{u}
lemma hz : IsPrimitiveRoot z.{u} 8 := IsCyclotomicExtension.zeta_spec 8 ℚ K.{u}

noncomputable def gal : (K.{u} ≃ₐ[ℚ] K.{u}) ≃* (ZMod 8)ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod 8 K.{u}

def u3 : (ZMod 8)ˣ := ⟨3, 3, by decide, by decide⟩
def u5 : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩
noncomputable def t : K.{u} ≃ₐ[ℚ] K.{u} := gal.symm u3
noncomputable def s : K.{u} ≃ₐ[ℚ] K.{u} := gal.symm u5

lemma aut_z (v : (ZMod 8)ˣ) : gal.{u}.symm v z = z ^ (v : ZMod 8).val := by
  have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 8 K.{u} (gal.{u}.symm v) hz.pow_eq_one
  change gal.{u}.symm v z = z ^ (↑(gal (gal.symm v)) : ZMod 8).val at h
  rwa [MulEquiv.apply_symm_apply] at h

lemma t_z : t.{u} z = z ^ 3 := aut_z u3
lemma s_z : s.{u} z = z ^ 5 := aut_z u5

lemma t_sq : t.{u} ^ 2 = 1 := by
  apply gal.injective
  rw [map_pow, map_one]
  change (gal.{u} (gal.symm u3)) ^ 2 = 1
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  decide

lemma pow_ne {a b : ℕ} (ha : a < 8) (hb : b < 8) (h : a ≠ b) : (z.{u} ^ a) ≠ z ^ b := by
  intro e
  exact h (hz.pow_inj ha hb e)

lemma t_ne : t.{u} z ≠ z := by
  intro h
  exact pow_ne (a := 3) (b := 1) (by decide) (by decide) (by decide)
    (t_z.symm.trans (h.trans (pow_one _).symm))

lemma t_ord : orderOf t.{u} = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime t_sq
  intro h
  apply t_ne
  rw [h]
  rfl

lemma norm_t : (∏ a ∈ Finset.Icc 1 (orderOf t.{u}), (t.{u} ^ a) z) = -1 := by
  have hh : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [t_ord, hh, Finset.prod_insert (by decide), Finset.prod_singleton, pow_one, t_sq, t_z]
  change z.{u} ^ 3 * z = -1
  have h4 : (z.{u} ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  have hn : z.{u} ^ 4 ≠ 1 := by
    intro h
    exact pow_ne (a := 4) (b := 0) (by decide) (by decide) (by decide) (h.trans (pow_zero _).symm)
  rw [← pow_succ]
  exact (sq_eq_one_iff.mp h4).resolve_left hn

abbrev R := NumberField.RingOfIntegers K.{u}

lemma integral_root (x : K.{u}) (hx : x ^ 8 = 1) : IsIntegral ℤ x := by
  refine ⟨Polynomial.X ^ 8 - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ (by decide : 8 ≠ 0), ?_⟩
  simp [hx]

noncomputable def rootR (x : K.{u}) (hx : x ^ 8 = 1) : R.{u} := ⟨x, integral_root x hx⟩

lemma rootR_pow (x : K.{u}) (hx : x ^ 8 = 1) : rootR x hx ^ 8 = 1 := by
  apply Subtype.ext
  exact hx

noncomputable def rootU (x : K.{u}) (hx : x ^ 8 = 1) : (R.{u})ˣ :=
  ⟨rootR x hx, rootR x hx ^ 7, by simpa only [pow_succ'] using rootR_pow x hx,
    by simpa only [pow_succ] using rootR_pow x hx⟩

def expn (i : Fin 8) : ℕ := ((show ZMod 8 from i) + 1).val
noncomputable def d (i : Fin 8) : R.{u} := ↑(rootU z hz.pow_eq_one ^ expn i : R.{u}ˣ)
noncomputable def D (i : Fin 8) : K.{u} := algebraMap R K (d i)

lemma D_pow (i : Fin 8) : D.{u} i = z ^ expn i := by
  exact map_pow (algebraMap R K) (rootR z hz.pow_eq_one) _

lemma D_zero : D.{u} 0 = z := by rw [D_pow]; exact pow_one z
lemma d_unit (i : Fin 8) : IsUnit (d.{u} i) := ⟨_, rfl⟩

lemma quotient_unit (i : Fin 8) (g : K.{u} ≃ₐ[ℚ] K.{u}) :
    ∃ v : (R.{u})ˣ, algebraMap R K (v : R) = D i / g (D i) := by
  have h1 : D.{u} i ^ 8 = 1 := by rw [D_pow, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have h2 : g (D i) ^ 8 = 1 := by rw [← map_pow, h1, map_one]
  have hh : (D i / g (D i)) ^ 8 = 1 := by rw [div_pow, h1, h2, div_one]
  exact ⟨rootU _ hh, rfl⟩

lemma adjoin_top : IntermediateField.adjoin ℚ (Set.range D.{u}) = ⊤ := by
  apply top_unique
  let L := IntermediateField.adjoin ℚ (Set.range D.{u})
  have hL : z.{u} ∈ L := by
    exact IntermediateField.subset_adjoin ℚ (S := Set.range D.{u}) ⟨0, D_zero⟩
  have ha : Algebra.adjoin ℚ ({z.{u}} : Set K) ≤ L.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hL)
  rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hz] at ha
  exact fun x _ => ha (show x ∈ (⊤ : Subalgebra ℚ K.{u}) from trivial)

def reg : (ZMod 8)ˣ →* Equiv.Perm (Fin 8) where
  toFun v := v.mulLeft
  map_one' := by ext x; change (1 : ZMod 8) * x = x; exact one_mul x
  map_mul' a b := by ext x; change ((a : ZMod 8) * b) * x = a * (b * x); exact mul_assoc _ _ _

lemma reg_inj : Function.Injective reg := by
  intro a b h
  apply Units.ext
  have he := Equiv.congr_fun h (1 : Fin 8)
  change (a : ZMod 8) * 1 = (b : ZMod 8) * 1 at he
  simpa only [mul_one] using he

def p : Equiv.Perm (Fin 8) := (Equiv.addRight (1 : ZMod 8)).trans u3.mulLeft

lemma p_spec (i : Fin 8) : D.{u} 0 * t (D i) = D (p i) := by
  rw [D_zero, D_pow, D_pow, map_pow, t_z, ← pow_mul, ← pow_succ']
  have h : (3 * expn i + 1) % 8 = expn (p i) := by
    fin_cases i <;> rfl
  rw [← h]
  set n := 3 * expn i + 1
  calc
    z ^ n = z ^ (n % 8 + 8 * (n / 8)) :=
      congrArg (fun k : ℕ => z.{u} ^ k) (Nat.mod_add_div n 8).symm
    _ = z ^ (n % 8) := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]

lemma not_gen (L : IntermediateField ℚ K.{u}) [IsGalois ℚ L] (hl : z ∈ L) :
    Subgroup.zpowers (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) L t) ≠ ⊤ := by
  classical
  intro hh
  let f := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) L
  have hf : Function.Injective f := by
    intro a b hab
    apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq ({8} : Set ℕ) ℚ K.{u}
    intro n hn _
    obtain rfl : n = 8 := Set.mem_singleton_iff.mp hn
    refine ⟨z, hz, ?_⟩
    let x : L := ⟨z, hl⟩
    have he := congrArg (fun g : L ≃ₐ[ℚ] L => ((g x : L) : K.{u})) hab
    exact (AlgEquiv.restrictNormalHom_apply L a x).symm.trans
      (he.trans (AlgEquiv.restrictNormalHom_apply L b x))
  have hs : f s ∈ Subgroup.zpowers (f t) := by rw [hh]; exact Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hs
  have hs' : s ∈ Subgroup.zpowers t := by
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, hf (by rw [map_zpow, hm])⟩
  obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hs')
  have ha' := Finset.mem_range.mp ha
  rw [t_ord] at ha'
  have he : a = 0 ∨ a = 1 := by omega
  have hv := congrArg (fun g : K.{u} ≃ₐ[ℚ] K.{u} => g z) hea
  rcases he with rfl | rfl
  · rw [pow_zero] at hv
    change z.{u} = s z at hv
    exact pow_ne (a := 1) (b := 5) (by decide) (by decide) (by decide)
      ((pow_one _).trans (hv.trans s_z))
  · rw [pow_one] at hv
    change t.{u} z = s z at hv
    rw [t_z, s_z] at hv
    exact pow_ne (a := 3) (b := 5) (by decide) (by decide) (by decide) hv

end OMA.Case93538

open OMA.Case93538

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93538.main) := by
  intro h
  obtain ⟨hg, he⟩ := h K 8 (by decide) d adjoin_top
    ⟨reg.comp gal.toMonoidHom, reg_inj.comp gal.injective⟩ quotient_unit (d_unit 0) t
    (by change t (D 0) ≠ D 0; rw [D_zero]; exact t_ne)
    (by change _ ∨ (∏ a ∈ Finset.Icc 1 (orderOf t), (t ^ a) (D 0)) = -1
        exact Or.inr (by rw [D_zero]; exact norm_t))
    ⟨p, fun i => Or.inl (p_spec i)⟩
  let := hg
  apply not_gen _ _ he
  change z ∈ IntermediateField.adjoin ℚ ({D 0} : Set K)
  rw [D_zero]
  exact IntermediateField.subset_adjoin ℚ (S := {z}) (Set.mem_singleton z)
