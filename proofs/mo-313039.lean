import OMAStatements.S_mo_313039
import Mathlib

namespace OMA.S_mo_313039.W272
open TensorProduct

variable (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V]

/-- one grouplike plus primitives -/
def PS : Type := k × V

instance : AddCommGroup (PS k V) := inferInstanceAs (AddCommGroup (k × V))
instance : Module k (PS k V) := inferInstanceAs (Module k (k × V))

def ee : PS k V := ((1 : k), (0 : V))
def ii : V →ₗ[k] PS k V := LinearMap.inr k k V
def ff : PS k V →ₗ[k] k := LinearMap.fst k k V
def ss : PS k V →ₗ[k] V := LinearMap.snd k k V

variable {k V}

lemma decomp (x : PS k V) : x = (ff k V x) • ee k V + ii k V (ss k V x) := by
  obtain ⟨a, v⟩ := x
  show (a, v) = a • ((1 : k), (0 : V)) + ((0 : k), v)
  ext <;> simp

lemma ff_ee : ff k V (ee k V) = 1 := rfl
lemma ff_ii (v : V) : ff k V (ii k V v) = 0 := rfl
lemma ss_ee : ss k V (ee k V) = 0 := rfl
lemma ss_ii (v : V) : ss k V (ii k V v) = v := rfl

variable (k V)

noncomputable def cm : PS k V →ₗ[k] PS k V ⊗[k] PS k V :=
  (ff k V).smulRight (ee k V ⊗ₜ ee k V) +
    ((TensorProduct.mk k (PS k V) (PS k V)).flip (ee k V) ∘ₗ ii k V ∘ₗ ss k V) +
    (TensorProduct.mk k (PS k V) (PS k V) (ee k V) ∘ₗ ii k V ∘ₗ ss k V)

variable {k V}

lemma cm_ee : cm k V (ee k V) = ee k V ⊗ₜ ee k V := by
  simp [cm, ff_ee, ss_ee]

lemma cm_ii (v : V) : cm k V (ii k V v) = ii k V v ⊗ₜ ee k V + ee k V ⊗ₜ ii k V v := by
  simp [cm, ff_ii, ss_ii]

variable (k V)

noncomputable instance coalgPS : Coalgebra k (PS k V) where
  comul := cm k V
  counit := ff k V
  coassoc := by
    apply LinearMap.ext
    intro x
    rw [decomp x]
    simp only [LinearMap.comp_apply, map_add, map_smul, cm_ee, cm_ii, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, add_tmul, tmul_add, LinearEquiv.coe_coe, assoc_tmul]
    abel
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    rw [decomp x]
    simp only [LinearMap.comp_apply, map_add, map_smul, cm_ee, cm_ii, LinearMap.rTensor_tmul,
      ff_ee, ff_ii, zero_tmul, TensorProduct.mk_apply, tmul_add, tmul_smul, add_zero, zero_add]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    rw [decomp x]
    simp only [LinearMap.comp_apply, map_add, map_smul, cm_ee, cm_ii, LinearMap.lTensor_tmul,
      ff_ee, ff_ii, tmul_zero, TensorProduct.mk_apply, LinearMap.flip_apply, add_tmul, smul_tmul',
      add_zero, zero_add]

variable {k V}

lemma dual_apply (f : Module.Dual k (PS k V)) (x : PS k V) :
    f x = ff k V x * f (ee k V) + f (ii k V (ss k V x)) := by
  conv_lhs => rw [decomp x]
  simp [smul_eq_mul]

lemma conv_ee (F G : WithConv (Module.Dual k (PS k V))) :
    (F * G) (ee k V) = F (ee k V) * G (ee k V) := by
  rw [LinearMap.convMul_apply]
  show LinearMap.mul' k k (TensorProduct.map F.ofConv G.ofConv (cm k V (ee k V))) = _
  rw [cm_ee]
  simp

lemma conv_ii (F G : WithConv (Module.Dual k (PS k V))) (v : V) :
    (F * G) (ii k V v) = F (ii k V v) * G (ee k V) + F (ee k V) * G (ii k V v) := by
  rw [LinearMap.convMul_apply]
  show LinearMap.mul' k k (TensorProduct.map F.ofConv G.ofConv (cm k V (ii k V v))) = _
  rw [cm_ii]
  simp


variable {W : Type} [AddCommGroup W] [Module k W]

noncomputable def mkD (c : k) (φ : Module.Dual k V) : Module.Dual k (PS k V) :=
  c • ff k V + φ ∘ₗ ss k V

lemma mkD_ee (c : k) (φ : Module.Dual k V) : mkD c φ (ee k V) = c := by
  simp [mkD, ff_ee, ss_ee]

lemma mkD_ii (c : k) (φ : Module.Dual k V) (v : V) : mkD c φ (ii k V v) = φ v := by
  simp [mkD, ff_ii, ss_ii]

lemma mkD_comp (c : k) (φ : Module.Dual k V) : mkD c φ ∘ₗ ii k V = φ := by
  ext v; simp [mkD_ii]

lemma ext' (F G : WithConv (Module.Dual k (PS k V))) (h1 : F (ee k V) = G (ee k V))
    (h2 : ∀ v, F (ii k V v) = G (ii k V v)) : F = G := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  rw [dual_apply F.ofConv x, dual_apply G.ofConv x]
  exact congrArg₂ _ (congrArg _ h1) (h2 _)

noncomputable def phi (ψ : Module.Dual k V ≃ₗ[k] Module.Dual k W)
    (F : WithConv (Module.Dual k (PS k V))) : WithConv (Module.Dual k (PS k W)) :=
  WithConv.toConv (mkD (F (ee k V)) (ψ (F.ofConv ∘ₗ ii k V)))

lemma phi_ee (ψ : Module.Dual k V ≃ₗ[k] Module.Dual k W) (F : WithConv (Module.Dual k (PS k V))) :
    phi ψ F (ee k W) = F (ee k V) := mkD_ee _ _

lemma phi_ii (ψ : Module.Dual k V ≃ₗ[k] Module.Dual k W) (F : WithConv (Module.Dual k (PS k V)))
    (w : W) : phi ψ F (ii k W w) = ψ (F.ofConv ∘ₗ ii k V) w := mkD_ii _ _ _

lemma phi_comp (ψ : Module.Dual k V ≃ₗ[k] Module.Dual k W) (F : WithConv (Module.Dual k (PS k V))) :
    (phi ψ F).ofConv ∘ₗ ii k W = ψ (F.ofConv ∘ₗ ii k V) := mkD_comp _ _

noncomputable def phiL (ψ : Module.Dual k V ≃ₗ[k] Module.Dual k W) :
    WithConv (Module.Dual k (PS k V)) ≃ₗ[k] WithConv (Module.Dual k (PS k W)) where
  toFun := phi ψ
  invFun := phi ψ.symm
  map_add' F G := by
    apply ext'
    · show phi ψ (F + G) (ee k W) = (phi ψ F).ofConv (ee k W) + (phi ψ G).ofConv (ee k W)
      rw [phi_ee]
      exact (phi_ee ψ F ▸ phi_ee ψ G ▸ rfl)
    · intro w
      show phi ψ (F + G) (ii k W w) = (phi ψ F).ofConv (ii k W w) + (phi ψ G).ofConv (ii k W w)
      rw [phi_ii]
      show ψ ((F.ofConv + G.ofConv) ∘ₗ ii k V) w = phi ψ F (ii k W w) + phi ψ G (ii k W w)
      rw [LinearMap.add_comp, map_add, phi_ii, phi_ii]
      rfl
  map_smul' c F := by
    apply ext'
    · show phi ψ (c • F) (ee k W) = c • (phi ψ F).ofConv (ee k W)
      rw [phi_ee]
      exact (phi_ee ψ F ▸ rfl)
    · intro w
      show phi ψ (c • F) (ii k W w) = c • (phi ψ F).ofConv (ii k W w)
      rw [phi_ii]
      show ψ ((c • F.ofConv) ∘ₗ ii k V) w = c • phi ψ F (ii k W w)
      rw [LinearMap.smul_comp, map_smul, phi_ii]
      rfl
  left_inv F := by
    apply ext'
    · simp only [phi_ee]
    · intro v
      rw [phi_ii, phi_comp, LinearEquiv.symm_apply_apply]; rfl
  right_inv F := by
    apply ext'
    · simp only [phi_ee]
    · intro v
      rw [phi_ii, phi_comp, LinearEquiv.apply_symm_apply]; rfl

lemma one_ee : (1 : WithConv (Module.Dual k (PS k V))) (ee k V) = 1 := by
  rw [LinearMap.convOne_apply]; rfl

lemma one_ii (v : V) : (1 : WithConv (Module.Dual k (PS k V))) (ii k V v) = 0 := by
  rw [LinearMap.convOne_apply]; rfl

lemma conv_comp (F G : WithConv (Module.Dual k (PS k V))) :
    (F * G).ofConv ∘ₗ ii k V = G (ee k V) • (F.ofConv ∘ₗ ii k V) + F (ee k V) • (G.ofConv ∘ₗ ii k V) := by
  ext v
  show (F * G) (ii k V v) = _
  rw [conv_ii]
  simp [smul_eq_mul]
  ring

noncomputable def phiA (ψ : Module.Dual k V ≃ₗ[k] Module.Dual k W) :
    WithConv (Module.Dual k (PS k V)) ≃ₐ[k] WithConv (Module.Dual k (PS k W)) :=
  AlgEquiv.ofLinearEquiv (phiL ψ) (by
    apply ext'
    · show phi ψ 1 (ee k W) = _
      rw [phi_ee, one_ee, one_ee]
    · intro w
      show phi ψ 1 (ii k W w) = _
      rw [phi_ii, one_ii]
      have : (1 : WithConv (Module.Dual k (PS k V))).ofConv ∘ₗ ii k V = 0 := by
        ext v; exact one_ii v
      rw [this, map_zero]; rfl) (by
    intro F G
    apply ext'
    · show phi ψ (F * G) (ee k W) = _
      rw [phi_ee, conv_ee, conv_ee]
      show _ = phi ψ F (ee k W) * phi ψ G (ee k W)
      rw [phi_ee, phi_ee]
    · intro w
      show phi ψ (F * G) (ii k W w) = _
      rw [phi_ii, conv_ii, conv_comp, map_add, map_smul, map_smul]
      show _ = phi ψ F (ii k W w) * phi ψ G (ee k W) + phi ψ F (ee k W) * phi ψ G (ii k W w)
      rw [phi_ii, phi_ii, phi_ee, phi_ee]
      simp [smul_eq_mul]
      ring)

end OMA.S_mo_313039.W272

namespace OMA.S_mo_313039.W272
open Cardinal

abbrev KK : Type := FractionRing (MvPolynomial (Set (Set ℕ)) ℚ)

lemma two_c_ge : ℵ₀ ≤ (2 : Cardinal) ^ Cardinal.continuum :=
  Cardinal.aleph0_le_continuum.trans (cantor _).le

lemma card_KK : Cardinal.mk KK = (2 : Cardinal) ^ Cardinal.continuum := by
  rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max, mk_set, mk_set, mk_nat,
    Cardinal.mkRat, Cardinal.two_power_aleph0]
  have h1 := two_c_ge
  rw [max_eq_right h1, max_eq_left h1]

lemma card_fun (ι : Type) (h1 : ℵ₀ ≤ Cardinal.mk ι) (h2 : Cardinal.mk ι ≤ Cardinal.continuum) :
    Cardinal.mk (ι → KK) = (2 : Cardinal) ^ Cardinal.continuum := by
  rw [mk_arrow, lift_id, lift_id, card_KK, ← power_mul]
  congr 1
  apply mul_eq_left Cardinal.aleph0_le_continuum h2
  intro h0
  rw [h0] at h1
  exact absurd h1 (not_le.mpr Cardinal.aleph0_pos)

lemma rank_dual_fs (ι : Type) (h1 : ℵ₀ ≤ Cardinal.mk ι) (h2 : Cardinal.mk ι ≤ Cardinal.continuum) :
    Module.rank KK (Module.Dual KK (ι →₀ KK)) = (2 : Cardinal) ^ Cardinal.continuum := by
  rw [rank_dual_eq_card_dual_of_aleph0_le_rank (by rw [rank_finsupp_self']; exact h1),
    ← (Finsupp.llift KK KK KK ι).toEquiv.cardinal_eq]
  exact card_fun ι h1 h2

end OMA.S_mo_313039.W272

open OMA.S_mo_313039.W272 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_313039.main := by
  have hS : Cardinal.mk (Set ℕ) = Cardinal.continuum := by
    rw [mk_set, mk_nat, Cardinal.two_power_aleph0]
  refine ⟨KK, inferInstance, ModuleCat.of KK (PS KK (ℕ →₀ KK)),
    ModuleCat.of KK (PS KK (Set ℕ →₀ KK)), coalgPS KK _, coalgPS KK _, ?_, ?_⟩
  · have hr : Module.rank KK (Module.Dual KK (ℕ →₀ KK)) =
        Module.rank KK (Module.Dual KK (Set ℕ →₀ KK)) := by
      rw [rank_dual_fs ℕ (by simp) (by simpa using Cardinal.aleph0_le_continuum),
        rank_dual_fs (Set ℕ) (by rw [hS]; exact Cardinal.aleph0_le_continuum) hS.le]
    obtain ⟨ψ⟩ := nonempty_linearEquiv_of_rank_eq hr
    exact ⟨phiA ψ⟩
  · constructor
    intro e
    have h := e.toLinearEquiv.rank_eq
    change Module.rank KK (KK × (ℕ →₀ KK)) = Module.rank KK (KK × (Set ℕ →₀ KK)) at h
    rw [rank_prod', rank_prod', rank_finsupp_self', rank_finsupp_self', hS, mk_nat,
      Module.rank_self] at h
    have h3 : (1 : Cardinal) + Cardinal.continuum = Cardinal.continuum :=
      Cardinal.add_eq_right Cardinal.aleph0_le_continuum
        (Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum)
    have h4 : (1 : Cardinal) + ℵ₀ = ℵ₀ :=
      Cardinal.add_eq_right le_rfl Cardinal.one_le_aleph0
    rw [h3, h4] at h
    exact Cardinal.aleph0_lt_continuum.ne h
