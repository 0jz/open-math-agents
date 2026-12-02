import Mathlib

namespace OMA.S_mo_343466

open Filter Topology

structure Z2Complex (k : Type) [Field k] where
  C0 : Type
  C1 : Type
  [add0 : AddCommGroup C0]
  [add1 : AddCommGroup C1]
  [mod0 : Module k C0]
  [mod1 : Module k C1]
  d0 : C0 →ₗ[k] C1
  d1 : C1 →ₗ[k] C0
  d1_comp_d0 : d1.comp d0 = 0
  d0_comp_d1 : d0.comp d1 = 0

instance {k : Type} [Field k] (C : Z2Complex k) : AddCommGroup C.C0 := C.add0
instance {k : Type} [Field k] (C : Z2Complex k) : AddCommGroup C.C1 := C.add1
instance {k : Type} [Field k] (C : Z2Complex k) : Module k C.C0 := C.mod0
instance {k : Type} [Field k] (C : Z2Complex k) : Module k C.C1 := C.mod1

structure RPlusFiltration {k : Type} [Field k] (C : Z2Complex k) where
  F0 : ℝ → Submodule k C.C0
  F1 : ℝ → Submodule k C.C1
  mono0 : ∀ {L K}, 0 ≤ L → L ≤ K → F0 L ≤ F0 K
  mono1 : ∀ {L K}, 0 ≤ L → L ≤ K → F1 L ≤ F1 K
  sub0 : ∀ L, 0 ≤ L → (F0 L).map C.d0 ≤ F1 L
  sub1 : ∀ L, 0 ≤ L → (F1 L).map C.d1 ≤ F0 L
  proper0 : ∀ L, 0 ≤ L → Module.Finite k (F0 L)
  proper1 : ∀ L, 0 ≤ L → Module.Finite k (F1 L)
  exhaustive0 : ∀ x : C.C0, ∃ L ≥ 0, x ∈ F0 L
  exhaustive1 : ∀ y : C.C1, ∃ L ≥ 0, y ∈ F1 L

def Commensurate {k : Type} [Field k] {C C' : Z2Complex k}
    (F : RPlusFiltration C) (F' : RPlusFiltration C') : Prop :=
  ∃ (μ : ℝ) (f0 : C.C0 →ₗ[k] C'.C0) (f1 : C.C1 →ₗ[k] C'.C1)
    (g0 : C'.C0 →ₗ[k] C.C0) (g1 : C'.C1 →ₗ[k] C.C1)
    (hC0 : C.C0 →ₗ[k] C.C1) (hC1 : C.C1 →ₗ[k] C.C0) (hC'0 : C'.C0 →ₗ[k] C'.C1) (hC'1 : C'.C1 →ₗ[k] C'.C0),
    0 < μ ∧ C'.d0.comp f0 = f1.comp C.d0 ∧ C'.d1.comp f1 = f0.comp C.d1 ∧
    C.d0.comp g0 = g1.comp C'.d0 ∧ C.d1.comp g1 = g0.comp C'.d1 ∧
    LinearMap.id - g0.comp f0 = C.d1.comp hC0 + hC1.comp C.d0 ∧
    LinearMap.id - g1.comp f1 = C.d0.comp hC1 + hC0.comp C.d1 ∧
    LinearMap.id - f0.comp g0 = C'.d1.comp hC'0 + hC'1.comp C'.d0 ∧
    LinearMap.id - f1.comp g1 = C'.d0.comp hC'1 + hC'0.comp C'.d1 ∧
    (∀ L, 0 ≤ L → (F.F0 L).map f0 ≤ F'.F0 (μ * L) ∧ (F.F1 L).map f1 ≤ F'.F1 (μ * L)) ∧
    (∀ L, 0 ≤ L → (F'.F0 L).map g0 ≤ F.F0 (μ * L) ∧ (F'.F1 L).map g1 ≤ F.F1 (μ * L)) ∧
    (∀ L, 0 ≤ L → (F.F0 L).map hC0 ≤ F.F1 (μ * μ * L) ∧ (F.F1 L).map hC1 ≤ F.F0 (μ * μ * L)) ∧
    (∀ L, 0 ≤ L → (F'.F0 L).map hC'0 ≤ F'.F1 (μ * μ * L) ∧ (F'.F1 L).map hC'1 ≤ F'.F0 (μ * μ * L))

noncomputable def grEuler {k : Type} [Field k] {C : Z2Complex k} (F : RPlusFiltration C) (L : ℝ) : ℤ :=
  (Module.finrank k (F.F0 L ⧸ (⨆ K : {K : ℝ // 0 ≤ K ∧ K < L}, F.F0 K.1).comap (F.F0 L).subtype) : ℤ) -
    (Module.finrank k (F.F1 L ⧸ (⨆ K : {K : ℝ // 0 ≤ K ∧ K < L}, F.F1 K.1).comap (F.F1 L).subtype) : ℤ)

noncomputable def zeta {k : Type} [Field k] {C : Z2Complex k} (F : RPlusFiltration C) (s : ℂ) : ℂ :=
  ∑' L : Set.Ici (0 : ℝ), (grEuler F L.1 : ℂ) * Complex.exp (-(L.1 : ℂ) * s)

def HasRegEuler {k : Type} [Field k] {C : Z2Complex k} (F : RPlusFiltration C) (v : ℂ) : Prop :=
  ∃ (ζ_ext : ℂ → ℂ) (R : ℝ), MeromorphicOn ζ_ext Set.univ ∧
    (∀ s : ℂ, R < s.re → ζ_ext s = zeta F s) ∧ Tendsto ζ_ext (𝓝[≠] 0) (𝓝 v)

theorem main : ∀ (k : Type) [Field k] (C C' : Z2Complex k) (F : RPlusFiltration C) (F' : RPlusFiltration C'),
    Commensurate F F' → ∀ v v' : ℂ, HasRegEuler F v → HasRegEuler F' v' → v = v' := by sorry

end OMA.S_mo_343466
