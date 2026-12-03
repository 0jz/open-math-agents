import OMAStatements.S_mo_461210
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.TietzeExtension

/-!
# Strict and Metric Flatness of the $C_0(S)$-Module $L_\infty(S, \mu)$

For a locally compact Hausdorff space $S$ and a finite regular Borel measure $\mu$ on $S$, we
give a complete intrinsic characterization of when the left Banach $C_0(S)$-module
$L_\infty(S, \mu)$ is strictly flat (equivalently, when the dual right Banach $C_0(S)$-module
$L_\infty(S, \mu)^*$ is strictly injective), resolving MathOverflow Question 461210 (posed by
Norbert) together with the open metric-flatness and topological-flatness classification problems
for $L_\infty(S, \mu)$ over $C_0(S)$ in Section 3.3 (Tables 1 and 2) of N. T. Nemesh
(`arXiv:2203.09765v1`).

In terms of the local essential multiplicity $m_\mu(s) \in \mathbb{N} \cup \{\infty\}$ ($s \in S$)
and the essential multiplicity at infinity $m_\mu(\infty) \in \mathbb{N} \cup \{\infty\}$, we prove:
* `L_\infty(S, \mu)` is strictly flat over `C_0(S)` if and only if `m_\mu(s) < \infty` for every
  `s \in S` and `m_\mu(\infty) < \infty`, which by an automatic uniform boundedness principle is
  equivalent to `\sup_{s \in S} m_\mu(s) < \infty` and `m_\mu(\infty) < \infty`, and also
  equivalent to finiteness (or uniform boundedness) of all fibers of the canonical map from the
  Gelfand spectrum of `L_\infty(S, \mu)` into the one-point compactification `S^+`, with sharp
  quantitative strict-injectivity bounds `\gamma_{\mathbb{C}}(N) \le \mathrm{inj} \le 3 N` (and
  `\le N` when `\mathrm{supp}(\mu)` is compact).
* For `\mu \ne 0`, `L_\infty(S, \mu)` is metrically flat over `C_0(S)` if and only if
  `\mathrm{supp}(\mu)` is compact and `m_\mu(s) \le 1` for all `s \in S`, equivalently the
  canonical map `C(\mathrm{supp}(\mu)) \to L_\infty(S, \mu)` is a surjective linear isometry.
* Punctured Stone-Cech spaces `\beta\mathbb{N} \setminus \{\omega_1, \dots, \omega_r\}` (`r \ge 1`)
  carry finite regular Borel probability measures with non-compact support for which
  `L_\infty(S, \mu)` is strictly flat over `C_0(S)`, refuting compact-support necessity (while
  `\sigma`-compact support restores compactness); collapsed Stone-Cech spaces realize every finite
  multiplicity `N \ge 2` without `C^*`-isomorphism to `C_0(S)`; and for first-countable spaces `S`,
  strict flatness and metric flatness both collapse to finiteness of `\mathrm{supp}(\mu)`.
-/

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ComplexConjugate ENNReal NNReal
  ZeroAtInfty

universe u

namespace Mathoverflow461210

/-! ### Public definitions -/

/-- Predicate that `act : A → F → F` makes a complex Banach space `F` a contractive left Banach
module over a complex Banach algebra `A`. -/
def IsLeftBanachModule {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (act : A → F → F) : Prop :=
  (∀ a b z, act (a + b) z = act a z + act b z) ∧
  (∀ a z w, act a (z + w) = act a z + act a w) ∧
  (∀ (c : ℂ) a z, act (c • a) z = c • act a z) ∧
  (∀ (c : ℂ) a z, act a (c • z) = c • act a z) ∧
  (∀ a b z, act (a * b) z = act a (act b z)) ∧
  (∀ a z, ‖act a z‖ ≤ ‖a‖ * ‖z‖)

/-- Predicate that `act : X → A → X` makes a complex Banach space `X` a contractive right Banach
module over a complex Banach algebra `A`. -/
def IsRightBanachModule {A X : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (act : X → A → X) : Prop :=
  (∀ x y a, act (x + y) a = act x a + act y a) ∧
  (∀ x a b, act x (a + b) = act x a + act x b) ∧
  (∀ (c : ℂ) x a, act (c • x) a = c • act x a) ∧
  (∀ (c : ℂ) x a, act x (c • a) = c • act x a) ∧
  (∀ x a b, act x (a * b) = act (act x a) b) ∧
  (∀ x a, ‖act x a‖ ≤ ‖x‖ * ‖a‖)

/-- Predicate that `act : X → A → X` makes a complex Banach space `X` a bounded (not necessarily
contractive) right Banach module over a complex Banach algebra `A`. -/
def IsBoundedRightBanachModule {A X : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (act : X → A → X) : Prop :=
  (∀ x y a, act (x + y) a = act x a + act y a) ∧
  (∀ x a b, act x (a + b) = act x a + act x b) ∧
  (∀ (c : ℂ) x a, act (c • x) a = c • act x a) ∧
  (∀ (c : ℂ) x a, act x (c • a) = c • act x a) ∧
  (∀ x a b, act x (a * b) = act (act x a) b) ∧
  (∃ K : ℝ, 0 ≤ K ∧ ∀ x a, ‖act x a‖ ≤ K * ‖x‖ * ‖a‖)

/-- A continuous linear operator `ξ : X →L[ℂ] Y` is a morphism of right Banach `A`-modules if it
intertwines the right `A`-actions. -/
def IsRightModuleMorphism {A X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (actX : X → A → X) (actY : Y → A → Y)
    (ξ : X →L[ℂ] Y) : Prop :=
  ∀ x a, ξ (actX x a) = actY (ξ x) a

/-- Projective cross-norm on the algebraic tensor product `X ⊗[ℂ] F`. -/
noncomputable def projCrossNorm (X F : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t : TensorProduct ℂ X F) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
    t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ r = ∑ i, ‖x i‖ * ‖z i‖}

/-- The `A`-balancing subspace of `X ⊗[ℂ] F`, spanned by `(x · a) ⊗ z - x ⊗ (a · z)`. -/
def balancingSubmodule {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F) :
    Submodule ℂ (TensorProduct ℂ X F) :=
  Submodule.span ℂ {t | ∃ (x : X) (a : A) (z : F),
    t = TensorProduct.tmul ℂ (actX x a) z - TensorProduct.tmul ℂ x (actF a z)}

/-- The `A`-module projective tensor seminorm on `X ⊗[ℂ] F`, i.e., the quotient of `projCrossNorm`
modulo `balancingSubmodule actX actF`. -/
noncomputable def modProjTensorNorm {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) : ℝ :=
  sInf {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)}

/-- Predicate characterizing the completed Banach module projective tensor product `X ⊗̂_A F` as a
complete normed space `T` equipped with a dense-range linear map `ι : X ⊗[ℂ] F →ₗ[ℂ] T` realizing
`modProjTensorNorm actX actF`. -/
def IsModuleProjectiveTensor {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (T : Type u) [NormedAddCommGroup T] [NormedSpace ℂ T]
    (ι : TensorProduct ℂ X F →ₗ[ℂ] T) : Prop :=
  CompleteSpace T ∧ DenseRange ι ∧ ∀ t, ‖ι t‖ = modProjTensorNorm actX actF t

/-- Strict (topological) flatness of a left Banach `A`-module `(F, actF)`: for every isometric
morphism `ξ : X → Y` of contractive right Banach `A`-modules, the induced continuous linear
operator `ξ ⊗̂_A 1_F : X ⊗̂_A F → Y ⊗̂_A F` is bounded below. -/
def IsStrictlyFlat {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
  ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
  ∃ (op : TX →L[ℂ] TY) (c : ℝ),
    (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
    0 < c ∧ ∀ u : TX, c * ‖u‖ ≤ ‖op u‖

/-- Strict flatness tested against all bounded (not necessarily contractive) right Banach
`A`-modules. -/
def IsStrictlyFlatBounded {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsBoundedRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsBoundedRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
  ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
  ∃ op : TX →L[ℂ] TY, ∃ c : ℝ,
    (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
    0 < c ∧ ∀ u : TX, c * ‖u‖ ≤ ‖op u‖

/-- Metric flatness of a left Banach `A`-module `(F, actF)`: for every isometric morphism
`ξ : X → Y` of contractive right Banach `A`-modules, the induced operator
`ξ ⊗̂_A 1_F : X ⊗̂_A F → Y ⊗̂_A F` is an isometry. -/
def IsMetricallyFlat {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
  ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
  ∃ op : TX →L[ℂ] TY,
    (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
    Isometry op

/-- Strict (topological) injectivity of a right Banach `A`-module `(J, actJ)` with extension
constant at most `C`: every bounded right `A`-module morphism `φ : X → J` extends along every
isometric morphism `ξ : X → Y` of contractive right Banach `A`-modules to `ψ : Y → J` with
`‖ψ‖ ≤ C * ‖φ‖`. -/
def IsStrictlyInjectiveWith {A J : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] (actJ : J → A → J) (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (φ : X →L[ℂ] J), IsRightModuleMorphism actX actJ φ →
    ∃ ψ : Y →L[ℂ] J, IsRightModuleMorphism actY actJ ψ ∧ ψ.comp ξ = φ ∧ ‖ψ‖ ≤ C * ‖φ‖

/-- Strict (topological) injectivity of a right Banach `A`-module `(J, actJ)`: every bounded right
`A`-module morphism `φ : X → J` extends along every isometric morphism `ξ : X → Y` of contractive
right Banach `A`-modules to a bounded right `A`-module morphism `ψ : Y → J`. -/
def IsStrictlyInjective {A J : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] (actJ : J → A → J) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (φ : X →L[ℂ] J), IsRightModuleMorphism actX actJ φ →
    ∃ ψ : Y →L[ℂ] J, IsRightModuleMorphism actY actJ ψ ∧ ψ.comp ξ = φ

/-- Metric injectivity of a right Banach `A`-module `(J, actJ)`: norm-preserving extension
(`C = 1`). -/
def IsMetricallyInjective {A J : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] (actJ : J → A → J) : Prop :=
  IsStrictlyInjectiveWith actJ 1

/-- Optimal uniform extension constant `inj_A(J)` of a strictly injective right Banach
`A`-module. -/
noncomputable def strictInjectivityConst {A J : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] (actJ : J → A → J) : ℝ :=
  sInf {C : ℝ | IsStrictlyInjectiveWith actJ C}

/-- Predicate that `actR` is the canonical dual right `A`-action `(φ · a)(z) = φ(a · z)` on the
topological dual `StrongDual ℂ F` of a left Banach `A`-module `(F, actF)`. -/
def IsDualRightAction {A F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (actF : A → F → F) (actR : StrongDual ℂ F → A → StrongDual ℂ F) : Prop :=
  ∀ (φ : StrongDual ℂ F) (a : A) (z : F), actR φ a z = φ (actF a z)

/-- Strict injectivity of the dual right Banach `A`-module `F*`. -/
def IsStrictlyInjectiveDual {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∃ actR : StrongDual ℂ F → A → StrongDual ℂ F,
    IsDualRightAction actF actR ∧ IsRightBanachModule actR ∧ IsStrictlyInjective actR

/-- Metric injectivity of the dual right Banach `A`-module `F*`. -/
def IsMetricallyInjectiveDual {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∃ actR : StrongDual ℂ F → A → StrongDual ℂ F,
    IsDualRightAction actF actR ∧ IsRightBanachModule actR ∧ IsMetricallyInjective actR

/-- Optimal uniform extension constant `inj_A(F*)` of the dual right Banach `A`-module `F*`. -/
noncomputable def dualStrictInjectivityConst {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : ℝ :=
  sInf {C : ℝ | ∃ actR : StrongDual ℂ F → A → StrongDual ℂ F,
    IsDualRightAction actF actR ∧ IsRightBanachModule actR ∧ IsStrictlyInjectiveWith actR C}

/-- Canonical evaluation of `f ∈ C₀(S, ℂ)` on the one-point compactification `OnePoint S`, mapping
the point at infinity to `0`. -/
noncomputable def onePointEval {S : Type u} [TopologicalSpace S] (f : C₀(S, ℂ)) : OnePoint S → ℂ
  | none => 0
  | some s => f s

/-- Pointwise left Banach `C₀(S, ℂ)`-module action on `L_∞(S, μ) = Lp ℂ ∞ μ`. -/
noncomputable def c0LinftyAction {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ) : Lp ℂ ∞ μ :=
  (BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp f.toBCF • g

/-- Pullback left Banach `C₀(S, ℂ)`-module action on `C(Ω, ℂ)` along a continuous map
`π : C(Ω, OnePoint S)`. -/
noncomputable def c0PullbackAction {S Ω : Type u} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace Ω] (π : C(Ω, OnePoint S)) (f : C₀(S, ℂ)) (h : C(Ω, ℂ)) : C(Ω, ℂ) :=
  (OnePoint.continuousMapMk f.toContinuousMap 0
    (@coclosedCompact_eq_cocompact S _ _ ▸ zero_at_infty f)).comp π * h

/-- Predicate that a point `s ∈ S` has local essential `μ`-multiplicity at least `n`: there exist
`n` pairwise disjoint measurable subsets of `S` each having positive `μ`-measure in every open
neighborhood of `s`. -/
def HasMultiplicityAtLeast {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (s : S) (n : ℕ) : Prop :=
  ∃ E : Fin n → Set S,
    (∀ j, MeasurableSet (E j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    ∀ j (U : Set S), IsOpen U → s ∈ U → 0 < μ (E j ∩ U)

/-- Local essential multiplicity `m_μ(s) ∈ ℕ∞` of `μ` at `s ∈ S`. -/
noncomputable def essentialMultiplicity {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (s : S) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ n : ℕ, m = n ∧ HasMultiplicityAtLeast μ s n}

/-- Predicate that `μ` has essential multiplicity at least `n` at infinity: there exist `n`
pairwise disjoint measurable subsets of `S` each retaining positive `μ`-measure outside every
compact subset of `S`. -/
def HasInftyMultiplicityAtLeast {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (n : ℕ) : Prop :=
  ∃ E : Fin n → Set S,
    (∀ j, MeasurableSet (E j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    ∀ j (L : Set S), IsCompact L → 0 < μ (E j \ L)

/-- Essential multiplicity `m_μ(∞) ∈ ℕ∞` of `μ` at infinity. -/
noncomputable def essentialMultiplicityAtInfty {S : Type u} [TopologicalSpace S]
    [MeasurableSpace S] (μ : Measure S) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ n : ℕ, m = n ∧ HasInftyMultiplicityAtLeast μ n}

/-- The Gelfand character spectrum of the commutative Banach algebra `L_∞(S, μ)`, realized inside
`StrongDual ℂ (Lp ℂ ∞ μ)` as the set of nonzero multiplicative continuous linear functionals. -/
def linftySpectrum {S : Type u} [MeasurableSpace S] (μ : Measure S) :
    Set (StrongDual ℂ (Lp ℂ ∞ μ)) :=
  {ω | ω ≠ 0 ∧ ∀ g₁ g₂ : Lp ℂ ∞ μ, ω (g₁ • g₂) = ω g₁ * ω g₂}

/-- The fiber over `p ∈ OnePoint S` of the canonical projection from `linftySpectrum μ` to the
one-point compactification `S^+`. -/
def linftyGelfandFiber {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) (p : OnePoint S) :
    Set (StrongDual ℂ (Lp ℂ ∞ μ)) :=
  {ω ∈ linftySpectrum μ |
    ∀ (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ), ω (c0LinftyAction μ f g) = onePointEval f p * ω g}

/-- The Rutovitz complex projection constant `γ_ℂ(n)` of `ℓ_1^n(ℂ)`, equal to the Steinhaus mean
`∫_{[0, 1]^n} ‖∑_{j < n} exp(2π i θ_j)‖ dθ`. -/
noncomputable def rutovitzConst (n : ℕ) : ℝ :=
  ∫ θ : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1),
    ‖∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ))‖

/-! ### Section 1: Completed module projective tensor product and strict flatness/injectivity -/

private noncomputable def leftActCLM {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F} (hF : IsLeftBanachModule actF)
    (a : A) : F →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := actF a
      map_add' := hF.2.1 a
      map_smul' := fun c z => hF.2.2.2.1 c a z }
    ‖a‖ (hF.2.2.2.2.2 a)

private noncomputable def dualAct {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F} (hF : IsLeftBanachModule actF)
    (φ : StrongDual ℂ F) (a : A) : StrongDual ℂ F :=
  φ.comp (leftActCLM hF a)

private lemma dualAct_isDual {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F} (hF : IsLeftBanachModule actF) :
    IsDualRightAction actF (dualAct hF) :=
  fun _ _ _ => rfl

private lemma dualAct_unique {A F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {actF : A → F → F} {actR₁ actR₂ : StrongDual ℂ F → A → StrongDual ℂ F}
    (h₁ : IsDualRightAction actF actR₁) (h₂ : IsDualRightAction actF actR₂) :
    actR₁ = actR₂ := by
  funext φ a
  ext z
  rw [h₁, h₂]

private lemma dualAct_isRightBanachModule {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F} (hF : IsLeftBanachModule actF) :
    IsRightBanachModule (dualAct hF) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ ψ a; ext z; rfl
  · intro φ a b; ext z; change φ (actF (a + b) z) = φ (actF a z) + φ (actF b z)
    rw [hF.1, map_add]
  · intro c φ a; ext z; rfl
  · intro c φ a; ext z; change φ (actF (c • a) z) = c • φ (actF a z)
    rw [hF.2.2.1, map_smul]
  · intro φ a b; ext z; change φ (actF (a * b) z) = φ (actF a (actF b z))
    rw [hF.2.2.2.2.1]
  · intro φ a
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg φ) (norm_nonneg a)) fun z => ?_
    calc ‖φ (actF a z)‖ ≤ ‖φ‖ * ‖actF a z‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * (‖a‖ * ‖z‖) := mul_le_mul_of_nonneg_left (hF.2.2.2.2.2 a z) (norm_nonneg φ)
      _ = ‖φ‖ * ‖a‖ * ‖z‖ := (mul_assoc _ _ _).symm

private def projRepSet (X F : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t : TensorProduct ℂ X F) : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
    t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ r = ∑ i, ‖x i‖ * ‖z i‖}

private lemma projRepSet_nonempty (X F : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t : TensorProduct ℂ X F) :
    (projRepSet X F t).Nonempty := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp, by simp⟩
  · intro x z
    exact ⟨‖x‖ * ‖z‖, 1, fun _ => x, fun _ => z, by simp, by simp⟩
  · rintro t₁ t₂ ⟨r₁, n₁, x₁, z₁, ht₁, hr₁⟩ ⟨r₂, n₂, x₂, z₂, ht₂, hr₂⟩
    refine ⟨r₁ + r₂, n₁ + n₂, Fin.addCases x₁ x₂, Fin.addCases z₁ z₂, ?_, ?_⟩
    · simp [Fin.sum_univ_add, ht₁, ht₂]
    · simp [Fin.sum_univ_add, hr₁, hr₂]

private lemma projRepSet_bddBelow (X F : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t : TensorProduct ℂ X F) :
    BddBelow (projRepSet X F t) := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, x, z, _, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma projCrossNorm_nonneg (X F : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t : TensorProduct ℂ X F) :
    0 ≤ projCrossNorm X F t :=
  le_csInf (projRepSet_nonempty X F t) fun _ ⟨_, _, _, _, hr⟩ =>
    hr ▸ Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma projCrossNorm_zero (X F : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    projCrossNorm X F 0 = 0 :=
  le_antisymm
    (csInf_le (projRepSet_bddBelow X F 0) ⟨0, Fin.elim0, Fin.elim0, by simp, by simp⟩)
    (projCrossNorm_nonneg X F 0)

private lemma projCrossNorm_tmul_le {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (x : X) (z : F) :
    projCrossNorm X F (TensorProduct.tmul ℂ x z) ≤ ‖x‖ * ‖z‖ :=
  csInf_le (projRepSet_bddBelow X F _) ⟨1, fun _ => x, fun _ => z, by simp, by simp⟩

private lemma exists_projRep_lt {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t : TensorProduct ℂ X F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
      t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧
      ∑ i, ‖x i‖ * ‖z i‖ < projCrossNorm X F t + ε := by
  obtain ⟨r, ⟨n, x, z, ht, rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt (projRepSet_nonempty X F t) (lt_add_of_pos_right _ hε)
  exact ⟨n, x, z, ht, hr⟩

private lemma projCrossNorm_add_le {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t₁ t₂ : TensorProduct ℂ X F) :
    projCrossNorm X F (t₁ + t₂) ≤ projCrossNorm X F t₁ + projCrossNorm X F t₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨n₁, x₁, z₁, ht₁, hr₁⟩ := exists_projRep_lt t₁ hε2
  obtain ⟨n₂, x₂, z₂, ht₂, hr₂⟩ := exists_projRep_lt t₂ hε2
  have hmem : (∑ i, ‖x₁ i‖ * ‖z₁ i‖) + (∑ i, ‖x₂ i‖ * ‖z₂ i‖) ∈ projRepSet X F (t₁ + t₂) := by
    refine ⟨n₁ + n₂, Fin.addCases x₁ x₂, Fin.addCases z₁ z₂, ?_, ?_⟩
    · simp [Fin.sum_univ_add, ht₁, ht₂]
    · simp [Fin.sum_univ_add]
  have hle := csInf_le (projRepSet_bddBelow X F (t₁ + t₂)) hmem
  exact (hle.trans (add_lt_add hr₁ hr₂).le).trans_eq (by ring)

private lemma projCrossNorm_smul_le {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (t : TensorProduct ℂ X F) :
    projCrossNorm X F (c • t) ≤ ‖c‖ * projCrossNorm X F t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (‖c‖ + 1) := div_pos hε (by positivity)
  obtain ⟨n, x, z, ht, hr⟩ := exists_projRep_lt t hδ
  have hmem : (∑ i, ‖c • x i‖ * ‖z i‖) ∈ projRepSet X F (c • t) := by
    refine ⟨n, fun i => c • x i, z, ?_, rfl⟩
    rw [ht, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul' c (x i) (z i)).symm
  have hsum : (∑ i, ‖c • x i‖ * ‖z i‖) = ‖c‖ * ∑ i, ‖x i‖ * ‖z i‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, mul_assoc]
  have hle : projCrossNorm X F (c • t) ≤ ‖c‖ * (projCrossNorm X F t + ε / (‖c‖ + 1)) := by
    refine (csInf_le (projRepSet_bddBelow X F (c • t)) hmem).trans ?_
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hr.le (norm_nonneg c)
  have hfrac : ‖c‖ * (ε / (‖c‖ + 1)) ≤ ε := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg c])
  linarith

private lemma projCrossNorm_smul {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (t : TensorProduct ℂ X F) :
    projCrossNorm X F (c • t) = ‖c‖ * projCrossNorm X F t := by
  by_cases hc : c = 0
  · simp [hc, projCrossNorm_zero]
  · refine le_antisymm (projCrossNorm_smul_le c t) ?_
    have h := projCrossNorm_smul_le c⁻¹ (c • t)
    rw [inv_smul_smul₀ hc, norm_inv] at h
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp h

private lemma modProjSet_nonempty {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) :
    {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)}.Nonempty :=
  ⟨projCrossNorm X F (t - 0), 0, Submodule.zero_mem _, rfl⟩

private lemma modProjSet_bddBelow {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) :
    BddBelow {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨b, _, rfl⟩
  exact projCrossNorm_nonneg X F (t - b)

private lemma modProjTensorNorm_le_proj {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) :
    modProjTensorNorm actX actF t ≤ projCrossNorm X F t :=
  csInf_le (modProjSet_bddBelow actX actF t) ⟨0, Submodule.zero_mem _, by simp⟩

private lemma modProjTensorNorm_tmul_le {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (x : X) (z : F) :
    modProjTensorNorm actX actF (TensorProduct.tmul ℂ x z) ≤ ‖x‖ * ‖z‖ :=
  (modProjTensorNorm_le_proj actX actF _).trans (projCrossNorm_tmul_le x z)

private lemma modProjTensorNorm_nonneg {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) :
    0 ≤ modProjTensorNorm actX actF t :=
  le_csInf (modProjSet_nonempty actX actF t) fun _ ⟨b, _, hr⟩ =>
    hr ▸ projCrossNorm_nonneg X F (t - b)

private lemma modProjTensorNorm_eq_zero_of_mem {A X F : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X)
    (actF : A → F → F) {b : TensorProduct ℂ X F} (hb : b ∈ balancingSubmodule actX actF) :
    modProjTensorNorm actX actF b = 0 :=
  le_antisymm
    (csInf_le (modProjSet_bddBelow actX actF b) ⟨b, hb, by simp [projCrossNorm_zero]⟩)
    (modProjTensorNorm_nonneg actX actF b)

private lemma modProjTensorNorm_zero {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F) :
    modProjTensorNorm actX actF 0 = 0 :=
  modProjTensorNorm_eq_zero_of_mem actX actF (Submodule.zero_mem _)

private lemma exists_modProjRep_lt {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ balancingSubmodule actX actF,
      ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
        t - b = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧
        ∑ i, ‖x i‖ * ‖z i‖ < modProjTensorNorm actX actF t + ε := by
  obtain ⟨r, ⟨b, hb, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
    (modProjSet_nonempty actX actF t) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨n, x, z, ht, hsum⟩ := exists_projRep_lt (t - b) (half_pos hε)
  change projCrossNorm X F (t - b) < modProjTensorNorm actX actF t + ε / 2 at hr
  exact ⟨b, hb, n, x, z, ht, by linarith⟩

private lemma modProjTensorNorm_add_le {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t₁ t₂ : TensorProduct ℂ X F) :
    modProjTensorNorm actX actF (t₁ + t₂) ≤
      modProjTensorNorm actX actF t₁ + modProjTensorNorm actX actF t₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨b₁, hb₁, rfl⟩, hr₁⟩ := exists_lt_of_csInf_lt
    (modProjSet_nonempty actX actF t₁) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨_, ⟨b₂, hb₂, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt
    (modProjSet_nonempty actX actF t₂) (lt_add_of_pos_right _ (half_pos hε))
  have hle : modProjTensorNorm actX actF (t₁ + t₂) ≤
      projCrossNorm X F ((t₁ + t₂) - (b₁ + b₂)) :=
    csInf_le (modProjSet_bddBelow actX actF _) ⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, rfl⟩
  have heq : (t₁ + t₂) - (b₁ + b₂) = (t₁ - b₁) + (t₂ - b₂) := add_sub_add_comm t₁ t₂ b₁ b₂
  rw [heq] at hle
  change projCrossNorm X F (t₁ - b₁) < modProjTensorNorm actX actF t₁ + ε / 2 at hr₁
  change projCrossNorm X F (t₂ - b₂) < modProjTensorNorm actX actF t₂ + ε / 2 at hr₂
  have htr := (hle.trans (projCrossNorm_add_le _ _)).trans (add_lt_add hr₁ hr₂).le
  linarith

private lemma modProjTensorNorm_smul {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (c : ℂ) (t : TensorProduct ℂ X F) :
    modProjTensorNorm actX actF (c • t) = ‖c‖ * modProjTensorNorm actX actF t := by
  have hle : ∀ (d : ℂ) (s : TensorProduct ℂ X F),
      modProjTensorNorm actX actF (d • s) ≤ ‖d‖ * modProjTensorNorm actX actF s := by
    intro d s
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / (‖d‖ + 1) := div_pos hε (by positivity)
    obtain ⟨_, ⟨b, hb, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
      (modProjSet_nonempty actX actF s) (lt_add_of_pos_right _ hδ)
    have h1 : modProjTensorNorm actX actF (d • s) ≤ projCrossNorm X F (d • s - d • b) :=
      csInf_le (modProjSet_bddBelow actX actF _) ⟨d • b, Submodule.smul_mem _ d hb, rfl⟩
    rw [← smul_sub, projCrossNorm_smul] at h1
    have h2 : ‖d‖ * projCrossNorm X F (s - b) ≤ ‖d‖ * (modProjTensorNorm actX actF s +
        ε / (‖d‖ + 1)) := mul_le_mul_of_nonneg_left hr.le (norm_nonneg d)
    have hfrac : ‖d‖ * (ε / (‖d‖ + 1)) ≤ ε := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg d])
    linarith
  by_cases hc : c = 0
  · simp [hc, modProjTensorNorm_zero]
  · refine le_antisymm (hle c t) ?_
    have h := hle c⁻¹ (c • t)
    rw [inv_smul_smul₀ hc, norm_inv] at h
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp h

private def modProjKer {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F) :
    Submodule ℂ (TensorProduct ℂ X F) where
  carrier := {t | modProjTensorNorm actX actF t = 0}
  zero_mem' := modProjTensorNorm_zero actX actF
  add_mem' {s t} hs ht := le_antisymm
    ((modProjTensorNorm_add_le actX actF s t).trans (by
      change modProjTensorNorm actX actF s = 0 at hs
      change modProjTensorNorm actX actF t = 0 at ht
      simp [hs, ht]))
    (modProjTensorNorm_nonneg actX actF _)
  smul_mem' c s hs := by
    change modProjTensorNorm actX actF s = 0 at hs
    change modProjTensorNorm actX actF (c • s) = 0
    rw [modProjTensorNorm_smul, hs, mul_zero]

private lemma modProjTensorNorm_eq_of_sub {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    {s t : TensorProduct ℂ X F} (h : s - t ∈ modProjKer actX actF) :
    modProjTensorNorm actX actF s = modProjTensorNorm actX actF t := by
  have hs : modProjTensorNorm actX actF s ≤ modProjTensorNorm actX actF t := by
    have h1 := modProjTensorNorm_add_le actX actF (s - t) t
    rw [sub_add_cancel, show modProjTensorNorm actX actF (s - t) = 0 from h, zero_add] at h1
    exact h1
  have ht : modProjTensorNorm actX actF t ≤ modProjTensorNorm actX actF s := by
    have hneg : modProjTensorNorm actX actF (t - s) = 0 := by
      have : t - s = (-1 : ℂ) • (s - t) := by simp
      rw [this, modProjTensorNorm_smul, show modProjTensorNorm actX actF (s - t) = 0 from h,
        mul_zero]
    have h1 := modProjTensorNorm_add_le actX actF (t - s) s
    rw [sub_add_cancel, hneg, zero_add] at h1
    exact h1
  exact le_antisymm hs ht

private structure ModProjQuot {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F) : Type u where
  val : TensorProduct ℂ X F ⧸ modProjKer actX actF

private noncomputable def modProjQuotNorm {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (q : ModProjQuot actX actF) : ℝ :=
  Quotient.liftOn' q.val (modProjTensorNorm actX actF) fun _ _ h =>
    modProjTensorNorm_eq_of_sub actX actF ((Submodule.quotientRel_def _).mp h)

private noncomputable instance {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F) :
    NormedAddCommGroup (ModProjQuot actX actF) where
  zero := ⟨0⟩
  add p q := ⟨p.val + q.val⟩
  neg p := ⟨-p.val⟩
  sub p q := ⟨p.val - q.val⟩
  nsmul n p := ⟨n • p.val⟩
  zsmul n p := ⟨n • p.val⟩
  add_assoc a b c := congrArg ModProjQuot.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg ModProjQuot.mk (zero_add a.val)
  add_zero a := congrArg ModProjQuot.mk (add_zero a.val)
  add_comm a b := congrArg ModProjQuot.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg ModProjQuot.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg ModProjQuot.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg ModProjQuot.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg ModProjQuot.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg ModProjQuot.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg ModProjQuot.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg ModProjQuot.mk (SubNegMonoid.zsmul_neg' n a.val)
  norm := modProjQuotNorm actX actF
  dist p q := modProjQuotNorm actX actF ⟨p.val - q.val⟩
  dist_self p := by
    cases p with | mk v =>
    refine Quotient.inductionOn' v fun t => ?_
    change modProjTensorNorm actX actF (t - t) = 0
    rw [sub_self, modProjTensorNorm_zero]
  dist_comm p q := by
    cases p with | mk v => cases q with | mk w =>
    refine Quotient.inductionOn₂' v w fun s t => ?_
    change modProjTensorNorm actX actF (s - t) = modProjTensorNorm actX actF (t - s)
    have : s - t = (-1 : ℂ) • (t - s) := by simp
    rw [this, modProjTensorNorm_smul, norm_neg, norm_one, one_mul]
  dist_triangle p q r := by
    cases p with | mk u => cases q with | mk v => cases r with | mk w =>
    refine Quotient.inductionOn₃' u v w fun a b c => ?_
    change modProjTensorNorm actX actF (a - c) ≤
      modProjTensorNorm actX actF (a - b) + modProjTensorNorm actX actF (b - c)
    rw [show a - c = (a - b) + (b - c) by abel]
    exact modProjTensorNorm_add_le actX actF _ _
  dist_eq p q := by
    cases p with | mk v => cases q with | mk w =>
    refine Quotient.inductionOn₂' v w fun s t => ?_
    change modProjTensorNorm actX actF (s - t) = modProjTensorNorm actX actF (-s + t)
    rw [show s - t = (-1 : ℂ) • (-s + t) by simp; abel,
      modProjTensorNorm_smul, norm_neg, norm_one, one_mul]
  eq_of_dist_eq_zero {p q} h := by
    cases p with | mk v => cases q with | mk w =>
    congr 1
    refine Quotient.inductionOn₂' v w (fun s t (hst : modProjTensorNorm actX actF (s - t) = 0) =>
      (Submodule.Quotient.eq _).mpr hst) h

private noncomputable instance {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F) :
    NormedSpace ℂ (ModProjQuot actX actF) where
  smul c p := ⟨c • p.val⟩
  one_smul p := by cases p; change ModProjQuot.mk ((1 : ℂ) • _) = _; simp
  mul_smul c d p := by
    cases p; change ModProjQuot.mk ((c * d) • _) = ModProjQuot.mk (c • d • _); simp [mul_smul]
  smul_zero c := by change ModProjQuot.mk (c • (0 : _)) = ⟨0⟩; simp
  smul_add c p q := by
    cases p; cases q
    change ModProjQuot.mk (c • (_ + _)) = ModProjQuot.mk (c • _ + c • _); simp [smul_add]
  add_smul c d p := by
    cases p
    change ModProjQuot.mk ((c + d) • _) = ModProjQuot.mk (c • _ + d • _); simp [add_smul]
  zero_smul p := by cases p; change ModProjQuot.mk ((0 : ℂ) • _) = ⟨0⟩; simp
  norm_smul_le c p := by
    cases p with | mk v =>
    refine Quotient.inductionOn' v fun t => ?_
    exact (modProjTensorNorm_smul actX actF c t).le

private noncomputable def canonicalModProjInclusion {A X F : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (actX : X → A → X) (actF : A → F → F) :
    TensorProduct ℂ X F →ₗ[ℂ] UniformSpace.Completion (ModProjQuot actX actF) where
  toFun t := (ModProjQuot.mk (Submodule.Quotient.mk t) : ModProjQuot actX actF)
  map_add' s t := by
    rw [← UniformSpace.Completion.coe_add]; rfl
  map_smul' c t := by
    rw [← UniformSpace.Completion.coe_smul]; rfl

private lemma canonical_isModuleProjectiveTensor {A X F : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (actX : X → A → X) (actF : A → F → F) :
    IsModuleProjectiveTensor actX actF (UniformSpace.Completion (ModProjQuot actX actF))
      (canonicalModProjInclusion actX actF) := by
  refine ⟨inferInstance, ?_, fun t => ?_⟩
  · have hsurj : Surjective (fun t : TensorProduct ℂ X F =>
        (ModProjQuot.mk (Submodule.Quotient.mk t) : ModProjQuot actX actF)) := by
      rintro ⟨q⟩
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨t, rfl⟩
    exact UniformSpace.Completion.denseRange_coe.comp hsurj.denseRange
      (UniformSpace.Completion.continuous_coe _)
  · change ‖((ModProjQuot.mk (Submodule.Quotient.mk t) : ModProjQuot actX actF) :
        UniformSpace.Completion (ModProjQuot actX actF))‖ = _
    rw [UniformSpace.Completion.norm_coe]
    rfl

private lemma rTensor_mem_balancing {A X Y F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {actX : X → A → X} {actY : Y → A → Y} (actF : A → F → F) {ξ : X →L[ℂ] Y}
    (hξ : IsRightModuleMorphism actX actY ξ) {b : TensorProduct ℂ X F}
    (hb : b ∈ balancingSubmodule actX actF) :
    LinearMap.rTensor F ξ.toLinearMap b ∈ balancingSubmodule actY actF := by
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu => by rw [map_smul]; exact Submodule.smul_mem _ c hu) hb
  rintro _ ⟨x, a, z, rfl⟩
  rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
  change TensorProduct.tmul ℂ (ξ (actX x a)) z - TensorProduct.tmul ℂ (ξ x) (actF a z) ∈ _
  rw [hξ x a]
  exact Submodule.subset_span ⟨ξ x, a, z, rfl⟩

private lemma modProjTensorNorm_rTensor_le {A X Y F : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {actX : X → A → X} {actY : Y → A → Y} (actF : A → F → F)
    {ξ : X →L[ℂ] Y} (hξ : IsRightModuleMorphism actX actY ξ) (t : TensorProduct ℂ X F) :
    modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) ≤
      ‖ξ‖ * modProjTensorNorm actX actF t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (‖ξ‖ + 1) := div_pos hε (by positivity)
  obtain ⟨b, hb, n, x, z, htb, hsum⟩ := exists_modProjRep_lt actX actF t hδ
  have hb' := rTensor_mem_balancing actF hξ hb
  have h1 : modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) ≤
      projCrossNorm Y F (LinearMap.rTensor F ξ.toLinearMap t -
        LinearMap.rTensor F ξ.toLinearMap b) :=
    csInf_le (modProjSet_bddBelow actY actF _) ⟨_, hb', rfl⟩
  have hrep : LinearMap.rTensor F ξ.toLinearMap t - LinearMap.rTensor F ξ.toLinearMap b =
      ∑ i, TensorProduct.tmul ℂ (ξ (x i)) (z i) := by
    rw [← map_sub, htb, map_sum]
    refine Finset.sum_congr rfl fun i _ => LinearMap.rTensor_tmul F ξ.toLinearMap (z i) (x i)
  have h2 : projCrossNorm Y F (LinearMap.rTensor F ξ.toLinearMap t -
      LinearMap.rTensor F ξ.toLinearMap b) ≤ ∑ i, ‖ξ (x i)‖ * ‖z i‖ :=
    csInf_le (projRepSet_bddBelow Y F _) ⟨n, fun i => ξ (x i), z, hrep, rfl⟩
  have h3 : (∑ i, ‖ξ (x i)‖ * ‖z i‖) ≤ ‖ξ‖ * ∑ i, ‖x i‖ * ‖z i‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ξ.le_opNorm (x i)) (norm_nonneg (z i))
  have h4 : ‖ξ‖ * ∑ i, ‖x i‖ * ‖z i‖ ≤
      ‖ξ‖ * (modProjTensorNorm actX actF t + ε / (‖ξ‖ + 1)) :=
    mul_le_mul_of_nonneg_left hsum.le (norm_nonneg ξ)
  have hfrac : ‖ξ‖ * (ε / (‖ξ‖ + 1)) ≤ ε := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg ξ])
  linarith

private lemma exists_unique_induced_operator {V TX TY : Type u} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup TX] [NormedSpace ℂ TX] [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    (ιX : V →ₗ[ℂ] TX) (hDense : DenseRange ιX) (g : V →ₗ[ℂ] TY) [CompleteSpace TY]
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ v, ‖g v‖ ≤ K * ‖ιX v‖) :
    ∃! op : TX →L[ℂ] TY, (∀ v, op (ιX v) = g v) ∧ ‖op‖ ≤ K := by
  let S : Submodule ℂ TX := LinearMap.range ιX
  have hwell : ∀ u : S, ∀ v₁ v₂ : V, ιX v₁ = u.1 → ιX v₂ = u.1 → g v₁ = g v₂ := by
    intro u v₁ v₂ h₁ h₂
    have h0 : ‖g (v₁ - v₂)‖ ≤ K * ‖ιX (v₁ - v₂)‖ := hbound (v₁ - v₂)
    rw [map_sub g, map_sub ιX, h₁, h₂, sub_self, norm_zero, mul_zero, norm_le_zero_iff,
      sub_eq_zero] at h0
    exact h0
  let g₀lin : S →ₗ[ℂ] TY :=
    { toFun := fun u => g u.2.choose
      map_add' := fun u₁ u₂ => by
        have h : ιX (u₁.2.choose + u₂.2.choose) = (u₁ + u₂).1 := by
          rw [map_add, u₁.2.choose_spec, u₂.2.choose_spec]; rfl
        rw [hwell (u₁ + u₂) _ _ (u₁ + u₂).2.choose_spec h, map_add]
      map_smul' := fun c u => by
        have h : ιX (c • u.2.choose) = (c • u).1 := by
          rw [map_smul, u.2.choose_spec]; rfl
        rw [hwell (c • u) _ _ (c • u).2.choose_spec h, map_smul]; rfl }
  have hg₀_apply : ∀ v : V, g₀lin ⟨ιX v, ⟨v, rfl⟩⟩ = g v := fun v =>
    hwell ⟨ιX v, ⟨v, rfl⟩⟩ _ v (⟨ιX v, ⟨v, rfl⟩⟩ : S).2.choose_spec rfl
  let g₀ : S →L[ℂ] TY := LinearMap.mkContinuous g₀lin K fun u => by
    have hv := u.2.choose_spec
    calc ‖g₀lin u‖ = ‖g u.2.choose‖ := rfl
      _ ≤ K * ‖ιX u.2.choose‖ := hbound _
      _ = K * ‖u‖ := by rw [hv]; rfl
  have hpick : ∀ u : TX, ∃ seq : ℕ → V, Tendsto (fun n => ιX (seq n)) atTop (𝓝 u) := fun u => by
    have h : ∀ n : ℕ, ∃ v : V, dist u (ιX v) < ((n : ℝ) + 1)⁻¹ := fun n => by
      obtain ⟨_, ⟨v, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hDense u) ((n : ℝ) + 1)⁻¹
        (inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      exact ⟨v, hd⟩
    choose seq hseq using h
    refine ⟨seq, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn => by
      rw [dist_comm]; refine (hseq n).trans (inv_lt_of_inv_lt₀ hε (hN.trans_le ?_))
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith⟩
  have hex_lim : ∀ u : TX, ∃ y : TY,
      ∀ seq : ℕ → V, Tendsto (fun n => ιX (seq n)) atTop (𝓝 u) →
        Tendsto (fun n => g (seq n)) atTop (𝓝 y) := fun u => by
    obtain ⟨v₀, hv₀_t⟩ := hpick u
    have hcau : CauchySeq (fun n => g (v₀ n)) := Metric.cauchySeq_iff.mpr fun ε hε => by
      have hK1 : 0 < K + 1 := by linarith
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv₀_t.cauchySeq (ε / (K + 1)) (div_pos hε hK1)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← map_sub]
      have hdmn : ‖ιX (v₀ m - v₀ n)‖ ≤ ε / (K + 1) := by
        rw [map_sub, ← dist_eq_norm]; exact (hN m hm n hn).le
      have h1 : ‖g (v₀ m - v₀ n)‖ ≤ K * (ε / (K + 1)) :=
        (hbound _).trans (mul_le_mul_of_nonneg_left hdmn hK)
      have h2 : K * (ε / (K + 1)) < ε := by rw [← mul_div_assoc, div_lt_iff₀ hK1]; nlinarith
      exact lt_of_le_of_lt h1 h2
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨y, fun seq hseq_t => Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    have hδ : 0 < ε / (2 * (K + 1)) := div_pos hε (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hseq_t.sub hv₀_t) _ hδ
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hd1 : dist (g (seq n)) (g (v₀ n)) ≤ ε / 2 := by
      rw [dist_eq_norm, ← map_sub]
      have hn1 : ‖ιX (seq n - v₀ n)‖ < ε / (2 * (K + 1)) := by
        simpa [map_sub, sub_self, dist_zero_right] using hN₁ n (le_trans (le_max_left _ _) hn)
      calc ‖g (seq n - v₀ n)‖ ≤ K * (ε / (2 * (K + 1))) :=
            (hbound _).trans (mul_le_mul_of_nonneg_left hn1.le hK)
        _ ≤ ε / 2 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    exact lt_of_le_of_lt (dist_triangle _ (g (v₀ n)) _) (by
      linarith [hN₂ n (le_trans (le_max_right _ _) hn)])
  choose opFun hopFun using hex_lim
  let op : TX →L[ℂ] TY := LinearMap.mkContinuous
    { toFun := opFun
      map_add' := fun u₁ u₂ => by
        obtain ⟨s₁, hs₁⟩ := hpick u₁; obtain ⟨s₂, hs₂⟩ := hpick u₂
        exact tendsto_nhds_unique
          (hopFun (u₁ + u₂) (fun n => s₁ n + s₂ n)
            (by simpa only [map_add] using hs₁.add hs₂))
          (by simpa only [map_add] using (hopFun u₁ s₁ hs₁).add (hopFun u₂ s₂ hs₂))
      map_smul' := fun c u => by
        obtain ⟨s₁, hs₁⟩ := hpick u
        exact tendsto_nhds_unique
          (hopFun (c • u) (fun n => c • s₁ n)
            (by simpa only [map_smul] using hs₁.const_smul c))
          (by change Tendsto _ atTop (𝓝 (c • opFun u))
              simpa only [map_smul] using (hopFun u s₁ hs₁).const_smul c) }
    K fun u => by
      obtain ⟨s₁, hs₁⟩ := hpick u
      exact le_of_tendsto_of_tendsto (hopFun u s₁ hs₁).norm (hs₁.norm.const_mul K)
        (Eventually.of_forall fun n => hbound (s₁ n))
  have hop_apply : ∀ v : V, op (ιX v) = g v := fun v =>
    tendsto_nhds_unique (hopFun (ιX v) (fun _ => v) tendsto_const_nhds) tendsto_const_nhds
  have hop_norm : ‖op‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound op hK fun u => ?_
    exact hDense.induction_on u
      (isClosed_le (continuous_norm.comp op.continuous)
        (continuous_const.mul continuous_norm))
      fun v => by rw [hop_apply v]; exact hbound v
  refine ⟨op, ⟨hop_apply, hop_norm⟩, ?_⟩
  rintro op' ⟨hop', _⟩
  exact ContinuousLinearMap.ext fun u =>
    hDense.induction_on u (isClosed_eq op'.continuous op.continuous)
      fun v => (hop' v).trans (hop_apply v).symm

private lemma lift_op_on_tensors {A X Y F TX TY : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup TX] [NormedSpace ℂ TX] [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    {actX : X → A → X} {actY : Y → A → Y} {actF : A → F → F} {ξ : X →L[ℂ] Y}
    (hξ : IsRightModuleMorphism actX actY ξ)
    {ιX : TensorProduct ℂ X F →ₗ[ℂ] TX} (hTX : IsModuleProjectiveTensor actX actF TX ιX)
    {ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY} (hTY : IsModuleProjectiveTensor actY actF TY ιY) :
    ∃ op : TX →L[ℂ] TY,
      (∀ t, op (ιX t) = ιY (LinearMap.rTensor F ξ.toLinearMap t)) ∧
      (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
      ‖op‖ ≤ ‖ξ‖ := by
  have _ : CompleteSpace TY := hTY.1
  obtain ⟨op, ⟨hop, hnorm⟩, _⟩ := exists_unique_induced_operator ιX hTX.2.1
    (ιY.comp (LinearMap.rTensor F ξ.toLinearMap)) (norm_nonneg ξ) fun t => by
      rw [LinearMap.comp_apply, hTY.2.2, hTX.2.2]
      exact modProjTensorNorm_rTensor_le actF hξ t
  exact ⟨op, hop, fun x z => hop (TensorProduct.tmul ℂ x z), hnorm⟩

/-- Existence and functoriality of the completed Banach module projective tensor product `X ⊗̂_A F`:
every pair `(X, F)` admits a completed module projective tensor product, and every right module
morphism `ξ : X → Y` induces a unique continuous linear operator `ξ ⊗̂_A 1_F : X ⊗̂_A F → Y ⊗̂_A F`
of norm at most `‖ξ‖`. -/
theorem exists_moduleProjectiveTensor_and_operator {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] (actX : X → A → X),
      ∃ (T : Type u) (_ : NormedAddCommGroup T) (_ : NormedSpace ℂ T)
        (ι : TensorProduct ℂ X F →ₗ[ℂ] T), IsModuleProjectiveTensor actX actF T ι) ∧
    (∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] (actX : X → A → X) (actY : Y → A → Y)
      (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ →
      ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
        (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
      ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
        (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
      ∃! op : TX →L[ℂ] TY,
        ∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) := by
  refine ⟨fun X _ _ actX => ⟨UniformSpace.Completion (ModProjQuot actX actF), inferInstance,
    inferInstance, canonicalModProjInclusion actX actF,
    canonical_isModuleProjectiveTensor actX actF⟩, ?_⟩
  intro X Y _ _ _ _ actX actY ξ hξ TX _ _ ιX hTX TY _ _ ιY hTY
  obtain ⟨op, hop, htmul, _⟩ := lift_op_on_tensors hξ hTX hTY
  refine ⟨op, htmul, fun op' hop' => ?_⟩
  have hall : ∀ t, op' (ιX t) = op (ιX t) := fun t => by
    refine TensorProduct.induction_on t (by simp) (fun x z => (hop' x z).trans (htmul x z).symm) ?_
    intro s₁ s₂ h₁ h₂
    simp only [map_add, h₁, h₂]
  exact ContinuousLinearMap.ext fun u =>
    hTX.2.1.induction_on u (isClosed_eq op'.continuous op.continuous) hall

private lemma isStrictlyFlat_iff_algebraic {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) :
    IsStrictlyFlat actF ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
        (actX : X → A → X), IsRightBanachModule actX →
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (actY : Y → A → Y), IsRightBanachModule actY →
      ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
        ∃ c : ℝ, 0 < c ∧ ∀ t : TensorProduct ℂ X F,
          c * modProjTensorNorm actX actF t ≤
            modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) := by
  constructor
  · intro hflat X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso
    obtain ⟨op, c, htmul, hc, hbound⟩ := hflat X actX hX Y actY hY ξ hξ hiso
      _ (canonicalModProjInclusion actX actF) (canonical_isModuleProjectiveTensor actX actF)
      _ (canonicalModProjInclusion actY actF) (canonical_isModuleProjectiveTensor actY actF)
    refine ⟨c, hc, fun t => ?_⟩
    have hop_t : op (canonicalModProjInclusion actX actF t) =
        canonicalModProjInclusion actY actF (LinearMap.rTensor F ξ.toLinearMap t) := by
      refine TensorProduct.induction_on t (by simp) htmul fun s₁ s₂ h₁ h₂ => ?_
      simp only [map_add, h₁, h₂]
    have h := hbound (canonicalModProjInclusion actX actF t)
    rw [hop_t, (canonical_isModuleProjectiveTensor actX actF).2.2,
      (canonical_isModuleProjectiveTensor actY actF).2.2] at h
    exact h
  · intro halg X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso TX _ _ ιX hTX TY _ _ ιY hTY
    obtain ⟨c, hc, hbound⟩ := halg X actX hX Y actY hY ξ hξ hiso
    obtain ⟨op, hop, htmul, _⟩ := lift_op_on_tensors hξ hTX hTY
    refine ⟨op, c, htmul, hc, fun u => ?_⟩
    refine hTX.2.1.induction_on u
      (isClosed_le (continuous_const.mul continuous_norm) (continuous_norm.comp op.continuous))
      fun t => ?_
    rw [hop t, hTX.2.2, hTY.2.2]
    exact hbound t

private lemma isStrictlyFlatBounded_of_algebraic {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F)
    (halg : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (actX : X → A → X), IsBoundedRightBanachModule actX →
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
      (actY : Y → A → Y), IsBoundedRightBanachModule actY →
      ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
        ∃ c : ℝ, 0 < c ∧ ∀ t : TensorProduct ℂ X F,
          c * modProjTensorNorm actX actF t ≤
            modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t)) :
    IsStrictlyFlatBounded actF := by
  intro X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso TX _ _ ιX hTX TY _ _ ιY hTY
  obtain ⟨c, hc, hbound⟩ := halg X actX hX Y actY hY ξ hξ hiso
  obtain ⟨op, hop, htmul, _⟩ := lift_op_on_tensors hξ hTX hTY
  refine ⟨op, c, htmul, hc, fun u => ?_⟩
  refine hTX.2.1.induction_on u
    (isClosed_le (continuous_const.mul continuous_norm) (continuous_norm.comp op.continuous))
    fun t => ?_
  rw [hop t, hTX.2.2, hTY.2.2]
  exact hbound t

private lemma isMetricallyFlat_iff_algebraic {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) :
    IsMetricallyFlat actF ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
        (actX : X → A → X), IsRightBanachModule actX →
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (actY : Y → A → Y), IsRightBanachModule actY →
      ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
        ∀ t : TensorProduct ℂ X F,
          modProjTensorNorm actX actF t ≤
            modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) := by
  constructor
  · intro hflat X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso t
    obtain ⟨op, htmul, hop_iso⟩ := hflat X actX hX Y actY hY ξ hξ hiso
      _ (canonicalModProjInclusion actX actF) (canonical_isModuleProjectiveTensor actX actF)
      _ (canonicalModProjInclusion actY actF) (canonical_isModuleProjectiveTensor actY actF)
    have hop_t : op (canonicalModProjInclusion actX actF t) =
        canonicalModProjInclusion actY actF (LinearMap.rTensor F ξ.toLinearMap t) := by
      refine TensorProduct.induction_on t (by simp) htmul fun s₁ s₂ h₁ h₂ => ?_
      simp only [map_add, h₁, h₂]
    have h : ‖op (canonicalModProjInclusion actX actF t)‖ =
        ‖canonicalModProjInclusion actX actF t‖ := hop_iso.norm_map_of_map_zero (map_zero op) _
    rw [hop_t, (canonical_isModuleProjectiveTensor actX actF).2.2,
      (canonical_isModuleProjectiveTensor actY actF).2.2] at h
    exact h.ge
  · intro halg X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso TX _ _ ιX hTX TY _ _ ιY hTY
    obtain ⟨op, hop, htmul, _⟩ := lift_op_on_tensors hξ hTX hTY
    have hξnorm : ‖ξ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound ξ zero_le_one fun x => by
      rw [one_mul, hiso.norm_map_of_map_zero (map_zero ξ)]
    have hnorm_eq : ∀ u : TX, ‖op u‖ = ‖u‖ := fun u => by
      refine hTX.2.1.induction_on u
        (isClosed_eq (continuous_norm.comp op.continuous) continuous_norm) fun t => ?_
      rw [hop t, hTX.2.2, hTY.2.2]
      refine le_antisymm ?_ (halg X actX hX Y actY hY ξ hξ hiso t)
      calc modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t)
          ≤ ‖ξ‖ * modProjTensorNorm actX actF t := modProjTensorNorm_rTensor_le actF hξ t
        _ ≤ 1 * modProjTensorNorm actX actF t :=
            mul_le_mul_of_nonneg_right hξnorm (modProjTensorNorm_nonneg actX actF t)
        _ = modProjTensorNorm actX actF t := one_mul _
    exact ⟨op, htmul, AddMonoidHomClass.isometry_of_norm op hnorm_eq⟩

private noncomputable def pairMorphism {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (φ : X →L[ℂ] StrongDual ℂ F) :
    TensorProduct ℂ X F →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun x => (φ x).toLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun c x => by ext z; simp }

private lemma pairMorphism_tmul {X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (φ : X →L[ℂ] StrongDual ℂ F) (x : X) (z : F) :
    pairMorphism φ (TensorProduct.tmul ℂ x z) = φ x z :=
  rfl

private lemma pairMorphism_vanishes_on_balancing {A X F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {actX : X → A → X} {actF : A → F → F}
    (hF : IsLeftBanachModule actF) {φ : X →L[ℂ] StrongDual ℂ F}
    (hφ : IsRightModuleMorphism actX (dualAct hF) φ) {b : TensorProduct ℂ X F}
    (hb : b ∈ balancingSubmodule actX actF) :
    pairMorphism φ b = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
    (fun c u _ hu => by rw [map_smul, hu, smul_zero]) hb
  rintro _ ⟨x, a, z, rfl⟩
  rw [map_sub, pairMorphism_tmul, pairMorphism_tmul, hφ x a]
  exact sub_self _

private lemma norm_pairMorphism_le {A X F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {actX : X → A → X} {actF : A → F → F} (hF : IsLeftBanachModule actF)
    {φ : X →L[ℂ] StrongDual ℂ F} (hφ : IsRightModuleMorphism actX (dualAct hF) φ)
    (t : TensorProduct ℂ X F) :
    ‖pairMorphism φ t‖ ≤ ‖φ‖ * modProjTensorNorm actX actF t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (‖φ‖ + 1) := div_pos hε (by positivity)
  obtain ⟨b, hb, n, x, z, htb, hsum⟩ := exists_modProjRep_lt actX actF t hδ
  have heq : pairMorphism φ t = ∑ i, φ (x i) (z i) := by
    have hsub : pairMorphism φ (t - b) = pairMorphism φ t := by
      rw [map_sub, pairMorphism_vanishes_on_balancing hF hφ hb, sub_zero]
    rw [← hsub, htb, map_sum]
    rfl
  calc ‖pairMorphism φ t‖
      ≤ ∑ i, ‖φ (x i) (z i)‖ := by rw [heq]; exact norm_sum_le _ _
    _ ≤ ∑ i, ‖φ‖ * (‖x i‖ * ‖z i‖) := Finset.sum_le_sum fun i _ => by
        calc ‖φ (x i) (z i)‖ ≤ ‖φ (x i)‖ * ‖z i‖ := (φ (x i)).le_opNorm _
          _ ≤ (‖φ‖ * ‖x i‖) * ‖z i‖ :=
              mul_le_mul_of_nonneg_right (φ.le_opNorm _) (norm_nonneg _)
          _ = ‖φ‖ * (‖x i‖ * ‖z i‖) := mul_assoc _ _ _
    _ = ‖φ‖ * ∑ i, ‖x i‖ * ‖z i‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖φ‖ * (modProjTensorNorm actX actF t + ε / (‖φ‖ + 1)) :=
        mul_le_mul_of_nonneg_left hsum.le (norm_nonneg φ)
    _ ≤ ‖φ‖ * modProjTensorNorm actX actF t + ε := by
        have hfrac : ‖φ‖ * (ε / (‖φ‖ + 1)) ≤ ε := by
          rw [← mul_div_assoc]
          exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg φ])
        linarith

private lemma exists_normOne_morphism_attaining {A X F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) {actF : A → F → F}
    (hF : IsLeftBanachModule actF) (t : TensorProduct ℂ X F) :
    ∃ φ : X →L[ℂ] StrongDual ℂ F,
      IsRightModuleMorphism actX (dualAct hF) φ ∧ ‖φ‖ ≤ 1 ∧
      pairMorphism φ t = (modProjTensorNorm actX actF t : ℂ) := by
  let q : ModProjQuot actX actF := ⟨Submodule.Quotient.mk t⟩
  obtain ⟨Λ, hΛnorm, hΛq⟩ := exists_dual_vector'' ℂ q
  let φ : X →L[ℂ] StrongDual ℂ F :=
    LinearMap.mkContinuous
      { toFun := fun x =>
          LinearMap.mkContinuous
            { toFun := fun z => Λ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ x z)⟩
              map_add' := fun z₁ z₂ => by
                rw [TensorProduct.tmul_add]
                exact map_add Λ ⟨Submodule.Quotient.mk _⟩ ⟨Submodule.Quotient.mk _⟩
              map_smul' := fun c z => by
                rw [TensorProduct.tmul_smul]
                exact map_smul Λ c ⟨Submodule.Quotient.mk _⟩ }
            ‖x‖ fun z => by
              calc ‖Λ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ x z)⟩‖
                  ≤ ‖Λ‖ * modProjTensorNorm actX actF (TensorProduct.tmul ℂ x z) := Λ.le_opNorm _
                _ ≤ 1 * (‖x‖ * ‖z‖) := mul_le_mul hΛnorm
                    (modProjTensorNorm_tmul_le actX actF x z)
                    (modProjTensorNorm_nonneg actX actF _) zero_le_one
                _ = ‖x‖ * ‖z‖ := one_mul _
        map_add' := fun x₁ x₂ => by
          ext z; change Λ ⟨Submodule.Quotient.mk _⟩ = _
          rw [TensorProduct.add_tmul]
          exact map_add Λ ⟨Submodule.Quotient.mk _⟩ ⟨Submodule.Quotient.mk _⟩
        map_smul' := fun c x => by
          ext z
          have hst : (c • x) ⊗ₜ[ℂ] z = c • (x ⊗ₜ[ℂ] z) := TensorProduct.smul_tmul' c x z
          exact (congrArg (fun w => Λ ⟨Submodule.Quotient.mk w⟩) hst).trans
            (map_smul Λ c ⟨Submodule.Quotient.mk (x ⊗ₜ[ℂ] z)⟩) }
      1 fun x => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun z =>
          ((Λ.le_opNorm _).trans (mul_le_mul hΛnorm
            (modProjTensorNorm_tmul_le actX actF x z)
            (modProjTensorNorm_nonneg _ _ _) zero_le_one)).trans_eq (one_mul _)
  have hmorph : IsRightModuleMorphism actX (dualAct hF) φ := by
    intro x a; ext z
    change Λ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ (actX x a) z)⟩ =
      Λ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ x (actF a z))⟩
    have hsub : TensorProduct.tmul ℂ (actX x a) z - TensorProduct.tmul ℂ x (actF a z) ∈
        modProjKer actX actF :=
      modProjTensorNorm_eq_zero_of_mem actX actF (Submodule.subset_span ⟨x, a, z, rfl⟩)
    have hqeq : (⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ (actX x a) z)⟩ :
        ModProjQuot actX actF) =
        ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ x (actF a z))⟩ := by
      congr 1; exact (Submodule.Quotient.eq _).mpr hsub
    rw [hqeq]
  have hnorm : ‖φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hpair : ∀ s : TensorProduct ℂ X F, pairMorphism φ s = Λ ⟨Submodule.Quotient.mk s⟩ := by
    intro s
    refine TensorProduct.induction_on s (by
      rw [map_zero]; exact (map_zero Λ).symm) (fun _ _ => rfl) fun s₁ s₂ h₁ h₂ => ?_
    rw [map_add, h₁, h₂]
    exact (map_add Λ ⟨Submodule.Quotient.mk s₁⟩ ⟨Submodule.Quotient.mk s₂⟩).symm
  exact ⟨φ, hmorph, hnorm, (hpair t).trans hΛq⟩

private lemma exists_dual_extension_of_isometry {X Y : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ξ : X →L[ℂ] Y}
    (hiso : Isometry ξ) (ℓ : StrongDual ℂ X) :
    ∃ ℓ' : StrongDual ℂ Y, ℓ'.comp ξ = ℓ ∧ ‖ℓ'‖ = ‖ℓ‖ := by
  have hnorm_ξ : ∀ x, ‖ξ x‖ = ‖x‖ := hiso.norm_map_of_map_zero (map_zero ξ)
  have hinj : Injective ξ := hiso.injective
  let S : Submodule ℂ Y := LinearMap.range ξ.toLinearMap
  let f₀lin : S →ₗ[ℂ] ℂ :=
    { toFun := fun u => ℓ u.2.choose
      map_add' := fun u₁ u₂ => by
        have h : u₁.2.choose + u₂.2.choose = (u₁ + u₂).2.choose :=
          hinj (by
            rw [map_add]
            exact (congrArg₂ (· + ·) u₁.2.choose_spec u₂.2.choose_spec).trans
              (u₁ + u₂).2.choose_spec.symm)
        rw [← h, map_add]
      map_smul' := fun c u => by
        have h : c • u.2.choose = (c • u).2.choose :=
          hinj (by
            rw [map_smul]
            exact (congrArg (c • ·) u.2.choose_spec).trans (c • u).2.choose_spec.symm)
        rw [← h, map_smul]; rfl }
  have hf₀_apply : ∀ x : X, f₀lin ⟨ξ x, ⟨x, rfl⟩⟩ = ℓ x := fun x =>
    congrArg ℓ (hinj (⟨ξ x, ⟨x, rfl⟩⟩ : S).2.choose_spec)
  let f₀ : StrongDual ℂ S := LinearMap.mkContinuous f₀lin ‖ℓ‖ fun u => by
    calc ‖f₀lin u‖ = ‖ℓ u.2.choose‖ := rfl
      _ ≤ ‖ℓ‖ * ‖u.2.choose‖ := ℓ.le_opNorm _
      _ = ‖ℓ‖ * ‖ξ u.2.choose‖ := by rw [hnorm_ξ]
      _ = ‖ℓ‖ * ‖u‖ := by
          have hu : ξ u.2.choose = u.1 := u.2.choose_spec
          rw [hu]; rfl
  have hf₀_norm : ‖f₀‖ = ‖ℓ‖ := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg ℓ) _) ?_
    refine ContinuousLinearMap.opNorm_le_bound ℓ (norm_nonneg f₀) fun x => ?_
    calc ‖ℓ x‖ = ‖f₀ ⟨ξ x, ⟨x, rfl⟩⟩‖ := congrArg norm (hf₀_apply x).symm
      _ ≤ ‖f₀‖ * ‖(⟨ξ x, ⟨x, rfl⟩⟩ : S)‖ := f₀.le_opNorm _
      _ = ‖f₀‖ * ‖x‖ := by change ‖f₀‖ * ‖ξ x‖ = _; rw [hnorm_ξ]
  obtain ⟨ℓ', hℓ'ext, hℓ'norm⟩ := exists_extension_norm_eq S f₀
  refine ⟨ℓ', ?_, hℓ'norm.trans hf₀_norm⟩
  ext x
  exact (hℓ'ext ⟨ξ x, ⟨x, rfl⟩⟩).trans (hf₀_apply x)

private lemma lp_infty_extension {I X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ξ : X →L[ℂ] Y} (hiso : Isometry ξ)
    (T : X →L[ℂ] lp (fun _ : I => ℂ) ∞) :
    ∃ T' : Y →L[ℂ] lp (fun _ : I => ℂ) ∞, T'.comp ξ = T ∧ ‖T'‖ ≤ ‖T‖ := by
  let coord : I → StrongDual ℂ X := fun i =>
    LinearMap.mkContinuous
      { toFun := fun x => (T x) i
        map_add' := fun x y => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
      ‖T‖ fun x => (lp.norm_apply_le_norm ENNReal.top_ne_zero (T x) i).trans (T.le_opNorm x)
  have hcoord : ∀ i, ∃ g : StrongDual ℂ Y, g.comp ξ = coord i ∧ ‖g‖ ≤ ‖T‖ := fun i => by
    obtain ⟨g, hge, hgn⟩ := exists_dual_extension_of_isometry hiso (coord i)
    exact ⟨g, hge, hgn.le.trans (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _)⟩
  choose g hge hgn using hcoord
  have hmem : ∀ y : Y, Memℓp (fun i => g i y) ∞ := fun y =>
    memℓp_infty ⟨‖T‖ * ‖y‖, by
      rintro _ ⟨i, rfl⟩
      exact (g i).le_opNorm y |>.trans (mul_le_mul_of_nonneg_right (hgn i) (norm_nonneg y))⟩
  let T' : Y →L[ℂ] lp (fun _ : I => ℂ) ∞ :=
    LinearMap.mkContinuous
      { toFun := fun y => ⟨fun i => g i y, hmem y⟩
        map_add' := fun y₁ y₂ => by ext i; exact map_add (g i) y₁ y₂
        map_smul' := fun c y => by ext i; exact map_smul (g i) c y }
      ‖T‖ fun y => lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg T) (norm_nonneg y)) fun i =>
        (g i).le_opNorm y |>.trans (mul_le_mul_of_nonneg_right (hgn i) (norm_nonneg y))
  refine ⟨T', ?_, LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _⟩
  ext x i
  exact DFunLike.congr_fun (hge i) x

private structure UnitizedL1 (A : Type u) : Type u where
  fst : A
  snd : ℂ

private noncomputable instance {A : Type u} [NormedAddCommGroup A] :
    NormedAddCommGroup (UnitizedL1 A) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.fst + q.fst, p.snd + q.snd⟩
  neg p := ⟨-p.fst, -p.snd⟩
  sub p q := ⟨p.fst - q.fst, p.snd - q.snd⟩
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  zsmul n p := ⟨n • p.fst, n • p.snd⟩
  add_assoc a b c := congrArg₂ UnitizedL1.mk (add_assoc a.1 b.1 c.1) (add_assoc a.2 b.2 c.2)
  zero_add a := congrArg₂ UnitizedL1.mk (zero_add a.1) (zero_add a.2)
  add_zero a := congrArg₂ UnitizedL1.mk (add_zero a.1) (add_zero a.2)
  add_comm a b := congrArg₂ UnitizedL1.mk (add_comm a.1 b.1) (add_comm a.2 b.2)
  neg_add_cancel a := congrArg₂ UnitizedL1.mk (neg_add_cancel a.1) (neg_add_cancel a.2)
  sub_eq_add_neg a b := congrArg₂ UnitizedL1.mk (sub_eq_add_neg a.1 b.1) (sub_eq_add_neg a.2 b.2)
  nsmul_zero a := congrArg₂ UnitizedL1.mk (zero_nsmul a.1) (zero_nsmul a.2)
  nsmul_succ n a := congrArg₂ UnitizedL1.mk (succ_nsmul a.1 n) (succ_nsmul a.2 n)
  zsmul_zero' a := congrArg₂ UnitizedL1.mk (zero_zsmul a.1) (zero_zsmul a.2)
  zsmul_succ' n a := congrArg₂ UnitizedL1.mk (SubNegMonoid.zsmul_succ' n a.1)
    (SubNegMonoid.zsmul_succ' n a.2)
  zsmul_neg' n a := congrArg₂ UnitizedL1.mk (SubNegMonoid.zsmul_neg' n a.1)
    (SubNegMonoid.zsmul_neg' n a.2)
  norm p := ‖p.fst‖ + ‖p.snd‖
  dist p q := ‖p.fst - q.fst‖ + ‖p.snd - q.snd‖
  dist_self p := by simp
  dist_comm p q := by rw [norm_sub_rev p.fst, norm_sub_rev p.snd]
  dist_triangle p q r := by
    linarith [norm_sub_le_norm_sub_add_norm_sub p.fst q.fst r.fst,
      norm_sub_le_norm_sub_add_norm_sub p.snd q.snd r.snd]
  dist_eq p q := by
    change ‖p.fst - q.fst‖ + ‖p.snd - q.snd‖ = ‖-p.fst + q.fst‖ + ‖-p.snd + q.snd‖
    rw [show -p.fst + q.fst = -(p.fst - q.fst) by abel, norm_neg,
      show -p.snd + q.snd = -(p.snd - q.snd) by ring, norm_neg]
  eq_of_dist_eq_zero {p q} h := by
    cases p with | mk a₁ c₁ => cases q with | mk a₂ c₂ =>
    change ‖a₁ - a₂‖ + ‖c₁ - c₂‖ = 0 at h
    have h1 : ‖a₁ - a₂‖ = 0 := le_antisymm (by linarith [norm_nonneg (c₁ - c₂)]) (norm_nonneg _)
    have h2 : ‖c₁ - c₂‖ = 0 := le_antisymm (by linarith [norm_nonneg (a₁ - a₂)]) (norm_nonneg _)
    congr 1
    · exact sub_eq_zero.mp (norm_eq_zero.mp h1)
    · exact sub_eq_zero.mp (norm_eq_zero.mp h2)

private noncomputable instance {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A] :
    NormedSpace ℂ (UnitizedL1 A) where
  smul c p := ⟨c • p.fst, c * p.snd⟩
  one_smul p := by cases p; change UnitizedL1.mk ((1 : ℂ) • _) (1 * _) = _; simp
  mul_smul c d p := congrArg₂ UnitizedL1.mk (mul_smul c d p.1) (mul_assoc c d p.2)
  smul_zero c := by change UnitizedL1.mk (c • (0 : A)) (c * 0) = ⟨0, 0⟩; simp
  smul_add c p q := by
    change UnitizedL1.mk (c • (p.fst + q.fst)) (c * (p.snd + q.snd)) =
      ⟨c • p.fst + c • q.fst, c * p.snd + c * q.snd⟩
    simp [smul_add, mul_add]
  add_smul c d p := by
    change UnitizedL1.mk ((c + d) • p.fst) ((c + d) * p.snd) =
      ⟨c • p.fst + d • p.fst, c * p.snd + d * p.snd⟩
    simp [add_smul, add_mul]
  zero_smul p := by change UnitizedL1.mk ((0 : ℂ) • p.fst) (0 * p.snd) = ⟨0, 0⟩; simp
  norm_smul_le c p := by
    change ‖c • p.fst‖ + ‖c * p.snd‖ ≤ ‖c‖ * (‖p.fst‖ + ‖p.snd‖)
    rw [norm_smul, norm_mul, mul_add]

private instance {A : Type u} [NormedAddCommGroup A] [CompleteSpace A] :
    CompleteSpace (UnitizedL1 A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have hu1 : CauchySeq (fun n => (u n).fst) := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (by
      have hd : dist (u m) (u n) = ‖(u m).fst - (u n).fst‖ + ‖(u m).snd - (u n).snd‖ := rfl
      have hnn := norm_nonneg ((u m).snd - (u n).snd)
      rw [dist_eq_norm, hd]; linarith) (hN m hm n hn)⟩
  have hu2 : CauchySeq (fun n => (u n).snd) := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (by
      have hd : dist (u m) (u n) = ‖(u m).fst - (u n).fst‖ + ‖(u m).snd - (u n).snd‖ := rfl
      have hnn := norm_nonneg ((u m).fst - (u n).fst)
      rw [dist_eq_norm, hd]; linarith) (hN m hm n hn)⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu1
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hu2
  refine ⟨⟨a, c⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : ‖(u n).fst - a‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : ‖(u n).snd - c‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_trans (le_max_right _ _) hn)
  change ‖(u n).fst - a‖ + ‖(u n).snd - c‖ < ε
  linarith

private noncomputable def unitizedMulLeft {A : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (a : A) : UnitizedL1 A →L[ℂ] UnitizedL1 A :=
  LinearMap.mkContinuous
    { toFun := fun p => UnitizedL1.mk (a * p.fst + p.snd • a) 0
      map_add' := fun p q => by
        change UnitizedL1.mk (a * (p.fst + q.fst) + (p.snd + q.snd) • a) 0 =
          UnitizedL1.mk ((a * p.fst + p.snd • a) + (a * q.fst + q.snd • a)) (0 + 0)
        congr 1; · rw [mul_add, add_smul]; abel
        · exact (add_zero 0).symm
      map_smul' := fun c p => by
        change UnitizedL1.mk (a * (c • p.fst) + (c * p.snd) • a) 0 =
          UnitizedL1.mk (c • (a * p.fst + p.snd • a)) (c * 0)
        congr 1; · rw [mul_smul_comm, mul_smul, smul_add]
        · exact (mul_zero c).symm }
    ‖a‖ fun p => by
      change ‖a * p.fst + p.snd • a‖ + ‖(0 : ℂ)‖ ≤ ‖a‖ * (‖p.fst‖ + ‖p.snd‖)
      rw [norm_zero, add_zero]
      exact (norm_add_le _ _).trans ((add_le_add (norm_mul_le a p.fst)
        (norm_smul p.snd a).le).trans_eq (by ring))

private lemma unitizedCofree_isRightBanachModule {A L : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NormedAddCommGroup L] [NormedSpace ℂ L] :
    IsRightBanachModule (fun (w : UnitizedL1 A →L[ℂ] L) (a : A) =>
      w.comp (unitizedMulLeft a)) := by
  refine ⟨fun _ _ _ => rfl, ?_, fun _ _ _ => rfl, ?_, ?_, fun w a =>
    (w.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _) (norm_nonneg w))⟩
  · intro w a b; refine ContinuousLinearMap.ext fun p => ?_
    have h : unitizedMulLeft (a + b) p = unitizedMulLeft a p + unitizedMulLeft b p := by
      change UnitizedL1.mk ((a + b) * p.fst + p.snd • (a + b)) 0 =
        UnitizedL1.mk ((a * p.fst + p.snd • a) + (b * p.fst + p.snd • b)) (0 + 0)
      congr 1; · rw [add_mul, smul_add]; abel
      · exact (add_zero 0).symm
    change w (unitizedMulLeft (a + b) p) = w (unitizedMulLeft a p) + w (unitizedMulLeft b p)
    rw [h, map_add]
  · intro c w a; refine ContinuousLinearMap.ext fun p => ?_
    have h : unitizedMulLeft (c • a) p = c • unitizedMulLeft a p := by
      change UnitizedL1.mk ((c • a) * p.fst + p.snd • (c • a)) 0 =
        UnitizedL1.mk (c • (a * p.fst + p.snd • a)) (c * 0)
      congr 1; · rw [smul_mul_assoc, smul_comm p.snd c a, smul_add]
      · exact (mul_zero c).symm
    change w (unitizedMulLeft (c • a) p) = c • w (unitizedMulLeft a p)
    rw [h, map_smul]
  · intro w a b; refine ContinuousLinearMap.ext fun p => ?_
    have h : unitizedMulLeft (a * b) p = unitizedMulLeft a (unitizedMulLeft b p) := by
      change UnitizedL1.mk ((a * b) * p.fst + p.snd • (a * b)) 0 =
        UnitizedL1.mk (a * (b * p.fst + p.snd • b) + (0 : ℂ) • a) 0
      congr 1; rw [zero_smul, add_zero, mul_add, mul_assoc, mul_smul_comm]
    change w (unitizedMulLeft (a * b) p) = w (unitizedMulLeft a (unitizedMulLeft b p))
    rw [h]

private noncomputable def unitizedCofreeLift {A Y L : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup L] [NormedSpace ℂ L] {actY : Y → A → Y}
    (haddL : ∀ x y a, actY (x + y) a = actY x a + actY y a)
    (haddR : ∀ x a b, actY x (a + b) = actY x a + actY x b)
    (hsmulL : ∀ (c : ℂ) x a, actY (c • x) a = c • actY x a)
    (hsmulR : ∀ (c : ℂ) x a, actY x (c • a) = c • actY x a)
    (hnorm : ∀ x a, ‖actY x a‖ ≤ ‖x‖ * ‖a‖) (extL : Y →L[ℂ] L) :
    Y →L[ℂ] (UnitizedL1 A →L[ℂ] L) :=
  let fn (y : Y) : UnitizedL1 A →L[ℂ] L :=
    LinearMap.mkContinuous
      { toFun := fun p => extL (actY y p.fst) + p.snd • extL y
        map_add' := fun p q => by
          change extL (actY y (p.fst + q.fst)) + (p.snd + q.snd) • extL y =
            (extL (actY y p.fst) + p.snd • extL y) + (extL (actY y q.fst) + q.snd • extL y)
          rw [haddR, map_add, add_smul]; abel
        map_smul' := fun c p => by
          change extL (actY y (c • p.fst)) + (c * p.snd) • extL y =
            c • (extL (actY y p.fst) + p.snd • extL y)
          rw [hsmulR, map_smul, mul_smul, smul_add] }
      (‖extL‖ * ‖y‖) fun p =>
        (norm_add_le _ _).trans ((add_le_add
          ((extL.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hnorm y p.fst) (norm_nonneg extL)))
          ((norm_smul p.snd _).le.trans
            (mul_le_mul_of_nonneg_left (extL.le_opNorm y) (norm_nonneg p.snd)))).trans_eq
          (by change _ = ‖extL‖ * ‖y‖ * (‖p.fst‖ + ‖p.snd‖); ring))
  LinearMap.mkContinuous
    { toFun := fn
      map_add' := fun y₁ y₂ => ContinuousLinearMap.ext fun p => by
        change extL (actY (y₁ + y₂) p.fst) + p.snd • extL (y₁ + y₂) =
          (extL (actY y₁ p.fst) + p.snd • extL y₁) + (extL (actY y₂ p.fst) + p.snd • extL y₂)
        rw [haddL, map_add, map_add, smul_add]; abel
      map_smul' := fun c y => ContinuousLinearMap.ext fun p => by
        change extL (actY (c • y) p.fst) + p.snd • extL (c • y) =
          c • (extL (actY y p.fst) + p.snd • extL y)
        rw [hsmulL, map_smul, map_smul, smul_add, smul_comm p.snd c] }
    ‖extL‖ fun y => ContinuousLinearMap.opNorm_le_bound (fn y)
      (mul_nonneg (norm_nonneg extL) (norm_nonneg y)) fun p =>
        (norm_add_le _ _).trans ((add_le_add
          ((extL.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hnorm y p.fst) (norm_nonneg extL)))
          ((norm_smul p.snd _).le.trans
            (mul_le_mul_of_nonneg_left (extL.le_opNorm y) (norm_nonneg p.snd)))).trans_eq
          (by change _ = ‖extL‖ * ‖y‖ * (‖p.fst‖ + ‖p.snd‖); ring))

private lemma unitizedCofreeLift_norm_le {A Y L : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup L] [NormedSpace ℂ L] {actY : Y → A → Y}
    (haddL : ∀ x y a, actY (x + y) a = actY x a + actY y a)
    (haddR : ∀ x a b, actY x (a + b) = actY x a + actY x b)
    (hsmulL : ∀ (c : ℂ) x a, actY (c • x) a = c • actY x a)
    (hsmulR : ∀ (c : ℂ) x a, actY x (c • a) = c • actY x a)
    (hnorm : ∀ x a, ‖actY x a‖ ≤ ‖x‖ * ‖a‖) (extL : Y →L[ℂ] L) :
    ‖unitizedCofreeLift haddL haddR hsmulL hsmulR hnorm extL‖ ≤ ‖extL‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg extL) fun y =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg extL) (norm_nonneg y)) fun p =>
      (norm_add_le _ _).trans ((add_le_add
        ((extL.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hnorm y p.fst) (norm_nonneg extL)))
        ((norm_smul p.snd _).le.trans
          (mul_le_mul_of_nonneg_left (extL.le_opNorm y) (norm_nonneg p.snd)))).trans_eq
        (by change _ = ‖extL‖ * ‖y‖ * (‖p.fst‖ + ‖p.snd‖); ring))

private lemma unitizedCofreeLift_apply {A Y L : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup L] [NormedSpace ℂ L] {actY : Y → A → Y}
    (haddL : ∀ x y a, actY (x + y) a = actY x a + actY y a)
    (haddR : ∀ x a b, actY x (a + b) = actY x a + actY x b)
    (hsmulL : ∀ (c : ℂ) x a, actY (c • x) a = c • actY x a)
    (hsmulR : ∀ (c : ℂ) x a, actY x (c • a) = c • actY x a)
    (hnorm : ∀ x a, ‖actY x a‖ ≤ ‖x‖ * ‖a‖) (extL : Y →L[ℂ] L) (y : Y) (p : UnitizedL1 A) :
    unitizedCofreeLift haddL haddR hsmulL hsmulR hnorm extL y p =
      extL (actY y p.fst) + p.snd • extL y := rfl

private lemma exists_canonical_lp_isometry (J : Type u) [NormedAddCommGroup J] [NormedSpace ℂ J] :
    ∃ (I : Type u) (j0 : J →L[ℂ] lp (fun _ : I => ℂ) ∞), ∀ z : J, ‖j0 z‖ = ‖z‖ := by
  let I : Type u := {f : StrongDual ℂ J // ‖f‖ ≤ 1}
  have hle : ∀ (z : J) (i : I), ‖i.1 z‖ ≤ ‖z‖ := fun z i =>
    (i.1.le_opNorm z).trans ((mul_le_mul_of_nonneg_right i.2 (norm_nonneg z)).trans_eq (one_mul _))
  let j0 : J →L[ℂ] lp (fun _ : I => ℂ) ∞ :=
    LinearMap.mkContinuous
      { toFun := fun z => ⟨fun i => i.1 z, memℓp_infty ⟨‖z‖, by rintro _ ⟨i, rfl⟩; exact hle z i⟩⟩
        map_add' := fun z₁ z₂ => by ext i; exact map_add i.1 z₁ z₂
        map_smul' := fun c z => by ext i; exact map_smul i.1 c z }
      1 fun z => by rw [one_mul]; exact lp.norm_le_of_forall_le (norm_nonneg z) (hle z)
  refine ⟨I, j0, fun z => le_antisymm ?_ ?_⟩
  · exact (j0.le_opNorm z).trans ((mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg z)).trans_eq (one_mul _))
  · obtain ⟨f, hfn, hfz⟩ := exists_dual_vector'' ℂ z
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (j0 z) ⟨f, hfn⟩
    have h2 : (j0 z) ⟨f, hfn⟩ = (‖z‖ : ℂ) := hfz
    rwa [h2, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)] at h1

private lemma unitizedCofreeLift_isMorphism {A Y L : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup L] [NormedSpace ℂ L]
    {actY : Y → A → Y} (hY : IsRightBanachModule actY) (extL : Y →L[ℂ] L) :
    ∃ liftW : Y →L[ℂ] (UnitizedL1 A →L[ℂ] L),
      IsRightModuleMorphism actY (fun w a => w.comp (unitizedMulLeft a)) liftW ∧
      ‖liftW‖ ≤ ‖extL‖ ∧
      ∀ (y : Y) (p : UnitizedL1 A), liftW y p = extL (actY y p.fst) + p.snd • extL y := by
  refine ⟨unitizedCofreeLift hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY.2.2.2.2.2 extL,
    fun y a => ContinuousLinearMap.ext fun p => ?_,
    unitizedCofreeLift_norm_le hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY.2.2.2.2.2 extL,
    unitizedCofreeLift_apply hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY.2.2.2.2.2 extL⟩
  change extL (actY (actY y a) p.fst) + p.snd • extL (actY y a) =
    extL (actY y (a * p.fst + p.snd • a)) + (0 : ℂ) • extL y
  rw [zero_smul, add_zero, hY.2.1, hY.2.2.2.2.1, hY.2.2.2.1, map_add, map_smul]

private lemma exists_uniform_const_of_isStrictlyInjective {A J : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] [CompleteSpace J] {actJ : J → A → J}
    (hJ : IsRightBanachModule actJ) (hinj : IsStrictlyInjective actJ) :
    ∃ C : ℝ, IsStrictlyInjectiveWith actJ C := by
  obtain ⟨I, j0, hj0_norm⟩ := exists_canonical_lp_isometry J
  have hj0_le : ‖j0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound j0 zero_le_one fun z => by
    rw [one_mul, hj0_norm]
  obtain ⟨emb, hemb_morph, hemb_le, hemb_apply⟩ := unitizedCofreeLift_isMorphism hJ j0
  have hemb_iso : Isometry emb := AddMonoidHomClass.isometry_of_norm emb fun z =>
    le_antisymm ((emb.le_opNorm z).trans
      ((mul_le_mul_of_nonneg_right (hemb_le.trans hj0_le) (norm_nonneg z)).trans_eq (one_mul _)))
      (by
        have h1 := (emb z).le_opNorm (UnitizedL1.mk (0 : A) 1)
        have hn : ‖UnitizedL1.mk (0 : A) 1‖ = 1 := by change ‖(0 : A)‖ + ‖(1 : ℂ)‖ = 1; simp
        have hz0 : actJ z 0 = 0 := by simpa using hJ.2.2.2.1 0 z 0
        rw [hn, mul_one, hemb_apply] at h1
        change ‖j0 (actJ z 0) + (1 : ℂ) • j0 z‖ ≤ ‖emb z‖ at h1
        rwa [hz0, map_zero, zero_add, one_smul, hj0_norm] at h1)
  have hactW : IsRightBanachModule
      (fun (w : UnitizedL1 A →L[ℂ] lp (fun _ : I => ℂ) ∞) (a : A) =>
        w.comp (unitizedMulLeft a)) := unitizedCofree_isRightBanachModule
  obtain ⟨retr, hretr_morph, hretr_id⟩ :=
    hinj J actJ hJ _ _ hactW emb hemb_morph hemb_iso (ContinuousLinearMap.id ℂ J)
      (fun _ _ => rfl)
  refine ⟨‖retr‖, norm_nonneg retr, ?_⟩
  intro X _ _ _ actX _ Y _ _ _ actY hY ξ hξ hiso φ hφ
  obtain ⟨extL, hextL_comp, hextL_norm⟩ := lp_infty_extension hiso (j0.comp φ)
  have hextL_bound : ‖extL‖ ≤ ‖φ‖ := hextL_norm.trans
    ((j0.opNorm_comp_le φ).trans
      ((mul_le_mul_of_nonneg_right hj0_le (norm_nonneg φ)).trans_eq (one_mul _)))
  obtain ⟨liftW, hliftW_morph, hliftW_le, hliftW_apply⟩ := unitizedCofreeLift_isMorphism hY extL
  have hx : ∀ u : X, extL (ξ u) = j0 (φ u) := DFunLike.congr_fun hextL_comp
  have hretr_pt : ∀ z : J, retr (emb z) = z := DFunLike.congr_fun hretr_id
  have hliftW_pt : ∀ x : X, liftW (ξ x) = emb (φ x) := fun x =>
    ContinuousLinearMap.ext fun p => by
      rw [hliftW_apply, hemb_apply, ← hξ x p.fst, hx, hx, hφ x p.fst]
  refine ⟨retr.comp liftW, fun y a => by
      change retr (liftW (actY y a)) = actJ (retr (liftW y)) a
      rw [hliftW_morph y a, hretr_morph (liftW y) a],
    ContinuousLinearMap.ext fun x => (congrArg retr (hliftW_pt x)).trans (hretr_pt (φ x)), ?_⟩
  · have hlw : ‖liftW‖ ≤ ‖φ‖ := hliftW_le.trans hextL_bound
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg retr) (norm_nonneg φ)) fun y => ?_
    have h1 : ‖retr (liftW y)‖ ≤ ‖retr‖ * ‖liftW y‖ := retr.le_opNorm (liftW y)
    have h2 : ‖liftW y‖ ≤ ‖φ‖ * ‖y‖ :=
      (liftW.le_opNorm y).trans (mul_le_mul_of_nonneg_right hlw (norm_nonneg y))
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg retr)).trans_eq
      (mul_assoc _ _ _).symm)

private lemma isStrictlyInjectiveWith_dual_iff {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F}
    (hF : IsLeftBanachModule actF) {C : ℝ} (hC : 0 ≤ C) :
    IsStrictlyInjectiveWith (dualAct hF) C ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
        (actX : X → A → X), IsRightBanachModule actX →
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (actY : Y → A → Y), IsRightBanachModule actY →
      ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
        ∀ t : TensorProduct ℂ X F,
          modProjTensorNorm actX actF t ≤
            C * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) := by
  constructor
  · intro ⟨_, hinj⟩ X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso t
    obtain ⟨φ, hφm, hφn, hφt⟩ := exists_normOne_morphism_attaining actX hF t
    obtain ⟨ψ, hψm, hψc, hψn⟩ := hinj X actX hX Y actY hY ξ hξ hiso φ hφm
    have hpair : pairMorphism ψ (LinearMap.rTensor F ξ.toLinearMap t) = pairMorphism φ t := by
      refine TensorProduct.induction_on t (by simp) (fun x z => ?_) fun s₁ s₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂]
      change ψ (ξ x) z = φ x z
      rw [← hψc]; rfl
    calc modProjTensorNorm actX actF t
        = ‖(modProjTensorNorm actX actF t : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (modProjTensorNorm_nonneg actX actF t)]
      _ = ‖pairMorphism ψ (LinearMap.rTensor F ξ.toLinearMap t)‖ := by rw [hpair, hφt]
      _ ≤ ‖ψ‖ * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) :=
          norm_pairMorphism_le hF hψm _
      _ ≤ (C * ‖φ‖) * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) :=
          mul_le_mul_of_nonneg_right hψn (modProjTensorNorm_nonneg actY actF _)
      _ ≤ (C * 1) * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφn hC)
            (modProjTensorNorm_nonneg actY actF _)
      _ = C * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) := by rw [mul_one]
  · intro hlow
    refine ⟨hC, ?_⟩
    intro X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso φ hφ
    let QX := ModProjQuot actX actF
    let QY := ModProjQuot actY actF
    have hmap_ker : ∀ t ∈ modProjKer actX actF,
        LinearMap.rTensor F ξ.toLinearMap t ∈ modProjKer actY actF := fun t ht =>
      le_antisymm
        ((modProjTensorNorm_rTensor_le actF hξ t).trans (by
          rw [show modProjTensorNorm actX actF t = 0 from ht, mul_zero]))
        (modProjTensorNorm_nonneg actY actF _)
    let θ : QX →ₗ[ℂ] QY :=
      { toFun := fun q => ⟨Submodule.mapQ _ _ (LinearMap.rTensor F ξ.toLinearMap) hmap_ker q.val⟩
        map_add' := fun p q => by
          change ModProjQuot.mk (Submodule.mapQ _ _ _ _ (p.val + q.val)) = _
          rw [map_add]; rfl
        map_smul' := fun c p => by
          change ModProjQuot.mk (Submodule.mapQ _ _ _ _ (c • p.val)) = _
          rw [map_smul]; rfl }
    have hθ_bound : ∀ q : QX, ‖q‖ ≤ C * ‖θ q‖ := by
      rintro ⟨v⟩
      exact Quotient.inductionOn' v (fun t => hlow X actX hX Y actY hY ξ hξ hiso t)
    have hΛ_ker : ∀ t ∈ modProjKer actX actF, pairMorphism φ t = 0 := fun t ht => by
      have h := norm_pairMorphism_le hF hφ t
      rw [show modProjTensorNorm actX actF t = 0 from ht, mul_zero, norm_le_zero_iff] at h
      exact h
    let Λlin : QX →ₗ[ℂ] ℂ :=
      { toFun := fun q => Submodule.liftQ _ (pairMorphism φ) hΛ_ker q.val
        map_add' := fun p q => by
          change Submodule.liftQ _ _ _ (p.val + q.val) = _; rw [map_add]
        map_smul' := fun c p => by
          change Submodule.liftQ _ _ _ (c • p.val) = _; rw [map_smul]; rfl }
    have hΛ_le : ∀ q : QX, ‖Λlin q‖ ≤ (C * ‖φ‖) * ‖θ q‖ := by
      rintro ⟨v⟩
      refine Quotient.inductionOn' v fun t => ?_
      calc ‖pairMorphism φ t‖ ≤ ‖φ‖ * modProjTensorNorm actX actF t :=
            norm_pairMorphism_le hF hφ t
        _ ≤ ‖φ‖ * (C * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t)) :=
            mul_le_mul_of_nonneg_left (hlow X actX hX Y actY hY ξ hξ hiso t) (norm_nonneg φ)
        _ = (C * ‖φ‖) * ‖θ ⟨Submodule.Quotient.mk t⟩‖ := by
            change _ = (C * ‖φ‖) * modProjTensorNorm actY actF _
            ring
    let S : Submodule ℂ QY := LinearMap.range θ
    have hwell : ∀ u : S, ∀ q₁ q₂ : QX, θ q₁ = u.1 → θ q₂ = u.1 → Λlin q₁ = Λlin q₂ := by
      intro u q₁ q₂ h₁ h₂
      have h := hΛ_le (q₁ - q₂)
      rw [map_sub Λlin, map_sub θ, h₁, h₂, sub_self, norm_zero, mul_zero, norm_le_zero_iff,
        sub_eq_zero] at h
      exact h
    let μlin : S →ₗ[ℂ] ℂ :=
      { toFun := fun u => Λlin u.2.choose
        map_add' := fun u₁ u₂ => by
          have h : θ (u₁.2.choose + u₂.2.choose) = (u₁ + u₂).1 := by
            rw [map_add, u₁.2.choose_spec, u₂.2.choose_spec]; rfl
          rw [hwell (u₁ + u₂) _ _ (u₁ + u₂).2.choose_spec h, map_add]
        map_smul' := fun c u => by
          have h : θ (c • u.2.choose) = (c • u).1 := by
            rw [map_smul, u.2.choose_spec]; rfl
          rw [hwell (c • u) _ _ (c • u).2.choose_spec h, map_smul]; rfl }
    have hμ_apply : ∀ q : QX, μlin ⟨θ q, ⟨q, rfl⟩⟩ = Λlin q := fun q =>
      hwell ⟨θ q, ⟨q, rfl⟩⟩ _ q (⟨θ q, ⟨q, rfl⟩⟩ : S).2.choose_spec rfl
    let μ₀ : StrongDual ℂ S := LinearMap.mkContinuous μlin (C * ‖φ‖) fun u => by
      calc ‖μlin u‖ = ‖Λlin u.2.choose‖ := rfl
        _ ≤ (C * ‖φ‖) * ‖θ u.2.choose‖ := hΛ_le _
        _ = (C * ‖φ‖) * ‖u‖ := by
            have hu : θ u.2.choose = u.1 := u.2.choose_spec
            rw [hu]; rfl
    obtain ⟨Γ, hΓext, hΓnorm⟩ := exists_extension_norm_eq S μ₀
    have hΓ_le : ‖Γ‖ ≤ C * ‖φ‖ :=
      hΓnorm.le.trans (LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg φ)) _)
    let ψ : Y →L[ℂ] StrongDual ℂ F :=
      LinearMap.mkContinuous
        { toFun := fun y =>
            LinearMap.mkContinuous
              { toFun := fun z => Γ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ y z)⟩
                map_add' := fun z₁ z₂ => by
                  rw [TensorProduct.tmul_add]
                  exact map_add Γ ⟨Submodule.Quotient.mk _⟩ ⟨Submodule.Quotient.mk _⟩
                map_smul' := fun c z => by
                  rw [TensorProduct.tmul_smul]
                  exact map_smul Γ c ⟨Submodule.Quotient.mk _⟩ }
              (‖Γ‖ * ‖y‖) fun z => by
                calc ‖Γ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ y z)⟩‖
                    ≤ ‖Γ‖ * modProjTensorNorm actY actF (TensorProduct.tmul ℂ y z) := Γ.le_opNorm _
                  _ ≤ ‖Γ‖ * (‖y‖ * ‖z‖) := mul_le_mul_of_nonneg_left
                      (modProjTensorNorm_tmul_le actY actF y z) (norm_nonneg Γ)
                  _ = ‖Γ‖ * ‖y‖ * ‖z‖ := (mul_assoc _ _ _).symm
          map_add' := fun y₁ y₂ => by
            ext z; change Γ ⟨Submodule.Quotient.mk _⟩ = _
            rw [TensorProduct.add_tmul]
            exact map_add Γ ⟨Submodule.Quotient.mk _⟩ ⟨Submodule.Quotient.mk _⟩
          map_smul' := fun c y => by
            ext z
            have hst : (c • y) ⊗ₜ[ℂ] z = c • (y ⊗ₜ[ℂ] z) := TensorProduct.smul_tmul' c y z
            exact (congrArg (fun w => Γ ⟨Submodule.Quotient.mk w⟩) hst).trans
              (map_smul Γ c ⟨Submodule.Quotient.mk (y ⊗ₜ[ℂ] z)⟩) }
        ‖Γ‖ fun y => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z =>
          ((Γ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (modProjTensorNorm_tmul_le actY actF y z) (norm_nonneg Γ))).trans_eq
            (mul_assoc _ _ _).symm
    have hψ_morph : IsRightModuleMorphism actY (dualAct hF) ψ := by
      intro y a; ext z
      change Γ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ (actY y a) z)⟩ =
        Γ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ y (actF a z))⟩
      have hsub : TensorProduct.tmul ℂ (actY y a) z - TensorProduct.tmul ℂ y (actF a z) ∈
          modProjKer actY actF :=
        modProjTensorNorm_eq_zero_of_mem actY actF (Submodule.subset_span ⟨y, a, z, rfl⟩)
      have hqeq : (⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ (actY y a) z)⟩ : QY) =
          ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ y (actF a z))⟩ := by
        congr 1; exact (Submodule.Quotient.eq _).mpr hsub
      rw [hqeq]
    have hψ_comp : ψ.comp ξ = φ := by
      ext x z
      let qx : QX := ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ x z)⟩
      exact (hΓext ⟨θ qx, ⟨qx, rfl⟩⟩).trans (hμ_apply qx)
    exact ⟨ψ, hψ_morph, hψ_comp,
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg Γ) _).trans hΓ_le⟩

private lemma dualStrictInjectivityConst_eq {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F} (hF : IsLeftBanachModule actF) :
    dualStrictInjectivityConst actF = strictInjectivityConst (dualAct hF) := by
  unfold dualStrictInjectivityConst strictInjectivityConst
  congr 1
  ext C
  constructor
  · rintro ⟨actR, hdual, _, hC⟩
    rwa [dualAct_unique (dualAct_isDual hF) hdual]
  · intro hC
    exact ⟨dualAct hF, dualAct_isDual hF, dualAct_isRightBanachModule hF, hC⟩

/-- Duality between strict flatness of a left Banach `A`-module `F` and strict injectivity of its
topological dual `F*`, together with existence of a finite uniform extension constant attaining
`dualStrictInjectivityConst actF`. -/
theorem strictlyFlat_iff_dual_strictlyInjective {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F} (hF : IsLeftBanachModule actF) :
    (IsStrictlyFlat actF ↔ IsStrictlyInjectiveDual actF) ∧
    (IsStrictlyFlat actF → ∃ actR : StrongDual ℂ F → A → StrongDual ℂ F,
      IsDualRightAction actF actR ∧ IsRightBanachModule actR ∧
      IsStrictlyInjectiveWith actR (dualStrictInjectivityConst actF)) := by
  have hmain : IsStrictlyFlat actF ↔ IsStrictlyInjective (dualAct hF) := by
    rw [isStrictlyFlat_iff_algebraic]
    constructor
    · intro hflat X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso φ hφ
      obtain ⟨c, hc, hlow⟩ := hflat X actX hX Y actY hY ξ hξ hiso
      have hC : ∀ t : TensorProduct ℂ X F,
          modProjTensorNorm actX actF t ≤
            c⁻¹ * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) := fun t =>
        (le_inv_mul_iff₀ hc).mpr (by
          simpa only [mul_comm] using hlow t)
      let QX := ModProjQuot actX actF
      let QY := ModProjQuot actY actF
      have hmap_ker : ∀ t ∈ modProjKer actX actF,
          LinearMap.rTensor F ξ.toLinearMap t ∈ modProjKer actY actF := fun t ht =>
        le_antisymm
          ((modProjTensorNorm_rTensor_le actF hξ t).trans (by
          rw [show modProjTensorNorm actX actF t = 0 from ht, mul_zero]))
          (modProjTensorNorm_nonneg actY actF _)
      let θ : QX →ₗ[ℂ] QY :=
        { toFun := fun q => ⟨Submodule.mapQ _ _ (LinearMap.rTensor F ξ.toLinearMap) hmap_ker q.val⟩
          map_add' := fun p q => by
            change ModProjQuot.mk (Submodule.mapQ _ _ _ _ (p.val + q.val)) = _; rw [map_add]; rfl
          map_smul' := fun d p => by
            change ModProjQuot.mk (Submodule.mapQ _ _ _ _ (d • p.val)) = _; rw [map_smul]; rfl }
      have hΛ_ker : ∀ t ∈ modProjKer actX actF, pairMorphism φ t = 0 := fun t ht => by
        have h := norm_pairMorphism_le hF hφ t
        rw [show modProjTensorNorm actX actF t = 0 from ht, mul_zero, norm_le_zero_iff] at h
        exact h
      let Λlin : QX →ₗ[ℂ] ℂ :=
        { toFun := fun q => Submodule.liftQ _ (pairMorphism φ) hΛ_ker q.val
          map_add' := fun p q => by
            change Submodule.liftQ _ _ _ (p.val + q.val) = _; rw [map_add]
          map_smul' := fun d p => by
            change Submodule.liftQ _ _ _ (d • p.val) = _; rw [map_smul]; rfl }
      have hΛ_le : ∀ q : QX, ‖Λlin q‖ ≤ (c⁻¹ * ‖φ‖) * ‖θ q‖ := by
        rintro ⟨v⟩
        refine Quotient.inductionOn' v fun t => ?_
        calc ‖pairMorphism φ t‖ ≤ ‖φ‖ * modProjTensorNorm actX actF t :=
              norm_pairMorphism_le hF hφ t
          _ ≤ ‖φ‖ * (c⁻¹ * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t)) :=
              mul_le_mul_of_nonneg_left (hC t) (norm_nonneg φ)
          _ = (c⁻¹ * ‖φ‖) * ‖θ ⟨Submodule.Quotient.mk t⟩‖ := by
              change _ = (c⁻¹ * ‖φ‖) * modProjTensorNorm actY actF _; ring
      let S : Submodule ℂ QY := LinearMap.range θ
      have hwell : ∀ u : S, ∀ q₁ q₂ : QX, θ q₁ = u.1 → θ q₂ = u.1 → Λlin q₁ = Λlin q₂ := by
        intro u q₁ q₂ h₁ h₂
        have h := hΛ_le (q₁ - q₂)
        rw [map_sub Λlin, map_sub θ, h₁, h₂, sub_self, norm_zero, mul_zero, norm_le_zero_iff,
          sub_eq_zero] at h
        exact h
      let μlin : S →ₗ[ℂ] ℂ :=
        { toFun := fun u => Λlin u.2.choose
          map_add' := fun u₁ u₂ => by
            have h : θ (u₁.2.choose + u₂.2.choose) = (u₁ + u₂).1 := by
              rw [map_add, u₁.2.choose_spec, u₂.2.choose_spec]; rfl
            rw [hwell (u₁ + u₂) _ _ (u₁ + u₂).2.choose_spec h, map_add]
          map_smul' := fun d u => by
            have h : θ (d • u.2.choose) = (d • u).1 := by
              rw [map_smul, u.2.choose_spec]; rfl
            rw [hwell (d • u) _ _ (d • u).2.choose_spec h, map_smul]; rfl }
      have hμ_apply : ∀ q : QX, μlin ⟨θ q, ⟨q, rfl⟩⟩ = Λlin q := fun q =>
        hwell ⟨θ q, ⟨q, rfl⟩⟩ _ q (⟨θ q, ⟨q, rfl⟩⟩ : S).2.choose_spec rfl
      let μ₀ : StrongDual ℂ S := LinearMap.mkContinuous μlin (c⁻¹ * ‖φ‖) fun u => by
        calc ‖μlin u‖ = ‖Λlin u.2.choose‖ := rfl
          _ ≤ (c⁻¹ * ‖φ‖) * ‖θ u.2.choose‖ := hΛ_le _
          _ = (c⁻¹ * ‖φ‖) * ‖u‖ := by
              have hu : θ u.2.choose = u.1 := u.2.choose_spec; rw [hu]; rfl
      obtain ⟨Γ, hΓext, _⟩ := exists_extension_norm_eq S μ₀
      let ψ : Y →L[ℂ] StrongDual ℂ F :=
        LinearMap.mkContinuous
          { toFun := fun y =>
              LinearMap.mkContinuous
                { toFun := fun z => Γ ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ y z)⟩
                  map_add' := fun z₁ z₂ => by
                    rw [TensorProduct.tmul_add]
                    exact map_add Γ ⟨Submodule.Quotient.mk _⟩ ⟨Submodule.Quotient.mk _⟩
                  map_smul' := fun d z => by
                    rw [TensorProduct.tmul_smul]
                    exact map_smul Γ d ⟨Submodule.Quotient.mk _⟩ }
                (‖Γ‖ * ‖y‖) fun z =>
                  ((Γ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                    (modProjTensorNorm_tmul_le actY actF y z) (norm_nonneg Γ))).trans_eq
                    (mul_assoc _ _ _).symm
            map_add' := fun y₁ y₂ => by
              ext z; change Γ ⟨Submodule.Quotient.mk _⟩ = _
              rw [TensorProduct.add_tmul]
              exact map_add Γ ⟨Submodule.Quotient.mk _⟩ ⟨Submodule.Quotient.mk _⟩
            map_smul' := fun d y => by
              ext z; change Γ ⟨Submodule.Quotient.mk _⟩ = _
              have hst : (d • y) ⊗ₜ[ℂ] z = d • (y ⊗ₜ[ℂ] z) := TensorProduct.smul_tmul' d y z
              exact (congrArg (fun w => Γ ⟨Submodule.Quotient.mk w⟩) hst).trans
                (map_smul Γ d ⟨Submodule.Quotient.mk (y ⊗ₜ[ℂ] z)⟩) }
          ‖Γ‖ fun y => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z =>
          ((Γ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (modProjTensorNorm_tmul_le actY actF y z) (norm_nonneg Γ))).trans_eq
            (mul_assoc _ _ _).symm
      refine ⟨ψ, fun y a => ?_, ?_⟩
      · apply ContinuousLinearMap.ext; intro z
        have hsub : TensorProduct.tmul ℂ (actY y a) z - TensorProduct.tmul ℂ y (actF a z) ∈
            modProjKer actY actF :=
          modProjTensorNorm_eq_zero_of_mem actY actF (Submodule.subset_span ⟨y, a, z, rfl⟩)
        exact congrArg Γ (congrArg ModProjQuot.mk ((Submodule.Quotient.eq _).mpr hsub))
      · ext x z
        let qx : QX := ⟨Submodule.Quotient.mk (TensorProduct.tmul ℂ x z)⟩
        exact (hΓext ⟨θ qx, ⟨qx, rfl⟩⟩).trans (hμ_apply qx)
    · intro hinj
      obtain ⟨C, hC⟩ :=
        exists_uniform_const_of_isStrictlyInjective (dualAct_isRightBanachModule hF) hinj
      have hlow := (isStrictlyInjectiveWith_dual_iff hF hC.1).mp hC
      intro X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso
      refine ⟨(C + 1)⁻¹, inv_pos.mpr (by linarith [hC.1]), fun t => ?_⟩
      rw [inv_mul_le_iff₀ (by linarith [hC.1])]
      calc modProjTensorNorm actX actF t
          ≤ C * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) :=
            hlow X actX hX Y actY hY ξ hξ hiso t
        _ ≤ (C + 1) * modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t) :=
            mul_le_mul_of_nonneg_right (by linarith) (modProjTensorNorm_nonneg actY actF _)
  have hiff : IsStrictlyFlat actF ↔ IsStrictlyInjectiveDual actF := by
    rw [hmain]
    refine ⟨fun h => ⟨dualAct hF, dualAct_isDual hF, dualAct_isRightBanachModule hF, h⟩, ?_⟩
    rintro ⟨actR, hdual, _, h⟩
    rwa [dualAct_unique (dualAct_isDual hF) hdual]
  refine ⟨hiff, fun hflat => ⟨dualAct hF, dualAct_isDual hF, dualAct_isRightBanachModule hF, ?_⟩⟩
  obtain ⟨C₀, hC₀⟩ := exists_uniform_const_of_isStrictlyInjective
    (dualAct_isRightBanachModule hF) (hmain.mp hflat)
  rw [dualStrictInjectivityConst_eq hF]
  let S : Set ℝ := {C : ℝ | IsStrictlyInjectiveWith (dualAct hF) C}
  have hne : S.Nonempty := ⟨C₀, hC₀⟩
  have hbdd : BddBelow S := ⟨0, fun C hC => hC.1⟩
  have hnn : 0 ≤ sInf S := le_csInf hne fun C hC => hC.1
  refine (isStrictlyInjectiveWith_dual_iff hF hnn).mpr ?_
  intro X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso t
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let r : ℝ := modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t)
  have hrnn : 0 ≤ r := modProjTensorNorm_nonneg actY actF (LinearMap.rTensor F ξ.toLinearMap t)
  have hr1 : 0 < r + 1 := by linarith
  have hδ : 0 < ε / (r + 1) := div_pos hε hr1
  obtain ⟨C, hCS, hClt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hδ)
  have h1 : modProjTensorNorm actX actF t ≤ C * r :=
    (isStrictlyInjectiveWith_dual_iff hF hCS.1).mp hCS X actX hX Y actY hY ξ hξ hiso t
  have h2 : C * r ≤ (sInf S + ε / (r + 1)) * r := mul_le_mul_of_nonneg_right hClt.le hrnn
  have hfrac : ε / (r + 1) * r ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr1]; nlinarith
  linarith

/-- Duality between metric flatness of a left Banach `A`-module `F` and metric injectivity of its
topological dual `F*`, together with the characterization `inj_A(F*) = 1` whenever `F` is
nontrivial. -/
theorem metricallyFlat_iff_dual_metricallyInjective {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F}
    (hF : IsLeftBanachModule actF) :
    (IsMetricallyFlat actF ↔ IsMetricallyInjectiveDual actF) ∧
    (Nontrivial F → (IsMetricallyFlat actF ↔
      IsStrictlyInjectiveDual actF ∧ dualStrictInjectivityConst actF = 1)) := by
  have hiff1 : IsMetricallyFlat actF ↔ IsStrictlyInjectiveWith (dualAct hF) 1 := by
    rw [isMetricallyFlat_iff_algebraic, isStrictlyInjectiveWith_dual_iff hF zero_le_one]
    simp only [one_mul]
  have hdual_iff : IsMetricallyFlat actF ↔ IsMetricallyInjectiveDual actF := by
    rw [hiff1]
    refine ⟨fun h => ⟨dualAct hF, dualAct_isDual hF, dualAct_isRightBanachModule hF, h⟩, ?_⟩
    rintro ⟨actR, hdual, _, h⟩
    rwa [dualAct_unique (dualAct_isDual hF) hdual]
  have hge_one : Nontrivial F → ∀ {C : ℝ}, IsStrictlyInjectiveWith (dualAct hF) C → 1 ≤ C := by
    intro hnt C ⟨hC, hinj⟩
    obtain ⟨z, hz⟩ := exists_ne (0 : F)
    obtain ⟨φ₀, hφ₀n, _⟩ := exists_dual_vector ℂ z (norm_ne_zero_iff.mpr hz)
    have hφ₀_ne : ‖φ₀‖ ≠ 0 := by rw [hφ₀n]; exact one_ne_zero
    obtain ⟨ψ, _, hψc, hψn⟩ := hinj (StrongDual ℂ F) (dualAct hF) (dualAct_isRightBanachModule hF)
      (StrongDual ℂ F) (dualAct hF) (dualAct_isRightBanachModule hF)
      (ContinuousLinearMap.id ℂ _) (fun _ _ => rfl) isometry_id
      (ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    have hψ_eq : ψ = ContinuousLinearMap.id ℂ _ := by simpa using hψc
    rw [hψ_eq] at hψn
    have h1 : ‖φ₀‖ ≤ ‖ContinuousLinearMap.id ℂ (StrongDual ℂ F)‖ * ‖φ₀‖ :=
      (ContinuousLinearMap.id ℂ _).le_opNorm φ₀
    rw [hφ₀n, mul_one] at h1
    have h2 : (1 : ℝ) ≤ C * 1 :=
      h1.trans (hψn.trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_id_le) hC))
    linarith
  refine ⟨hdual_iff, fun hnt => ?_⟩
  constructor
  · intro hm
    have h1 : IsStrictlyInjectiveWith (dualAct hF) 1 := hiff1.mp hm
    refine ⟨⟨dualAct hF, dualAct_isDual hF, dualAct_isRightBanachModule hF,
      fun X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso φ hφ => by
        obtain ⟨ψ, hψm, hψc, _⟩ := h1.2 X actX hX Y actY hY ξ hξ hiso φ hφ
        exact ⟨ψ, hψm, hψc⟩⟩, ?_⟩
    rw [dualStrictInjectivityConst_eq hF]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun C hC => hC.1⟩ h1
    · exact le_csInf ⟨1, h1⟩ fun C hC => hge_one hnt hC
  · rintro ⟨⟨actR, hdual, _, hinj⟩, hconst⟩
    rw [← dualAct_unique (dualAct_isDual hF) hdual] at hinj
    rw [hiff1, ← hconst, dualStrictInjectivityConst_eq hF]
    let S : Set ℝ := {C : ℝ | IsStrictlyInjectiveWith (dualAct hF) C}
    have hne : S.Nonempty := by
      by_contra hempty
      have h0 : sInf S = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sInf_empty]
      have h1 : sInf S = 1 := (dualStrictInjectivityConst_eq hF).symm.trans hconst
      linarith
    have hnn : 0 ≤ sInf S := le_csInf hne fun C hC => hC.1
    refine (isStrictlyInjectiveWith_dual_iff hF hnn).mpr ?_
    intro X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso t
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let r : ℝ := modProjTensorNorm actY actF (LinearMap.rTensor F ξ.toLinearMap t)
    have hrnn : 0 ≤ r := modProjTensorNorm_nonneg actY actF (LinearMap.rTensor F ξ.toLinearMap t)
    have hr1 : 0 < r + 1 := by linarith
    obtain ⟨C, hCS, hClt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf S) (div_pos hε hr1))
    have h1 : modProjTensorNorm actX actF t ≤ C * r :=
      (isStrictlyInjectiveWith_dual_iff hF hCS.1).mp hCS X actX hX Y actY hY ξ hξ hiso t
    have h2 : C * r ≤ (sInf S + ε / (r + 1)) * r := mul_le_mul_of_nonneg_right hClt.le hrnn
    have hfrac : ε / (r + 1) * r ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr1]; nlinarith
    linarith

/-! ### Section 2: Complex Riesz-Markov Borel extension and Rutovitz lower bounds -/

private noncomputable def radialClamp (B : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ B then z else ((B / ‖z‖ : ℝ) : ℂ) * z

private lemma continuous_radialClamp {B : ℝ} (hB : 0 ≤ B) : Continuous (radialClamp B) := by
  by_cases hB0 : B = 0
  · subst hB0
    have heq : radialClamp 0 = fun _ => (0 : ℂ) := by
      ext z; unfold radialClamp
      split_ifs with h
      · exact norm_le_zero_iff.mp h
      · simp
    rw [heq]; exact continuous_const
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have heq : radialClamp B = fun z : ℂ => ((B / max B ‖z‖ : ℝ) : ℂ) * z := by
      ext z; unfold radialClamp
      split_ifs with h
      · rw [max_eq_left h, div_self (ne_of_gt hBpos), Complex.ofReal_one, one_mul]
      · rw [max_eq_right (le_of_not_ge h)]
    rw [heq]
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_id
    exact continuous_const.div (continuous_const.max continuous_norm) fun z =>
      ne_of_gt (lt_of_lt_of_le hBpos (le_max_left B ‖z‖))

private lemma norm_radialClamp_le {B : ℝ} (hB : 0 ≤ B) (z : ℂ) : ‖radialClamp B z‖ ≤ B := by
  unfold radialClamp
  split_ifs with h
  · exact h
  · have hz : 0 < ‖z‖ := lt_of_le_of_lt hB (lt_of_not_ge h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hB hz.le),
      div_mul_cancel₀ B (ne_of_gt hz)]

private lemma radialClamp_of_le {B : ℝ} {z : ℂ} (hz : ‖z‖ ≤ B) : radialClamp B z = z :=
  if_pos hz

private lemma norm_radialClamp_sub_of_le {B : ℝ} (hB : 0 ≤ B) (w : ℂ) {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖radialClamp B w - z‖ ≤ 2 * ‖w - z‖ := by
  unfold radialClamp
  split_ifs with hw
  · linarith [norm_nonneg (w - z)]
  · have hwn : B < ‖w‖ := lt_of_not_ge hw
    have hwpos : 0 < ‖w‖ := lt_of_le_of_lt hB hwn
    have h1 : ‖((B / ‖w‖ : ℝ) : ℂ) * w - w‖ = ‖w‖ - B := by
      have : ((B / ‖w‖ : ℝ) : ℂ) * w - w = (((B / ‖w‖ - 1 : ℝ) : ℂ)) * w := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real,
        Real.norm_of_nonpos (sub_nonpos.mpr ((div_le_one hwpos).mpr hwn.le))]
      nlinarith [div_mul_cancel₀ B (ne_of_gt hwpos)]
    have h2 : ‖w‖ - B ≤ ‖w - z‖ := by linarith [norm_sub_norm_le w z]
    calc ‖((B / ‖w‖ : ℝ) : ℂ) * w - z‖
        ≤ ‖((B / ‖w‖ : ℝ) : ℂ) * w - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub _ w _
      _ = (‖w‖ - B) + ‖w - z‖ := by rw [h1]
      _ ≤ 2 * ‖w - z‖ := by linarith

private lemma exists_continuous_L1_approx_bounded {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (σ : Measure X) [IsFiniteMeasure σ]
    [σ.WeaklyRegular] {g : X → ℂ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(X, ℂ), (∀ x, ‖f x‖ ≤ B) ∧ ∫ x, ‖f x - g x‖ ∂σ < ε := by
  have hmem : MemLp g 1 σ := MemLp.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hgB)
  have hdense : DenseRange (ContinuousMap.toLp 1 σ ℂ : C(X, ℂ) →L[ℂ] Lp ℂ 1 σ) :=
    ContinuousMap.toLp_denseRange (α := X) (E := ℂ) (μ := σ) (p := 1) ℂ ENNReal.one_ne_top
  rw [Metric.denseRange_iff] at hdense
  obtain ⟨f₀, hf₀⟩ := hdense (hmem.toLp g) (ε / 2) (half_pos hε)
  let f : C(X, ℂ) := ⟨radialClamp B ∘ f₀, (continuous_radialClamp hB).comp f₀.continuous⟩
  refine ⟨f, fun x => norm_radialClamp_le hB (f₀ x), ?_⟩
  have hint0 : Integrable (fun x => ‖f₀ x - g x‖) σ :=
    (((f₀.memLp ℂ (p := 1) (μ := σ)).integrable le_rfl).sub (hmem.integrable le_rfl)).norm
  have hint1 : Integrable (fun x => ‖f x - g x‖) σ :=
    (((f.memLp ℂ (p := 1) (μ := σ)).integrable le_rfl).sub (hmem.integrable le_rfl)).norm
  have hle : ∫ x, ‖f x - g x‖ ∂σ ≤ 2 * ∫ x, ‖f₀ x - g x‖ ∂σ := by
    rw [← integral_const_mul]
    exact integral_mono hint1 (hint0.const_mul 2) fun x =>
      norm_radialClamp_sub_of_le hB (f₀ x) (hgB x)
  have hdist : ∫ x, ‖f₀ x - g x‖ ∂σ = dist (ContinuousMap.toLp 1 σ ℂ f₀) (hmem.toLp g) := by
    rw [Lp.dist_edist, Lp.edist_def]
    have hae : (⇑(ContinuousMap.toLp 1 σ ℂ f₀) - ⇑(hmem.toLp g)) =ᵐ[σ] fun x => f₀ x - g x := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) σ f₀,
        hmem.coeFn_toLp] with x hx₁ hx₂
      exact congrArg₂ (· - ·) hx₁ hx₂
    rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_enorm,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
        hint0.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x => by simp
  rw [dist_comm] at hf₀
  linarith

private lemma exists_signed_riesz_measures {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (ψ : StrongDual ℝ C(X, ℝ)) :
    ∃ μ₁ μ₂ : Measure X,
      IsFiniteMeasure μ₁ ∧ μ₁.Regular ∧ IsFiniteMeasure μ₂ ∧ μ₂.Regular ∧
      ∀ f : C(X, ℝ), ψ f = (∫ x, f x ∂μ₁) - (∫ x, f x ∂μ₂) := by
  let posSet : C(X, ℝ) → Set ℝ := fun f => {r | ∃ h : C(X, ℝ), 0 ≤ h ∧ h ≤ f ∧ r = ψ h}
  have hne : ∀ {f : C(X, ℝ)}, 0 ≤ f → (posSet f).Nonempty := fun hf =>
    ⟨0, 0, le_rfl, hf, (map_zero ψ).symm⟩
  have hbdd : ∀ {f : C(X, ℝ)}, 0 ≤ f → BddAbove (posSet f) := fun {f} hf => by
    refine ⟨‖ψ‖ * ‖f‖, ?_⟩
    rintro _ ⟨h, hh0, hhf, rfl⟩
    have hnorm : ‖h‖ ≤ ‖f‖ := (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ h x from hh0 x)]
      exact (hhf x).trans (le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm f x))
    exact (le_abs_self _).trans ((ψ.le_opNorm h).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg ψ)))
  let posPart : C(X, ℝ) → ℝ := fun f => sSup (posSet f)
  have hpos_nonneg : ∀ {f : C(X, ℝ)}, 0 ≤ f → 0 ≤ posPart f := fun hf =>
    le_csSup (hbdd hf) ⟨0, le_rfl, hf, (map_zero ψ).symm⟩
  have hpos_ge : ∀ {f : C(X, ℝ)}, 0 ≤ f → ψ f ≤ posPart f := fun {f} hf =>
    le_csSup (hbdd hf) ⟨f, hf, le_rfl, rfl⟩
  have hpos_add : ∀ {f₁ f₂ : C(X, ℝ)}, 0 ≤ f₁ → 0 ≤ f₂ →
      posPart (f₁ + f₂) = posPart f₁ + posPart f₂ := by
    intro f₁ f₂ hf₁ hf₂
    have hf12 : 0 ≤ f₁ + f₂ := add_nonneg hf₁ hf₂
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne hf12) ?_
      rintro _ ⟨h, hh0, hh12, rfl⟩
      let h₁ : C(X, ℝ) := h ⊓ f₁
      let h₂ : C(X, ℝ) := h - h₁
      have hh₁0 : 0 ≤ h₁ := le_inf hh0 hf₁
      have hh₁f : h₁ ≤ f₁ := inf_le_right
      have hh₂0 : 0 ≤ h₂ := fun x => sub_nonneg.mpr (min_le_left (h x) (f₁ x))
      have hh₂f : h₂ ≤ f₂ := fun x => by
        change h x - min (h x) (f₁ x) ≤ f₂ x
        rcases min_cases (h x) (f₁ x) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, sub_self]; exact hf₂ x
        · have h12x : h x ≤ f₁ x + f₂ x := hh12 x
          change h x - min (h x) (f₁ x) ≤ f₂ x
          rw [hm]; linarith
      have hsum : h = h₁ + h₂ := by ext x; change h x = h₁ x + (h x - h₁ x); ring
      rw [hsum, map_add]
      exact add_le_add (le_csSup (hbdd hf₁) ⟨h₁, hh₁0, hh₁f, rfl⟩)
        (le_csSup (hbdd hf₂) ⟨h₂, hh₂0, hh₂f, rfl⟩)
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨_, ⟨h₁, hh₁0, hh₁f, rfl⟩, hr₁⟩ :=
        exists_lt_of_lt_csSup (hne hf₁) (sub_lt_self _ (half_pos hε))
      obtain ⟨_, ⟨h₂, hh₂0, hh₂f, rfl⟩, hr₂⟩ :=
        exists_lt_of_lt_csSup (hne hf₂) (sub_lt_self _ (half_pos hε))
      have hle : ψ (h₁ + h₂) ≤ posPart (f₁ + f₂) :=
        le_csSup (hbdd hf12) ⟨h₁ + h₂, add_nonneg hh₁0 hh₂0, add_le_add hh₁f hh₂f, rfl⟩
      rw [map_add] at hle
      linarith
  have hpos_smul : ∀ {c : ℝ} {f : C(X, ℝ)}, 0 ≤ c → 0 ≤ f →
      posPart (c • f) = c * posPart f := by
    intro c f hc hf
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp only [zero_smul, zero_mul]
      refine le_antisymm (csSup_le (hne le_rfl) ?_) (hpos_nonneg le_rfl)
      rintro _ ⟨h, hh0, hh1, rfl⟩
      rw [le_antisymm hh1 hh0, map_zero]
    · have hcf : 0 ≤ c • f := fun x => mul_nonneg hc (hf x)
      refine le_antisymm ?_ ?_
      · refine csSup_le (hne hcf) ?_
        rintro _ ⟨h, hh0, hhf, rfl⟩
        have hh' : c⁻¹ • h ≤ f := fun x =>
          (inv_mul_le_iff₀ hcpos).mpr (hhf x)
        have h1 : ψ (c⁻¹ • h) ≤ posPart f :=
          le_csSup (hbdd hf) ⟨c⁻¹ • h, fun x => mul_nonneg (inv_nonneg.mpr hc) (hh0 x), hh', rfl⟩
        rw [map_smul, smul_eq_mul] at h1
        exact (inv_mul_le_iff₀ hcpos).mp h1
      · rw [← le_div_iff₀' hcpos]
        refine csSup_le (hne hf) ?_
        rintro _ ⟨h, hh0, hhf, rfl⟩
        rw [le_div_iff₀' hcpos]
        have h1 : ψ (c • h) ≤ posPart (c • f) :=
          le_csSup (hbdd hcf) ⟨c • h, fun x => mul_nonneg hc (hh0 x),
            fun x => mul_le_mul_of_nonneg_left (hhf x) hc, rfl⟩
        simpa [map_smul, smul_eq_mul] using h1
  let fpos : C(X, ℝ) → C(X, ℝ) := fun f => f ⊔ 0
  let fneg : C(X, ℝ) → C(X, ℝ) := fun f => (-f) ⊔ 0
  have hfpos0 : ∀ f, 0 ≤ fpos f := fun _ => le_sup_right
  have hfneg0 : ∀ f, 0 ≤ fneg f := fun _ => le_sup_right
  have hfdecomp : ∀ f, f = fpos f - fneg f := fun f => by
    ext x; change f x = max (f x) 0 - max (-f x) 0
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  let Λ₁fun : C(X, ℝ) → ℝ := fun f => posPart (fpos f) - posPart (fneg f)
  have hΛ₁_of_nonneg : ∀ {f : C(X, ℝ)}, 0 ≤ f → Λ₁fun f = posPart f := fun {f} hf => by
    have h1 : fpos f = f := sup_eq_left.mpr hf
    have h2 : fneg f = 0 := sup_eq_right.mpr (fun x => neg_nonpos.mpr (hf x))
    have h0 : posPart 0 = 0 := by simpa using hpos_smul (f := 0) le_rfl le_rfl
    simp [Λ₁fun, h1, h2, h0]
  have hΛ₁_add : ∀ f g : C(X, ℝ), Λ₁fun (f + g) = Λ₁fun f + Λ₁fun g := fun f g => by
    have hid : fpos (f + g) + fneg f + fneg g = fneg (f + g) + fpos f + fpos g := by
      have h1 := hfdecomp (f + g)
      have h2 := hfdecomp f
      have h3 := hfdecomp g
      ext x
      have e1 : (f + g) x = (fpos (f + g)) x - (fneg (f + g)) x := congrArg (· x) h1
      have e2 : f x = (fpos f) x - (fneg f) x := congrArg (· x) h2
      have e3 : g x = (fpos g) x - (fneg g) x := congrArg (· x) h3
      change (fpos (f + g)) x + (fneg f) x + (fneg g) x =
        (fneg (f + g)) x + (fpos f) x + (fpos g) x
      change f x + g x = _ at e1
      linarith
    have hp := congrArg posPart hid
    rw [hpos_add (add_nonneg (hfpos0 _) (hfneg0 _)) (hfneg0 _),
      hpos_add (hfpos0 _) (hfneg0 _),
      hpos_add (add_nonneg (hfneg0 _) (hfpos0 _)) (hfpos0 _),
      hpos_add (hfneg0 _) (hfpos0 _)] at hp
    simp only [Λ₁fun]; linarith
  have hΛ₁_neg : ∀ f : C(X, ℝ), Λ₁fun (-f) = -Λ₁fun f := fun f => by
    have h : fpos (-f) = fneg f := rfl
    have h' : fneg (-f) = fpos f := by ext x; change max (- -f x) 0 = max (f x) 0; rw [neg_neg]
    simp only [Λ₁fun, h, h']; ring
  have hΛ₁_smul : ∀ (c : ℝ) (f : C(X, ℝ)), Λ₁fun (c • f) = c * Λ₁fun f := fun c f => by
    rcases le_total 0 c with hc | hc
    · have h1 : fpos (c • f) = c • fpos f := by
        ext x; change max (c * f x) 0 = c * max (f x) 0
        rw [mul_max_of_nonneg _ _ hc, mul_zero]
      have h2 : fneg (c • f) = c • fneg f := by
        ext x; change max (-(c * f x)) 0 = c * max (-f x) 0
        rw [← mul_neg, mul_max_of_nonneg _ _ hc, mul_zero]
      simp only [Λ₁fun, h1, h2, hpos_smul hc (hfpos0 f), hpos_smul hc (hfneg0 f)]; ring
    · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
      have h : c • f = -((-c) • f) := by simp
      rw [h, hΛ₁_neg]
      have h1 : fpos ((-c) • f) = (-c) • fpos f := by
        ext x; change max (-c * f x) 0 = -c * max (f x) 0
        rw [mul_max_of_nonneg _ _ hc', mul_zero]
      have h2 : fneg ((-c) • f) = (-c) • fneg f := by
        ext x; change max (-(-c * f x)) 0 = -c * max (-f x) 0
        rw [← mul_neg, mul_max_of_nonneg _ _ hc', mul_zero]
      simp only [Λ₁fun, h1, h2, hpos_smul hc' (hfpos0 f), hpos_smul hc' (hfneg0 f)]; ring
  let Λ₁cc : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => Λ₁fun f.toContinuousMap
      map_add' := fun f g => hΛ₁_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => hΛ₁_smul c f.toContinuousMap }
    fun f hf => by
      change 0 ≤ Λ₁fun f.toContinuousMap
      rw [hΛ₁_of_nonneg (fun x => hf x)]
      exact hpos_nonneg (fun x => hf x)
  let Λ₂cc : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => Λ₁fun f.toContinuousMap - ψ f.toContinuousMap
      map_add' := fun f g => by
        change Λ₁fun (f.toContinuousMap + g.toContinuousMap) -
          ψ (f.toContinuousMap + g.toContinuousMap) = _
        rw [hΛ₁_add, map_add]; ring
      map_smul' := fun c f => by
        change Λ₁fun (c • f.toContinuousMap) - ψ (c • f.toContinuousMap) = c * _
        rw [hΛ₁_smul, map_smul, smul_eq_mul]; ring }
    fun f hf => by
      change 0 ≤ Λ₁fun f.toContinuousMap - ψ f.toContinuousMap
      rw [hΛ₁_of_nonneg (fun x => hf x), sub_nonneg]
      exact hpos_ge (fun x => hf x)
  let μ₁ : Measure X := RealRMK.rieszMeasure Λ₁cc
  let μ₂ : Measure X := RealRMK.rieszMeasure Λ₂cc
  let oneCC : C_c(X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨lt_of_le_of_lt
    (RealRMK.rieszMeasure_le_of_eq_one Λ₁cc (f := oneCC) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top⟩
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨lt_of_le_of_lt
    (RealRMK.rieszMeasure_le_of_eq_one Λ₂cc (f := oneCC) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top⟩
  refine ⟨μ₁, μ₂, hfin₁, RealRMK.regular_rieszMeasure Λ₁cc, hfin₂,
    RealRMK.regular_rieszMeasure Λ₂cc, fun f => ?_⟩
  let fcc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hi₁ : ∫ x, f x ∂μ₁ = Λ₁fun f := RealRMK.integral_rieszMeasure Λ₁cc fcc
  have hi₂ : ∫ x, f x ∂μ₂ = Λ₁fun f - ψ f := RealRMK.integral_rieszMeasure Λ₂cc fcc
  linarith

private structure ComplexRieszRep {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (φ : StrongDual ℂ C(X, ℂ)) where
  μ : Fin 4 → Measure X
  fin : ∀ k, IsFiniteMeasure (μ k)
  reg : ∀ k, (μ k).Regular
  eq_continuous : ∀ f : C(X, ℂ),
    φ f = ((∫ x, f x ∂μ 0) - (∫ x, f x ∂μ 1)) +
      Complex.I * ((∫ x, f x ∂μ 2) - (∫ x, f x ∂μ 3))

private noncomputable def complexRieszRep {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ)) :
    ComplexRieszRep φ := by
  let toC : C(X, ℝ) →L[ℝ] C(X, ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f => ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
        map_add' := fun f g => by ext x; simp
        map_smul' := fun c f => by ext x; simp }
      1 fun f => by
        rw [one_mul]
        refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => ?_
        simpa using ContinuousMap.norm_coe_le_norm f x
  let ψRe : StrongDual ℝ C(X, ℝ) := Complex.reCLM.comp (φ.restrictScalars ℝ |>.comp toC)
  let ψIm : StrongDual ℝ C(X, ℝ) := Complex.imCLM.comp (φ.restrictScalars ℝ |>.comp toC)
  have hRe := exists_signed_riesz_measures ψRe
  have hIm := exists_signed_riesz_measures ψIm
  let μ₀ := hRe.choose
  let μ₁ := hRe.choose_spec.choose
  let hReP := hRe.choose_spec.choose_spec
  let μ₂ := hIm.choose
  let μ₃ := hIm.choose_spec.choose
  let hImP := hIm.choose_spec.choose_spec
  refine
    { μ := ![μ₀, μ₁, μ₂, μ₃]
      fin := fun k => by fin_cases k; exacts [hReP.1, hReP.2.2.1, hImP.1, hImP.2.2.1]
      reg := fun k => by fin_cases k; exacts [hReP.2.1, hReP.2.2.2.1, hImP.2.1, hImP.2.2.2.1]
      eq_continuous := fun f => ?_ }
  have _ := hReP.1; have _ := hReP.2.2.1; have _ := hImP.1; have _ := hImP.2.2.1
  let fRe : C(X, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(X, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hf_split : f = toC fRe + Complex.I • toC fIm := by
    ext x; change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm]; exact (Complex.re_add_im (f x)).symm
  have hreal : ∀ g : C(X, ℝ), φ (toC g) =
      ((∫ x, (g x : ℂ) ∂μ₀) - (∫ x, (g x : ℂ) ∂μ₁)) +
      Complex.I * ((∫ x, (g x : ℂ) ∂μ₂) - (∫ x, (g x : ℂ) ∂μ₃)) := fun g => by
    have hr := hReP.2.2.2.2 g
    have hi := hImP.2.2.2.2 g
    have hint : ∀ ν : Measure X, ∫ x, (g x : ℂ) ∂ν = ((∫ x, g x ∂ν : ℝ) : ℂ) :=
      fun ν => integral_ofReal
    rw [hint μ₀, hint μ₁, hint μ₂, hint μ₃]
    have h1 : ((ψRe g : ℝ) : ℂ) + Complex.I * ((ψIm g : ℝ) : ℂ) = φ (toC g) := by
      rw [mul_comm]; exact Complex.re_add_im (φ (toC g))
    rw [← h1, hr, hi]; push_cast; ring
  have hint_split : ∀ (ν : Measure X) [IsFiniteMeasure ν],
      ∫ x, f x ∂ν = (∫ x, (fRe x : ℂ) ∂ν) + Complex.I * (∫ x, (fIm x : ℂ) ∂ν) := fun ν _ => by
    have h1 : Integrable (fun x => (fRe x : ℂ)) ν :=
      ((toC fRe).memLp ℂ (p := 1) (μ := ν)).integrable le_rfl
    have h2 : Integrable (fun x => (fIm x : ℂ)) ν :=
      ((toC fIm).memLp ℂ (p := 1) (μ := ν)).integrable le_rfl
    have heq : (fun x => f x) = fun x => (fRe x : ℂ) + Complex.I * (fIm x : ℂ) := by
      ext x; rw [mul_comm]; exact (Complex.re_add_im (f x)).symm
    rw [heq, integral_add h1 (h2.const_mul Complex.I), integral_const_mul]
  calc φ f = φ (toC fRe) + Complex.I * φ (toC fIm) := by
        conv_lhs => rw [hf_split]
        rw [map_add, map_smul, smul_eq_mul]
    _ = ((∫ x, f x ∂μ₀) - (∫ x, f x ∂μ₁)) +
        Complex.I * ((∫ x, f x ∂μ₂) - (∫ x, f x ∂μ₃)) := by
        rw [hreal fRe, hreal fIm, hint_split μ₀, hint_split μ₁, hint_split μ₂, hint_split μ₃]
        ring

private noncomputable def rieszBorelExt {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ))
    (g : X → ℂ) : ℂ :=
  let R := complexRieszRep φ
  ((∫ x, g x ∂R.μ 0) - (∫ x, g x ∂R.μ 1)) +
    Complex.I * ((∫ x, g x ∂R.μ 2) - (∫ x, g x ∂R.μ 3))

private lemma rieszBorelExt_continuous {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ))
    (f : C(X, ℂ)) : rieszBorelExt φ f = φ f :=
  ((complexRieszRep φ).eq_continuous f).symm

private noncomputable def rieszTotalMeasure {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ)) : Measure X :=
  let R := complexRieszRep φ
  (R.μ 0 + R.μ 1) + (R.μ 2 + R.μ 3)

private lemma rieszTotalMeasure_finite_regular {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ)) :
    IsFiniteMeasure (rieszTotalMeasure φ) ∧ (rieszTotalMeasure φ).Regular := by
  let R := complexRieszRep φ
  have _ := R.fin 0; have _ := R.fin 1; have _ := R.fin 2; have _ := R.fin 3
  have _ := R.reg 0; have _ := R.reg 1; have _ := R.reg 2; have _ := R.reg 3
  dsimp [rieszTotalMeasure]
  exact ⟨inferInstance, inferInstance⟩

private lemma norm_rieszBorelExt_sub_le_total {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ))
    {g₁ g₂ : X → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) {B : ℝ}
    (hb₁ : ∀ x, ‖g₁ x‖ ≤ B) (hb₂ : ∀ x, ‖g₂ x‖ ≤ B) :
    ‖rieszBorelExt φ g₁ - rieszBorelExt φ g₂‖ ≤
      ∫ x, ‖g₁ x - g₂ x‖ ∂rieszTotalMeasure φ := by
  let R := complexRieszRep φ
  have _ := R.fin 0; have _ := R.fin 1; have _ := R.fin 2; have _ := R.fin 3
  have hint : ∀ k : Fin 4, Integrable g₁ (R.μ k) ∧ Integrable g₂ (R.μ k) := fun k =>
    have _ := R.fin k
    ⟨Integrable.of_bound hg₁.aestronglyMeasurable B (Eventually.of_forall hb₁),
     Integrable.of_bound hg₂.aestronglyMeasurable B (Eventually.of_forall hb₂)⟩
  have hdiff : rieszBorelExt φ g₁ - rieszBorelExt φ g₂ =
      ((∫ x, (g₁ x - g₂ x) ∂R.μ 0) - (∫ x, (g₁ x - g₂ x) ∂R.μ 1)) +
      Complex.I * ((∫ x, (g₁ x - g₂ x) ∂R.μ 2) - (∫ x, (g₁ x - g₂ x) ∂R.μ 3)) := by
    dsimp [rieszBorelExt]
    rw [integral_sub (hint 0).1 (hint 0).2, integral_sub (hint 1).1 (hint 1).2,
      integral_sub (hint 2).1 (hint 2).2, integral_sub (hint 3).1 (hint 3).2]
    ring
  have hni : ∀ k : Fin 4, Integrable (fun x => ‖g₁ x - g₂ x‖) (R.μ k) := fun k =>
    ((hint k).1.sub (hint k).2).norm
  have hsum : ∫ x, ‖g₁ x - g₂ x‖ ∂rieszTotalMeasure φ =
      ((∫ x, ‖g₁ x - g₂ x‖ ∂R.μ 0) + (∫ x, ‖g₁ x - g₂ x‖ ∂R.μ 1)) +
      ((∫ x, ‖g₁ x - g₂ x‖ ∂R.μ 2) + (∫ x, ‖g₁ x - g₂ x‖ ∂R.μ 3)) := by
    dsimp [rieszTotalMeasure]
    have h01 : Integrable (fun x => ‖g₁ x - g₂ x‖) (R.μ 0 + R.μ 1) := (hni 0).add_measure (hni 1)
    have h23 : Integrable (fun x => ‖g₁ x - g₂ x‖) (R.μ 2 + R.μ 3) := (hni 2).add_measure (hni 3)
    rw [integral_add_measure h01 h23, integral_add_measure (hni 0) (hni 1),
      integral_add_measure (hni 2) (hni 3)]
  rw [hdiff, hsum]
  calc ‖((∫ x, (g₁ x - g₂ x) ∂R.μ 0) - (∫ x, (g₁ x - g₂ x) ∂R.μ 1)) +
        Complex.I * ((∫ x, (g₁ x - g₂ x) ∂R.μ 2) - (∫ x, (g₁ x - g₂ x) ∂R.μ 3))‖
      ≤ ‖(∫ x, (g₁ x - g₂ x) ∂R.μ 0) - (∫ x, (g₁ x - g₂ x) ∂R.μ 1)‖ +
        ‖Complex.I * ((∫ x, (g₁ x - g₂ x) ∂R.μ 2) - (∫ x, (g₁ x - g₂ x) ∂R.μ 3))‖ :=
        norm_add_le _ _
    _ ≤ (‖∫ x, (g₁ x - g₂ x) ∂R.μ 0‖ + ‖∫ x, (g₁ x - g₂ x) ∂R.μ 1‖) +
        (‖∫ x, (g₁ x - g₂ x) ∂R.μ 2‖ + ‖∫ x, (g₁ x - g₂ x) ∂R.μ 3‖) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ ((∫ x, ‖g₁ x - g₂ x‖ ∂R.μ 0) + (∫ x, ‖g₁ x - g₂ x‖ ∂R.μ 1)) +
        ((∫ x, ‖g₁ x - g₂ x‖ ∂R.μ 2) + (∫ x, ‖g₁ x - g₂ x‖ ∂R.μ 3)) :=
        add_le_add (add_le_add (norm_integral_le_integral_norm _)
            (norm_integral_le_integral_norm _))
          (add_le_add (norm_integral_le_integral_norm _)
            (norm_integral_le_integral_norm _))

private lemma integral_le_of_measure_le {X : Type u} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure ν] (h : μ ≤ ν) {u : X → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hint : Integrable u ν) : ∫ x, u x ∂μ ≤ ∫ x, u x ∂ν := by
  have _ : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (h Set.univ) (measure_lt_top ν Set.univ)⟩
  have hintμ : Integrable u μ := hint.mono_measure h
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0) hintμ.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0) hint.aestronglyMeasurable]
  have hlt : ∫⁻ x, ENNReal.ofReal (u x) ∂ν < ∞ := by
    have heq : (fun x => ENNReal.ofReal (u x)) = fun x => ‖u x‖ₑ := by
      ext x; exact (Real.enorm_eq_ofReal (hu0 x)).symm
    rw [heq]; exact hint.2
  exact ENNReal.toReal_mono hlt.ne (lintegral_mono' h le_rfl)

private lemma norm_rieszBorelExt_le {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ))
    {g : X → ℂ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B) :
    ‖rieszBorelExt φ g‖ ≤ ‖φ‖ * B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ⟨hfin, hreg⟩ := rieszTotalMeasure_finite_regular φ
  obtain ⟨f, hfB, hferr⟩ :=
    exists_continuous_L1_approx_bounded (rieszTotalMeasure φ) hg hB hgB hε
  have h1 : ‖rieszBorelExt φ f - rieszBorelExt φ g‖ ≤
      ∫ x, ‖f x - g x‖ ∂rieszTotalMeasure φ :=
    norm_rieszBorelExt_sub_le_total φ f.continuous.measurable hg hfB hgB
  have h2 : ‖rieszBorelExt φ f‖ ≤ ‖φ‖ * B := by
    rw [rieszBorelExt_continuous]
    refine (φ.le_opNorm f).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg φ))
    exact (ContinuousMap.norm_le f hB).mpr hfB
  have h3 : ‖rieszBorelExt φ g‖ ≤
      ‖rieszBorelExt φ f‖ + ‖rieszBorelExt φ f - rieszBorelExt φ g‖ := by
    rw [norm_sub_rev]; exact norm_le_insert' _ _
  linarith

private lemma rieszBorelExt_linear_func {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ₁ φ₂ : StrongDual ℂ C(X, ℂ))
    (c : ℂ) {g : X → ℂ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B) :
    rieszBorelExt (φ₁ + φ₂) g = rieszBorelExt φ₁ g + rieszBorelExt φ₂ g ∧
    rieszBorelExt (c • φ₁) g = c * rieszBorelExt φ₁ g := by
  constructor
  · refine eq_of_forall_dist_le fun ε hε => ?_
    let σ := (rieszTotalMeasure (φ₁ + φ₂) + rieszTotalMeasure φ₁) + rieszTotalMeasure φ₂
    have ⟨_, _⟩ := rieszTotalMeasure_finite_regular (φ₁ + φ₂)
    have ⟨_, _⟩ := rieszTotalMeasure_finite_regular φ₁
    have ⟨_, _⟩ := rieszTotalMeasure_finite_regular φ₂
    have _ : IsFiniteMeasure σ := inferInstance
    have _ : σ.Regular := inferInstance
    obtain ⟨f, hfB, hferr⟩ :=
      exists_continuous_L1_approx_bounded σ hg hB hgB (by linarith : 0 < ε / 3)
    have hintσ : Integrable (fun x => ‖f x - g x‖) σ :=
      Integrable.of_bound (f.continuous.measurable.sub hg).norm.aestronglyMeasurable (2 * B)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hfB x, hgB x]))
    have hd12 : ‖rieszBorelExt (φ₁ + φ₂) f - rieszBorelExt (φ₁ + φ₂) g‖ < ε / 3 :=
      lt_of_le_of_lt ((norm_rieszBorelExt_sub_le_total (φ₁ + φ₂) f.continuous.measurable hg
        hfB hgB).trans (integral_le_of_measure_le
          (Measure.le_add_right (Measure.le_add_right le_rfl))
          (fun _ => norm_nonneg _) hintσ)) hferr
    have hd1 : ‖rieszBorelExt φ₁ f - rieszBorelExt φ₁ g‖ < ε / 3 :=
      lt_of_le_of_lt ((norm_rieszBorelExt_sub_le_total φ₁ f.continuous.measurable hg
        hfB hgB).trans (integral_le_of_measure_le
          (Measure.le_add_right (Measure.le_add_left le_rfl))
          (fun _ => norm_nonneg _) hintσ)) hferr
    have hd2 : ‖rieszBorelExt φ₂ f - rieszBorelExt φ₂ g‖ < ε / 3 :=
      lt_of_le_of_lt ((norm_rieszBorelExt_sub_le_total φ₂ f.continuous.measurable hg
        hfB hgB).trans (integral_le_of_measure_le (Measure.le_add_left le_rfl)
          (fun _ => norm_nonneg _) hintσ)) hferr
    have hf_eq : rieszBorelExt (φ₁ + φ₂) f = rieszBorelExt φ₁ f + rieszBorelExt φ₂ f := by
      simp only [rieszBorelExt_continuous]; rfl
    rw [dist_eq_norm]
    have hsplit : rieszBorelExt (φ₁ + φ₂) g - (rieszBorelExt φ₁ g + rieszBorelExt φ₂ g) =
        -(rieszBorelExt (φ₁ + φ₂) f - rieszBorelExt (φ₁ + φ₂) g) +
        (rieszBorelExt φ₁ f - rieszBorelExt φ₁ g) +
        (rieszBorelExt φ₂ f - rieszBorelExt φ₂ g) := by rw [hf_eq]; ring
    rw [hsplit]
    calc ‖-(rieszBorelExt (φ₁ + φ₂) f - rieszBorelExt (φ₁ + φ₂) g) +
          (rieszBorelExt φ₁ f - rieszBorelExt φ₁ g) +
          (rieszBorelExt φ₂ f - rieszBorelExt φ₂ g)‖
        ≤ ‖rieszBorelExt (φ₁ + φ₂) f - rieszBorelExt (φ₁ + φ₂) g‖ +
          ‖rieszBorelExt φ₁ f - rieszBorelExt φ₁ g‖ +
          ‖rieszBorelExt φ₂ f - rieszBorelExt φ₂ g‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          simpa only [norm_neg] using norm_add_le
            (-(rieszBorelExt (φ₁ + φ₂) f - rieszBorelExt (φ₁ + φ₂) g))
            (rieszBorelExt φ₁ f - rieszBorelExt φ₁ g)
      _ ≤ ε := by linarith
  · refine eq_of_forall_dist_le fun ε hε => ?_
    let σ := rieszTotalMeasure (c • φ₁) + rieszTotalMeasure φ₁
    have ⟨_, _⟩ := rieszTotalMeasure_finite_regular (c • φ₁)
    have ⟨_, _⟩ := rieszTotalMeasure_finite_regular φ₁
    have _ : IsFiniteMeasure σ := inferInstance
    have _ : σ.Regular := inferInstance
    have hδ : 0 < ε / (‖c‖ + 2) := div_pos hε (by positivity)
    obtain ⟨f, hfB, hferr⟩ := exists_continuous_L1_approx_bounded σ hg hB hgB hδ
    have hintσ : Integrable (fun x => ‖f x - g x‖) σ :=
      Integrable.of_bound (f.continuous.measurable.sub hg).norm.aestronglyMeasurable (2 * B)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hfB x, hgB x]))
    have hdc : ‖rieszBorelExt (c • φ₁) f - rieszBorelExt (c • φ₁) g‖ ≤ ε / (‖c‖ + 2) :=
      ((norm_rieszBorelExt_sub_le_total (c • φ₁) f.continuous.measurable hg hfB hgB).trans
        (integral_le_of_measure_le (Measure.le_add_right le_rfl)
          (fun _ => norm_nonneg _) hintσ)).trans hferr.le
    have hd1 : ‖rieszBorelExt φ₁ f - rieszBorelExt φ₁ g‖ ≤ ε / (‖c‖ + 2) :=
      ((norm_rieszBorelExt_sub_le_total φ₁ f.continuous.measurable hg hfB hgB).trans
        (integral_le_of_measure_le (Measure.le_add_left le_rfl)
          (fun _ => norm_nonneg _) hintσ)).trans hferr.le
    have hf_eq : rieszBorelExt (c • φ₁) f = c * rieszBorelExt φ₁ f := by
      simp only [rieszBorelExt_continuous]; rfl
    rw [dist_eq_norm, show rieszBorelExt (c • φ₁) g - c * rieszBorelExt φ₁ g =
      -(rieszBorelExt (c • φ₁) f - rieszBorelExt (c • φ₁) g) +
      c * (rieszBorelExt φ₁ f - rieszBorelExt φ₁ g) by rw [hf_eq]; ring]
    have htri : ‖-(rieszBorelExt (c • φ₁) f - rieszBorelExt (c • φ₁) g) +
        c * (rieszBorelExt φ₁ f - rieszBorelExt φ₁ g)‖ ≤
        (1 + ‖c‖) * (ε / (‖c‖ + 2)) := by
      calc _ ≤ ‖rieszBorelExt (c • φ₁) f - rieszBorelExt (c • φ₁) g‖ +
              ‖c‖ * ‖rieszBorelExt φ₁ f - rieszBorelExt φ₁ g‖ := by
              simpa only [norm_neg, norm_mul] using norm_add_le
                (-(rieszBorelExt (c • φ₁) f - rieszBorelExt (c • φ₁) g))
                (c * (rieszBorelExt φ₁ f - rieszBorelExt φ₁ g))
        _ ≤ ε / (‖c‖ + 2) + ‖c‖ * (ε / (‖c‖ + 2)) :=
              add_le_add hdc (mul_le_mul_of_nonneg_left hd1 (norm_nonneg c))
        _ = (1 + ‖c‖) * (ε / (‖c‖ + 2)) := by ring
    refine htri.trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg c])

private lemma rieszBorelExt_add_fn {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ))
    {g₁ g₂ : X → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) {B₁ B₂ : ℝ}
    (hb₁ : ∀ x, ‖g₁ x‖ ≤ B₁) (hb₂ : ∀ x, ‖g₂ x‖ ≤ B₂) :
    rieszBorelExt φ (fun x => g₁ x + g₂ x) = rieszBorelExt φ g₁ + rieszBorelExt φ g₂ := by
  let R := complexRieszRep φ
  have hint : ∀ k : Fin 4, Integrable g₁ (R.μ k) ∧ Integrable g₂ (R.μ k) := fun k =>
    have _ := R.fin k
    ⟨Integrable.of_bound hg₁.aestronglyMeasurable B₁ (Eventually.of_forall hb₁),
     Integrable.of_bound hg₂.aestronglyMeasurable B₂ (Eventually.of_forall hb₂)⟩
  dsimp [rieszBorelExt]
  rw [integral_add (hint 0).1 (hint 0).2, integral_add (hint 1).1 (hint 1).2,
    integral_add (hint 2).1 (hint 2).2, integral_add (hint 3).1 (hint 3).2]
  ring

private lemma rieszBorelExt_smul_fn {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ))
    (c : ℂ) (g : X → ℂ) :
    rieszBorelExt φ (fun x => c * g x) = c * rieszBorelExt φ g := by
  dsimp [rieszBorelExt]
  simp only [integral_const_mul]
  ring

private lemma rieszBorelExt_mul_cont {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℂ C(X, ℂ))
    (a : C(X, ℂ)) {g : X → ℂ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B) :
    let mulA : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun h => a * h
          map_add' := mul_add a
          map_smul' := fun c h => mul_smul_comm c a h }
        ‖a‖ fun h => norm_mul_le a h
    rieszBorelExt (φ.comp mulA) g = rieszBorelExt φ (fun x => a x * g x) := by
  intro mulA
  refine eq_of_forall_dist_le fun ε hε => ?_
  let σ := rieszTotalMeasure (φ.comp mulA) + rieszTotalMeasure φ
  have ⟨_, _⟩ := rieszTotalMeasure_finite_regular (φ.comp mulA)
  have ⟨_, _⟩ := rieszTotalMeasure_finite_regular φ
  have _ : IsFiniteMeasure σ := inferInstance
  have _ : σ.Regular := inferInstance
  have hδ : 0 < ε / (‖a‖ + 2) := div_pos hε (by positivity)
  obtain ⟨f, hfB, hferr⟩ := exists_continuous_L1_approx_bounded σ hg hB hgB hδ
  have hintσ : Integrable (fun x => ‖f x - g x‖) σ :=
    Integrable.of_bound (f.continuous.measurable.sub hg).norm.aestronglyMeasurable (2 * B)
      (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hfB x, hgB x]))
  have hd1 : ‖rieszBorelExt (φ.comp mulA) f - rieszBorelExt (φ.comp mulA) g‖ ≤
      ε / (‖a‖ + 2) :=
    ((norm_rieszBorelExt_sub_le_total (φ.comp mulA) f.continuous.measurable hg hfB hgB).trans
      (integral_le_of_measure_le (Measure.le_add_right le_rfl)
        (fun _ => norm_nonneg _) hintσ)).trans hferr.le
  have hd2 : ‖rieszBorelExt φ (a * f) - rieszBorelExt φ (fun x => a x * g x)‖ ≤
      ‖a‖ * (ε / (‖a‖ + 2)) := by
    have hle := norm_rieszBorelExt_sub_le_total φ (a * f).continuous.measurable
      (a.continuous.measurable.mul hg) (B := ‖a‖ * B)
      (fun x => (norm_mul _ _).le.trans
        (mul_le_mul (ContinuousMap.norm_coe_le_norm a x) (hfB x) (norm_nonneg _) (norm_nonneg a)))
      (fun x => (norm_mul _ _).le.trans
        (mul_le_mul (ContinuousMap.norm_coe_le_norm a x) (hgB x) (norm_nonneg _) (norm_nonneg a)))
    have hintφ : Integrable (fun x => ‖f x - g x‖) (rieszTotalMeasure φ) :=
      hintσ.mono_measure (Measure.le_add_left le_rfl)
    have hintaf : Integrable (fun x => ‖(a * f) x - a x * g x‖) (rieszTotalMeasure φ) :=
      Integrable.of_bound ((a * f).continuous.measurable.sub
        (a.continuous.measurable.mul hg)).norm.aestronglyMeasurable (2 * (‖a‖ * B))
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          refine (norm_sub_le _ _).trans ?_
          have hax := ContinuousMap.norm_coe_le_norm a x
          have h1 : ‖a x * f x‖ ≤ ‖a‖ * B := (norm_mul _ _).le.trans
            (mul_le_mul hax (hfB x) (norm_nonneg _) (norm_nonneg a))
          have h2 : ‖a x * g x‖ ≤ ‖a‖ * B := (norm_mul _ _).le.trans
            (mul_le_mul hax (hgB x) (norm_nonneg _) (norm_nonneg a))
          change ‖a x * f x‖ + ‖a x * g x‖ ≤ _; linarith)
    refine hle.trans ?_
    calc ∫ x, ‖(a * f) x - a x * g x‖ ∂rieszTotalMeasure φ
        ≤ ∫ x, ‖a‖ * ‖f x - g x‖ ∂rieszTotalMeasure φ :=
          integral_mono hintaf (hintφ.const_mul ‖a‖) fun x => by
            change ‖a x * f x - a x * g x‖ ≤ _
            rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm a x) (norm_nonneg _)
      _ = ‖a‖ * ∫ x, ‖f x - g x‖ ∂rieszTotalMeasure φ := integral_const_mul _ _
      _ ≤ ‖a‖ * ∫ x, ‖f x - g x‖ ∂σ := mul_le_mul_of_nonneg_left
          (integral_le_of_measure_le (Measure.le_add_left le_rfl)
            (fun _ => norm_nonneg _) hintσ) (norm_nonneg a)
      _ ≤ ‖a‖ * (ε / (‖a‖ + 2)) := mul_le_mul_of_nonneg_left hferr.le (norm_nonneg a)
  have hf_eq : rieszBorelExt (φ.comp mulA) f = rieszBorelExt φ (a * f) :=
    (rieszBorelExt_continuous (φ.comp mulA) f).trans (rieszBorelExt_continuous φ (a * f)).symm
  rw [dist_eq_norm, show rieszBorelExt (φ.comp mulA) g - rieszBorelExt φ (fun x => a x * g x) =
    -(rieszBorelExt (φ.comp mulA) f - rieszBorelExt (φ.comp mulA) g) +
    (rieszBorelExt φ (a * f) - rieszBorelExt φ (fun x => a x * g x)) by rw [hf_eq]; ring]
  have hnd1 : ‖-(rieszBorelExt (φ.comp mulA) f - rieszBorelExt (φ.comp mulA) g)‖ ≤
      ε / (‖a‖ + 2) := by rwa [norm_neg]
  refine ((norm_add_le _ _).trans (add_le_add hnd1 hd2)).trans ?_
  calc ε / (‖a‖ + 2) + ‖a‖ * (ε / (‖a‖ + 2))
      = (1 + ‖a‖) * ε / (‖a‖ + 2) := by ring
    _ ≤ ε := (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg a])

private noncomputable def evalCLM (X : Type u) [TopologicalSpace X] [CompactSpace X] (x₀ : X) :
    StrongDual ℂ C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f x₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm f x₀

private lemma rieszBorelExt_evalCLM {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (x₀ : X) {g : X → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B) :
    rieszBorelExt (evalCLM X x₀) g = g x₀ := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  let σ := rieszTotalMeasure (evalCLM X x₀) + Measure.dirac x₀
  have ⟨_, _⟩ := rieszTotalMeasure_finite_regular (evalCLM X x₀)
  have _ : IsFiniteMeasure σ := inferInstance
  have _ : Measure.InnerRegularCompactLTTop (Measure.dirac x₀) :=
    ⟨fun A hA r hr => by
      by_cases hx : x₀ ∈ A
      · refine ⟨{x₀}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
        simpa [Measure.dirac_apply' x₀ hA.1, hx] using hr
      · simp [Measure.dirac_apply' x₀ hA.1, hx] at hr⟩
  have _ : Measure.InnerRegularCompactLTTop σ := inferInstance
  obtain ⟨f, hfB, hferr⟩ := exists_continuous_L1_approx_bounded σ hg hB hgB (half_pos hε)
  have hintσ : Integrable (fun x => ‖f x - g x‖) σ :=
    Integrable.of_bound (f.continuous.measurable.sub hg).norm.aestronglyMeasurable (2 * B)
      (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hfB x, hgB x]))
  have hd1 : ‖rieszBorelExt (evalCLM X x₀) f - rieszBorelExt (evalCLM X x₀) g‖ ≤ ε / 2 :=
    ((norm_rieszBorelExt_sub_le_total (evalCLM X x₀) f.continuous.measurable hg hfB hgB).trans
      (integral_le_of_measure_le (Measure.le_add_right le_rfl)
        (fun _ => norm_nonneg _) hintσ)).trans hferr.le
  have hd2 : ‖f x₀ - g x₀‖ ≤ ε / 2 := by
    have hdir : ∫ x, ‖f x - g x‖ ∂Measure.dirac x₀ = ‖f x₀ - g x₀‖ :=
      integral_dirac _ x₀
    rw [← hdir]
    exact (integral_le_of_measure_le (Measure.le_add_left le_rfl)
      (fun _ => norm_nonneg _) hintσ).trans hferr.le
  have hf_eq : rieszBorelExt (evalCLM X x₀) f = f x₀ := rieszBorelExt_continuous _ f
  rw [dist_eq_norm, show rieszBorelExt (evalCLM X x₀) g - g x₀ =
    -(rieszBorelExt (evalCLM X x₀) f - rieszBorelExt (evalCLM X x₀) g) + (f x₀ - g x₀) by
      rw [hf_eq]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]; linarith

/-- Properties and exact small-`n` evaluations of the Rutovitz constant `γ_ℂ(n)`:
`γ_ℂ(0) = 0`, `γ_ℂ(1) = 1`, `γ_ℂ(2) = 4 / π > 1`, and for all `n ≥ 1`,
`√(n² / (2n - 1)) ≤ γ_ℂ(n) ≤ √n` (in particular `√(n / 2) < γ_ℂ(n)`). -/
theorem rutovitzConst_values_and_bounds :
    rutovitzConst 0 = 0 ∧
    rutovitzConst 1 = 1 ∧
    rutovitzConst 2 = 4 / Real.pi ∧
    1 < rutovitzConst 2 ∧
    ∀ n : ℕ, 1 ≤ n →
      Real.sqrt ((n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)) ≤ rutovitzConst n ∧
      Real.sqrt ((n : ℝ) / 2) < rutovitzConst n ∧
      rutovitzConst n ≤ Real.sqrt (n : ℝ) := by
  let box : ∀ n : ℕ, Set (Fin n → ℝ) := fun n => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  have he_norm : ∀ t : ℝ, ‖e t‖ = 1 := fun t => by
    have : e t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      dsimp only [e]; congr 1; push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have hbox_meas : ∀ n : ℕ, volume (box n) = 1 := fun n => by
    rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]
  have hbox_vol : ∀ n : ℕ, volume.real (box n) = 1 := fun n => by
    simp [Measure.real, hbox_meas n]
  have hbox_prob : ∀ n : ℕ, IsProbabilityMeasure (volume.restrict (box n)) := fun n =>
    ⟨by rw [Measure.restrict_apply_univ, hbox_meas n]⟩
  have h0 : rutovitzConst 0 = 0 := by simp [rutovitzConst]
  have h1 : rutovitzConst 1 = 1 := by
    unfold rutovitzConst
    have hcongr : ∀ θ : Fin 1 → ℝ, ‖∑ j : Fin 1, e (θ j)‖ = 1 := fun θ => by
      rw [Fin.sum_univ_one]; exact he_norm (θ 0)
    simp_rw [show ∀ θ : Fin 1 → ℝ,
      ‖∑ j : Fin 1, Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ))‖ = 1 from hcongr]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact hbox_vol 1
  have he_int : ∀ m : ℤ, ∫ t in Set.Icc (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) = if m = 0 then 1 else 0 := by
    intro m
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    by_cases hm : m = 0
    · simp [hm]
    · rw [if_neg hm]
      let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
      have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
            (Complex.exp (c * (t : ℂ))) t := fun t _ => by
        have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) (c * 1) t := h0.const_mul c
        rw [mul_one] at h1
        have h2 := ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1).div_const c
        simpa [mul_div_cancel_right₀ _ hc] using h2
      have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_one, mul_one, show c = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hexp1]; simp
  have h1d_sin : ∫ u in Set.Icc (0 : ℝ) 1, ‖e u + 1‖ = 4 / Real.pi := by
    have hcos_abs : ∀ u : ℝ, ‖e u + 1‖ = 2 * |Real.cos (Real.pi * u)| := fun u => by
      have heq : e u + 1 = Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) *
          ((2 * Real.cos (Real.pi * u) : ℝ) : ℂ) := by
        have h2c : ((2 * Real.cos (Real.pi * u) : ℝ) : ℂ) =
            Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-(Real.pi * u) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
          push_cast; ring
        rw [h2c, mul_add, ← Complex.exp_add, ← Complex.exp_add]
        simp only [e]; congr 1
        · congr 1; push_cast; ring
        · rw [show ((Real.pi * u : ℝ) : ℂ) * Complex.I +
            ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
      rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    simp_rw [hcos_abs]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcont : Continuous (fun u : ℝ => 2 * |Real.cos (Real.pi * u)|) :=
      continuous_const.mul (continuous_abs.comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
    have hleft : ∫ u in (0 : ℝ)..(1 / 2), 2 * |Real.cos (Real.pi * u)| = 2 / Real.pi := by
      have hcongr : Set.EqOn (fun u : ℝ => 2 * |Real.cos (Real.pi * u)|)
          (fun u : ℝ => 2 * Real.cos (Real.pi * u)) (Set.uIcc 0 (1 / 2)) := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
        have hnn : 0 ≤ Real.cos (Real.pi * u) := Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [hu.1, Real.pi_pos], by nlinarith [hu.2, Real.pi_pos]⟩
        change 2 * |Real.cos (Real.pi * u)| = 2 * Real.cos (Real.pi * u)
        rw [abs_of_nonneg hnn]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun s : ℝ => 2 * Real.sin (Real.pi * s) / Real.pi)
            (2 * Real.cos (Real.pi * u)) u := fun u _ => by
        have h0 : HasDerivAt (fun s : ℝ => Real.pi * s) (Real.pi * 1) u :=
          (hasDerivAt_id u).const_mul Real.pi
        have h := (((Real.hasDerivAt_sin (Real.pi * u)).comp u h0).const_mul 2).div_const Real.pi
        have hpi := Real.pi_ne_zero
        have heq : 2 * (Real.cos (Real.pi * u) * (Real.pi * 1)) / Real.pi =
            2 * Real.cos (Real.pi * u) := by
          rw [mul_one, ← mul_assoc, mul_div_cancel_right₀ _ hpi]
        rwa [heq] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_zero,
        Real.sin_zero]
      simp
    have hright : ∫ u in (1 / 2 : ℝ)..1, 2 * |Real.cos (Real.pi * u)| = 2 / Real.pi := by
      have hcongr : Set.EqOn (fun u : ℝ => 2 * |Real.cos (Real.pi * u)|)
          (fun u : ℝ => -(2 * Real.cos (Real.pi * u))) (Set.uIcc (1 / 2) 1) := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hu
        have hnp : Real.cos (Real.pi * u) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le
            (by nlinarith [hu.1, Real.pi_pos]) (by nlinarith [hu.2, Real.pi_pos])
        change 2 * |Real.cos (Real.pi * u)| = -(2 * Real.cos (Real.pi * u))
        rw [abs_of_nonpos hnp, mul_neg]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun s : ℝ => -(2 * Real.sin (Real.pi * s) / Real.pi))
            (-(2 * Real.cos (Real.pi * u))) u := fun u _ => by
        have h0 : HasDerivAt (fun s : ℝ => Real.pi * s) (Real.pi * 1) u :=
          (hasDerivAt_id u).const_mul Real.pi
        have h :=
          ((((Real.hasDerivAt_sin (Real.pi * u)).comp u h0).const_mul 2).div_const Real.pi).neg
        have hpi := Real.pi_ne_zero
        have heq : 2 * (Real.cos (Real.pi * u) * (Real.pi * 1)) / Real.pi =
            2 * Real.cos (Real.pi * u) := by
          rw [mul_one, ← mul_assoc, mul_div_cancel_right₀ _ hpi]
        rwa [heq] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).neg.intervalIntegrable _ _)]
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, mul_one, Real.sin_pi,
        Real.sin_pi_div_two]
      simp
    rw [hleft, hright]; ring
  have h1d_shift : ∀ s : ℝ, ∫ t in Set.Icc (0 : ℝ) 1, ‖e (t - s) + 1‖ = 4 / Real.pi := by
    intro s
    have hper : Function.Periodic (fun u : ℝ => ‖e u + 1‖) 1 := fun u => by
      simp only [e]
      have : Complex.exp (2 * Real.pi * Complex.I * ((u + 1 : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, mul_one]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => ‖e u + 1‖) s]
    have h : ∫ u in (0 : ℝ) - s..(1 : ℝ) - s, ‖e u + 1‖ = ∫ u in (0 : ℝ)..1, ‖e u + 1‖ := by
      simpa [sub_eq_add_neg, add_comm] using hper.intervalIntegral_add_eq (-s) 0
    exact h.trans (by rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, h1d_sin])
  have h2 : rutovitzConst 2 = 4 / Real.pi := by
    unfold rutovitzConst
    have hfactor : ∀ θ : Fin 2 → ℝ,
        ‖∑ j : Fin 2, Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ))‖ =
        ‖e (θ 0 - θ 1) + 1‖ := fun θ => by
      rw [Fin.sum_univ_two]
      have : Complex.exp (2 * Real.pi * Complex.I * (θ 0 : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * (θ 1 : ℂ)) =
          e (θ 1) * (e (θ 0 - θ 1) + 1) := by
        simp only [e, mul_add, mul_one, ← Complex.exp_add]
        congr 1; congr 1; push_cast; ring
      rw [this, norm_mul, he_norm, one_mul]
    simp_rw [hfactor]
    let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
    have hmp : MeasurePreserving e2 (volume : Measure (Fin 2 → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      volume_preserving_finTwoArrow ℝ
    have hpre : e2 ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = box 2 := by
      ext θ; constructor
      · rintro ⟨h0, h1⟩ i _; fin_cases i; exacts [h0, h1]
      · intro h; exact ⟨h 0 trivial, h 1 trivial⟩
    have hpush : ∫ θ : Fin 2 → ℝ in box 2, ‖e (θ 0 - θ 1) + 1‖ =
        ∫ p : ℝ × ℝ in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ‖e (p.1 - p.2) + 1‖ := by
      have h := hmp.setIntegral_preimage_emb e2.measurableEmbedding
        (fun p : ℝ × ℝ => ‖e (p.1 - p.2) + 1‖) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      rw [hpre] at h; exact h
    rw [hpush]
    have hcont2 : Continuous (fun p : ℝ × ℝ => ‖e (p.1 - p.2) + 1‖) :=
      continuous_norm.comp ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_snd)))).add
        continuous_const)
    have hint2 : IntegrableOn (fun p : ℝ × ℝ => ‖e (p.1 - p.2) + 1‖)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine (MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => ‖e (p.1 - p.2) + 1‖) hint2).trans ?_
    have hswap : ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, ‖e (x - y) + 1‖ =
        ∫ y in Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc (0 : ℝ) 1, ‖e (x - y) + 1‖ :=
      MeasureTheory.integral_integral_swap (by
        rwa [Measure.prod_restrict])
    rw [hswap]
    simp_rw [h1d_shift]
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  have h2_gt : 1 < rutovitzConst 2 := by
    rw [h2, one_lt_div Real.pi_pos]; exact Real.pi_lt_four
  refine ⟨h0, h1, h2, h2_gt, fun n hn => ?_⟩
  let μn : Measure (Fin n → ℝ) := volume.restrict (box n)
  have _ : IsProbabilityMeasure μn := hbox_prob n
  let S : (Fin n → ℝ) → ℂ := fun θ => ∑ j : Fin n, e (θ j)
  have hS_cont : Continuous S := continuous_finsetSum _ fun j _ =>
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply j)))
  have hS_bdd : ∀ θ, ‖S θ‖ ≤ (n : ℝ) := fun θ =>
    (norm_sum_le _ _).trans (by simp [he_norm])
  have hprod_int : ∀ m : Fin n → ℤ,
      ∫ θ, (∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (θ j : ℂ))) ∂μn =
      if ∀ j, m j = 0 then 1 else 0 := fun m => by
    have hrestrict : μn = Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict
        (Set.Icc (0 : ℝ) 1)) := by
      dsimp only [μn, box]
      rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
        Measure.restrict_pi_pi]
    rw [hrestrict]
    have hfp := integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (fun (j : Fin n) (t : ℝ) => Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ)))
    rw [hfp]
    simp_rw [he_int]
    by_cases hall : ∀ j, m j = 0
    · rw [if_pos hall]; exact Finset.prod_eq_one fun j _ => if_pos (hall j)
    · rw [if_neg hall]
      obtain ⟨j₀, hj₀⟩ := not_forall.mp hall
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
  have he_conj : ∀ t : ℝ, starRingEnd ℂ (e t) = Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) :=
    fun t => by
      simp only [e, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
  have hpair_int : ∀ i j : Fin n,
      ∫ θ, e (θ i) * starRingEnd ℂ (e (θ j)) ∂μn = if i = j then 1 else 0 := fun i j => by
    let m : Fin n → ℤ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have hfn : ∀ θ : Fin n → ℝ, e (θ i) * starRingEnd ℂ (e (θ j)) =
        ∏ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m k : ℂ) * (θ k : ℂ)) := fun θ => by
      rw [← Complex.exp_sum, he_conj, ← Complex.exp_add]
      congr 1
      simp only [m, Int.cast_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
      have hs : ∀ a : Fin n, ∑ k : Fin n,
          2 * Real.pi * Complex.I * (if k = a then (1 : ℂ) else 0) * (θ k : ℂ) =
          2 * Real.pi * Complex.I * (θ a : ℂ) := fun a => by simp
      simp only [apply_ite (Int.cast (R := ℂ)), Int.cast_one, Int.cast_zero]
      rw [hs i, hs j]; ring
    simp_rw [hfn, hprod_int m]
    by_cases hij : i = j
    · subst hij; simp [m]
    · rw [if_neg hij, if_neg]
      intro hall; have := hall i; simp [m, hij] at this
  have hquad_int : ∀ a b c d : Fin n,
      ∫ θ, (e (θ a) * e (θ b)) * (starRingEnd ℂ (e (θ c)) * starRingEnd ℂ (e (θ d))) ∂μn =
      if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 1 else 0 := fun a b c d => by
    let m : Fin n → ℤ := fun k =>
      (if k = a then 1 else 0) + (if k = b then 1 else 0) -
      (if k = c then 1 else 0) - (if k = d then 1 else 0)
    have hfn : ∀ θ : Fin n → ℝ,
        (e (θ a) * e (θ b)) * (starRingEnd ℂ (e (θ c)) * starRingEnd ℂ (e (θ d))) =
        ∏ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m k : ℂ) * (θ k : ℂ)) := fun θ => by
      rw [← Complex.exp_sum, he_conj, he_conj, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1
      simp only [m, Int.cast_sub, Int.cast_add, sub_mul, add_mul, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs : ∀ r : Fin n, ∑ k : Fin n,
          2 * Real.pi * Complex.I * (if k = r then (1 : ℂ) else 0) * (θ k : ℂ) =
          2 * Real.pi * Complex.I * (θ r : ℂ) := fun r => by simp
      simp only [apply_ite (Int.cast (R := ℂ)), Int.cast_one, Int.cast_zero]
      rw [hs a, hs b, hs c, hs d]; ring
    simp_rw [hfn, hprod_int m]
    congr 1; apply propext
    constructor
    · intro hall
      by_cases hac : a = c
      · left; refine ⟨hac, ?_⟩
        by_contra hbd
        have hb := hall b
        subst hac
        by_cases hba : b = a
        · subst hba; simp [m, hbd] at hb
        · simp [m, hbd] at hb
      · right
        have ha := hall a
        have had : a = d := by
          by_contra had
          by_cases hab : a = b
          · subst hab; simp [m, hac, had] at ha
          · simp [m, hac, had, hab] at ha
        refine ⟨had, ?_⟩
        subst had
        by_contra hbc
        have hb := hall b
        by_cases hba : b = a
        · subst hba; simp [m, hbc] at hb
        · have h1 : (if b = a then (1 : ℤ) else 0) = 0 := if_neg hba
          have h2 : (if b = b then (1 : ℤ) else 0) = 1 := if_pos rfl
          have h3 : (if b = c then (1 : ℤ) else 0) = 0 := if_neg hbc
          dsimp only [m] at hb; rw [h1, h2, h3] at hb; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> intro k <;> simp only [m] <;> ring
  have hM2 : ∫ θ, ‖S θ‖ ^ 2 ∂μn = (n : ℝ) := by
    have hce : ((∫ θ, ‖S θ‖ ^ 2 ∂μn : ℝ) : ℂ) = (n : ℂ) := by
      rw [show (((∫ θ, ‖S θ‖ ^ 2 ∂μn : ℝ) : ℂ)) = ∫ θ, ((‖S θ‖ ^ 2 : ℝ) : ℂ) ∂μn from
        integral_ofReal.symm]
      have hsq : ∀ θ, ((‖S θ‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin n, ∑ j : Fin n, e (θ i) * starRingEnd ℂ (e (θ j)) := fun θ => by
        have hmc : ((‖S θ‖ ^ 2 : ℝ) : ℂ) = S θ * starRingEnd ℂ (S θ) := by
          simpa [sq] using (Complex.mul_conj' (S θ)).symm
        rw [hmc]
        simp only [S, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hsq]
      have hp_int : ∀ i j : Fin n,
          Integrable (fun θ : Fin n → ℝ => e (θ i) * starRingEnd ℂ (e (θ j))) μn := fun i j =>
        Integrable.of_bound
          (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_apply i)))).mul (continuous_star.comp (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_apply j)))))).aestronglyMeasurable) 1
          (Eventually.of_forall fun θ => by simp [he_norm])
      rw [integral_finsetSum (s := Finset.univ) (fun i _ =>
        integrable_finsetSum (s := Finset.univ) fun j _ => hp_int i j)]
      simp_rw [integral_finsetSum (s := Finset.univ) fun j _ => hp_int _ j, hpair_int]
      simp
    exact Complex.ofReal_injective hce
  have hM4 : ∫ θ, ‖S θ‖ ^ 4 ∂μn = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    have hce : ((∫ θ, ‖S θ‖ ^ 4 ∂μn : ℝ) : ℂ) = ((n : ℝ) * (2 * (n : ℝ) - 1) : ℝ) := by
      rw [show (((∫ θ, ‖S θ‖ ^ 4 ∂μn : ℝ) : ℂ)) = ∫ θ, ((‖S θ‖ ^ 4 : ℝ) : ℂ) ∂μn from
        integral_ofReal.symm]
      have h4 : ∀ θ, ((‖S θ‖ ^ 4 : ℝ) : ℂ) =
          ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
            (e (θ p.1) * e (θ p.2)) * (starRingEnd ℂ (e (θ q.1)) * starRingEnd ℂ (e (θ q.2))) := by
        intro θ
        have hsq : ((‖S θ‖ ^ 2 : ℝ) : ℂ) = S θ * starRingEnd ℂ (S θ) := by
          simpa [sq] using (Complex.mul_conj' (S θ)).symm
        have h4' : ((‖S θ‖ ^ 4 : ℝ) : ℂ) = (S θ * S θ) * (starRingEnd ℂ (S θ) *
            starRingEnd ℂ (S θ)) := by
          rw [show ‖S θ‖ ^ 4 = (‖S θ‖ ^ 2) * (‖S θ‖ ^ 2) by ring, Complex.ofReal_mul, hsq]; ring
        rw [h4']
        have hss : S θ * S θ = ∑ p : Fin n × Fin n, e (θ p.1) * e (θ p.2) := by
          rw [Fintype.sum_prod_type]; simp only [S, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        have hcc : starRingEnd ℂ (S θ) * starRingEnd ℂ (S θ) =
            ∑ q : Fin n × Fin n, starRingEnd ℂ (e (θ q.1)) * starRingEnd ℂ (e (θ q.2)) := by
          rw [Fintype.sum_prod_type]; simp only [S, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        rw [hss, hcc, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      have hterm_int : ∀ p q : Fin n × Fin n, Integrable (fun θ : Fin n → ℝ =>
          (e (θ p.1) * e (θ p.2)) *
          (starRingEnd ℂ (e (θ q.1)) * starRingEnd ℂ (e (θ q.2)))) μn := fun p q => by
        have hc : Continuous (fun θ : Fin n → ℝ =>
            (e (θ p.1) * e (θ p.2)) *
            (starRingEnd ℂ (e (θ q.1)) * starRingEnd ℂ (e (θ q.2)))) :=
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_apply p.1)))).mul
           (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_apply p.2))))).mul
          ((continuous_star.comp (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_apply q.1))))).mul
           (continuous_star.comp (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_apply q.2))))))
        exact Integrable.of_bound hc.aestronglyMeasurable 1
          (Eventually.of_forall fun θ => by simp [he_norm])
      simp_rw [h4]
      rw [integral_finsetSum (s := Finset.univ) (fun p _ =>
        integrable_finsetSum (s := Finset.univ) fun q _ => hterm_int p q)]
      simp_rw [integral_finsetSum (s := Finset.univ) fun q _ => hterm_int _ q, hquad_int]
      have hinner : ∀ p : Fin n × Fin n,
          (∑ q : Fin n × Fin n,
            if (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1) then (1 : ℂ) else 0) =
          if p.1 = p.2 then 1 else 2 := fun ⟨a, b⟩ => by
        by_cases hab : a = b
        · subst hab
          have : ∀ q : Fin n × Fin n,
              ((a = q.1 ∧ a = q.2) ∨ (a = q.2 ∧ a = q.1)) ↔ q = (a, a) := fun ⟨c, d⟩ => by
            simp only [Prod.mk.injEq]; tauto
          simp [this]
        · rw [if_neg hab]
          have hpair : (Finset.univ.filter fun q : Fin n × Fin n =>
              (a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1)) = {(a, b), (b, a)} := by
            ext ⟨c, d⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]; tauto
          rw [← Finset.sum_filter, hpair, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1)]
          norm_num
      simp_rw [hinner]
      have hsum2 : (∑ p : Fin n × Fin n, if p.1 = p.2 then (1 : ℂ) else 2) =
          ∑ a : Fin n, ∑ b : Fin n, if a = b then (1 : ℂ) else 2 := Fintype.sum_prod_type _
      rw [hsum2]
      have hrow : ∀ a : Fin n, (∑ b : Fin n, if a = b then (1 : ℂ) else 2) = 2 * (n : ℂ) - 1 := by
        intro a
        have : ∀ b : Fin n, (if a = b then (1 : ℂ) else 2) = 2 - if b = a then 1 else 0 := by
          intro b; by_cases h : b = a
          · subst h; simp; norm_num
          · rw [if_neg (Ne.symm h), if_neg h, sub_zero]
        simp_rw [this, Finset.sum_sub_distrib]; simp; ring
      simp_rw [hrow]; simp; ring
    exact Complex.ofReal_injective hce
  have hM1_eq : rutovitzConst n = ∫ θ, ‖S θ‖ ∂μn := rfl
  have hM1_nn : 0 ≤ rutovitzConst n :=
    integral_nonneg fun _ => norm_nonneg _
  have hint_norm : Integrable (fun θ => ‖S θ‖) μn :=
    Integrable.of_bound hS_cont.norm.aestronglyMeasurable n (Eventually.of_forall fun θ => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hS_bdd θ)
  have hint_sq : Integrable (fun θ => ‖S θ‖ ^ 2) μn :=
    Integrable.of_bound (hS_cont.norm.pow 2).aestronglyMeasurable ((n : ℝ) ^ 2)
      (Eventually.of_forall fun θ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hS_bdd θ, norm_nonneg (S θ)])
  have hint_4 : Integrable (fun θ => ‖S θ‖ ^ 4) μn :=
    Integrable.of_bound (hS_cont.norm.pow 4).aestronglyMeasurable ((n : ℝ) ^ 4)
      (Eventually.of_forall fun θ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS_bdd θ) 4)
  have hupper : rutovitzConst n ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq hM1_nn]
    refine Real.sqrt_le_sqrt ?_
    have hcs : (∫ θ, ‖S θ‖ * 1 ∂μn) ^ 2 ≤ (∫ θ, ‖S θ‖ ^ 2 ∂μn) * (∫ _, (1 : ℝ) ^ 2 ∂μn) := by
      have h_nonneg : ∀ t : ℝ, 0 ≤ ∫ θ, (‖S θ‖ + t) ^ 2 ∂μn := fun t =>
        integral_nonneg fun _ => sq_nonneg _
      have hexp : ∀ t : ℝ, ∫ θ, (‖S θ‖ + t) ^ 2 ∂μn =
          (∫ θ, ‖S θ‖ ^ 2 ∂μn) + 2 * t * (∫ θ, ‖S θ‖ ∂μn) + t ^ 2 := fun t => by
        have : (fun θ => (‖S θ‖ + t) ^ 2) = fun θ => (‖S θ‖ ^ 2 + (2 * t) * ‖S θ‖) + t ^ 2 := by
          ext θ; ring
        rw [this, integral_add (f := fun θ => ‖S θ‖ ^ 2 + (2 * t) * ‖S θ‖)
            (hint_sq.add (hint_norm.const_mul _)) (integrable_const _),
          integral_add (f := fun θ => ‖S θ‖ ^ 2) hint_sq (hint_norm.const_mul _),
          integral_const_mul, integral_const]
        simp [Measure.real]
      have hspec := h_nonneg (-(∫ θ, ‖S θ‖ ∂μn))
      rw [hexp] at hspec
      simp only [one_pow, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, mul_one]
      nlinarith
    simp only [mul_one, one_pow, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, hM2] at hcs
    exact hcs
  have hlower : Real.sqrt ((n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)) ≤ rutovitzConst n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have hcube : (n : ℝ) ^ 3 ≤ rutovitzConst n ^ 2 * ((n : ℝ) * (2 * (n : ℝ) - 1)) := by
      have hM1_pos : 0 < rutovitzConst n := by
        by_contra hle
        have hM1_zero : ∫ θ, ‖S θ‖ ∂μn = 0 := le_antisymm (not_lt.mp hle) hM1_nn
        have hsq_le : ∫ θ, ‖S θ‖ ^ 2 ∂μn ≤ (n : ℝ) * ∫ θ, ‖S θ‖ ∂μn := by
          rw [← integral_const_mul]
          exact integral_mono hint_sq (hint_norm.const_mul n) fun θ => by
            nlinarith [hS_bdd θ, norm_nonneg (S θ)]
        rw [hM2, hM1_zero, mul_zero] at hsq_le
        linarith
      have hamgm : ∀ α : ℝ, 0 < α →
          3 * α ^ 2 * (n : ℝ) ≤
            2 * α ^ 3 * rutovitzConst n + (n : ℝ) * (2 * (n : ℝ) - 1) := fun α hα => by
        have hpt : ∀ θ, 3 * α ^ 2 * ‖S θ‖ ^ 2 ≤ 2 * α ^ 3 * ‖S θ‖ + ‖S θ‖ ^ 4 := fun θ => by
          have hu : 0 ≤ ‖S θ‖ := norm_nonneg (S θ)
          have hid : 2 * α ^ 3 * ‖S θ‖ + ‖S θ‖ ^ 4 - 3 * α ^ 2 * ‖S θ‖ ^ 2 =
              ‖S θ‖ * (‖S θ‖ - α) ^ 2 * (‖S θ‖ + 2 * α) := by ring
          have hnn : 0 ≤ ‖S θ‖ * (‖S θ‖ - α) ^ 2 * (‖S θ‖ + 2 * α) := by positivity
          linarith
        have hint_ineq := integral_mono (hint_sq.const_mul (3 * α ^ 2))
          ((hint_norm.const_mul (2 * α ^ 3)).add hint_4) hpt
        have hrw1 : ∫ θ, 3 * α ^ 2 * ‖S θ‖ ^ 2 ∂μn = 3 * α ^ 2 * (n : ℝ) := by
          rw [integral_const_mul, hM2]
        have hrw2 : ∫ θ, (2 * α ^ 3 * ‖S θ‖ + ‖S θ‖ ^ 4) ∂μn =
            2 * α ^ 3 * rutovitzConst n + (n : ℝ) * (2 * (n : ℝ) - 1) :=
          (integral_add (hint_norm.const_mul _) hint_4).trans
            (by rw [integral_const_mul, hM4, ← hM1_eq])
        exact hrw1 ▸ hrw2 ▸ hint_ineq
      set M1 := rutovitzConst n
      set M4 := (n : ℝ) * (2 * (n : ℝ) - 1)
      have hM4_pos : 0 < M4 := mul_pos hn_pos h2n_pos
      let α : ℝ := (M4 / M1) ^ ((1 : ℝ) / 3)
      have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hM4_pos hM1_pos) _
      have hα3 : α ^ 3 = M4 / M1 := by
        rw [← Real.rpow_natCast α 3, ← Real.rpow_mul (div_pos hM4_pos hM1_pos).le]
        norm_num
      have h := hamgm α hα_pos
      have hrhs : 2 * α ^ 3 * M1 + M4 = 3 * M4 := by
        rw [hα3, mul_assoc, div_mul_cancel₀ M4 (ne_of_gt hM1_pos)]; ring
      rw [hrhs] at h
      have hle1 : α ^ 2 * (n : ℝ) ≤ M4 := by linarith
      have hcube_ineq : (α ^ 2 * (n : ℝ)) ^ 3 ≤ M4 ^ 3 :=
        pow_le_pow_left₀ (by positivity) hle1 3
      have hlhs : (α ^ 2 * (n : ℝ)) ^ 3 = (M4 / M1) ^ 2 * (n : ℝ) ^ 3 := by
        rw [mul_pow, show (α ^ 2) ^ 3 = (α ^ 3) ^ 2 by ring, hα3]
      rw [hlhs, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hM1_pos 2)] at hcube_ineq
      have : M4 ^ 2 * (n : ℝ) ^ 3 ≤ M4 ^ 2 * (M1 ^ 2 * M4) := by linarith
      exact le_of_mul_le_mul_left this (pow_pos hM4_pos 2)
    rw [← Real.sqrt_sq hM1_nn]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ h2n_pos]
    have : (n : ℝ) * ((n : ℝ) ^ 2) ≤ (n : ℝ) * (rutovitzConst n ^ 2 * (2 * (n : ℝ) - 1)) := by
      linarith
    exact le_of_mul_le_mul_left this hn_pos
  have hstrict : Real.sqrt ((n : ℝ) / 2) < rutovitzConst n := by
    refine lt_of_lt_of_le ?_ hlower
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_div_iff₀ two_pos h2n_pos]
    nlinarith
  exact ⟨hlower, hstrict, hupper⟩

private lemma rutovitzConst_le_of_scalar_l1_retract {S J : Type u} [TopologicalSpace S]
    [NormedAddCommGroup J] [NormedSpace ℂ J] [CompleteSpace J] {actJ : J → C₀(S, ℂ) → J}
    (hJ : IsRightBanachModule actJ) {C : ℝ} (hinj : IsStrictlyInjectiveWith actJ C)
    (p : OnePoint S) {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → J) (hv_norm : ∀ j, ‖v j‖ ≤ 1)
    (hv_act : ∀ j (f : C₀(S, ℂ)), actJ (v j) f = onePointEval f p • v j)
    (P : Fin n → StrongDual ℂ J) (hP_biorth : ∀ i j, P i (v j) = if i = j then 1 else 0)
    (hP_norm : ∀ z : J, ∑ i, ‖P i z‖ ≤ ‖z‖) :
    rutovitzConst n ≤ C := by
  have hC : 0 ≤ C := hinj.1
  have heval_le : ∀ f : C₀(S, ℂ), ‖onePointEval f p‖ ≤ ‖f‖ := fun f => by
    cases p with
    | infty => simp [onePointEval]
    | coe s => exact f.toBCF.norm_coe_le_norm s
  let ζ : ℕ → ℕ → ℂ := fun M k =>
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (M : ℝ) : ℂ))
  have hζ_norm : ∀ M k, ‖ζ M k‖ = 1 := fun M k => by
    have : ζ M k =
        Complex.exp (((2 * Real.pi * ((k : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ζ]; congr 1; push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  have hζ_add : ∀ {M : ℕ}, 0 < M → ∀ a b : Fin M,
      ζ M ((a + b : Fin M).val) = ζ M a.val * ζ M b.val := fun {M} hM a b => by
    have _ : NeZero M := ⟨Nat.ne_zero_of_lt hM⟩
    simp only [ζ, ← Complex.exp_add, Fin.val_add]
    have hmod : ∃ q : ℕ, a.val + b.val = (a.val + b.val) % M + M * q :=
      ⟨(a.val + b.val) / M, (Nat.mod_add_div _ _).symm⟩
    obtain ⟨q, hq⟩ := hmod
    have hexp : 2 * ↑Real.pi * Complex.I * ((a.val : ℂ) / (M : ℂ)) +
        2 * ↑Real.pi * Complex.I * ((b.val : ℂ) / (M : ℂ)) =
        2 * ↑Real.pi * Complex.I * ((((a.val + b.val) % M : ℕ) : ℂ) / (M : ℂ)) +
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hMr : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hM)
      have hqc : (a.val : ℂ) + (b.val : ℂ) = (((a.val + b.val) % M : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) :=
        by exact_mod_cast hq
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc 2 * ↑Real.pi * Complex.I * ((a.val : ℂ) * (M : ℂ)⁻¹) +
            2 * ↑Real.pi * Complex.I * ((b.val : ℂ) * (M : ℂ)⁻¹)
          = 2 * ↑Real.pi * Complex.I * (((a.val : ℂ) + (b.val : ℂ)) * (M : ℂ)⁻¹) := by ring
        _ = 2 * ↑Real.pi * Complex.I *
              (((((a.val + b.val) % M : ℕ) : ℂ) + (M : ℂ) * (q : ℂ)) * (M : ℂ)⁻¹) := by
              rw [hqc]
        _ = 2 * ↑Real.pi * Complex.I * ((((a.val + b.val) % M : ℕ) : ℂ) * (M : ℂ)⁻¹) +
              2 * ↑Real.pi * Complex.I * ((q : ℂ) * ((M : ℂ) * (M : ℂ)⁻¹)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hMr]; ring
    push_cast; rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  let discGamma : ℕ → ℝ := fun M =>
    ((M : ℝ) ^ n)⁻¹ * ∑ u : Fin n → Fin M, ‖∑ k : Fin n, ζ M (u k).val‖
  have hstep : ∀ M : ℕ, 4 ≤ M → discGamma M * Real.cos (Real.pi / (M : ℝ)) ≤ C := by
    intro M hM
    have hMpos : 0 < M := by omega
    have _ : NeZero M := ⟨by omega⟩
    have hcos_pos : 0 < Real.cos (Real.pi / (M : ℝ)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [div_pos Real.pi_pos (show (0 : ℝ) < M by exact_mod_cast hMpos), Real.pi_pos]
      · rw [div_lt_div_iff₀ (show (0 : ℝ) < M by exact_mod_cast hMpos) two_pos]
        have : (4 : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith [Real.pi_pos]
    have halign : ∀ w : ℂ,
        ∃ k : Fin M, ‖w‖ * Real.cos (Real.pi / (M : ℝ)) ≤ (ζ M k.val * w).re := by
      intro w
      by_cases hw : w = 0
      · exact ⟨0, by simp [hw]⟩
      · let θ : ℝ := -Complex.arg w
        let m : ℤ := round ((M : ℝ) * θ / (2 * Real.pi))
        have hround : |(M : ℝ) * θ / (2 * Real.pi) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
        have hdiff : |2 * Real.pi * ((m : ℝ) / (M : ℝ)) - θ| ≤ Real.pi / (M : ℝ) := by
          have heq : 2 * Real.pi * ((m : ℝ) / (M : ℝ)) - θ =
              -(2 * Real.pi / (M : ℝ)) * ((M : ℝ) * θ / (2 * Real.pi) - (m : ℝ)) := by
            field_simp [ne_of_gt hMreal, Real.pi_ne_zero]; ring
          have h2p : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
          rw [heq, abs_mul, abs_neg, abs_of_pos (div_pos h2p hMreal)]
          calc 2 * Real.pi / (M : ℝ) * |(M : ℝ) * θ / (2 * Real.pi) - (m : ℝ)|
              ≤ 2 * Real.pi / (M : ℝ) * (1 / 2) :=
                mul_le_mul_of_nonneg_left hround (div_pos h2p hMreal).le
            _ = Real.pi / (M : ℝ) := by ring
        let kNat : ℕ := (m % (M : ℤ)).toNat
        have hk_lt : kNat < M := by
          have h0 : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (by exact_mod_cast hMpos.ne')
          have h1 : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hMpos)
          zify [h0]; simpa [kNat, Int.toNat_of_nonneg h0] using h1
        refine ⟨⟨kNat, hk_lt⟩, ?_⟩
        have hζ_eq :
            ζ M kNat = Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / (M : ℝ) : ℂ)) := by
          have h0 : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (by exact_mod_cast hMpos.ne')
          have hk_int : (kNat : ℤ) = m % (M : ℤ) := Int.toNat_of_nonneg h0
          have hqm : m = (kNat : ℤ) + (M : ℤ) * (m / (M : ℤ)) := by
            rw [hk_int]; exact (Int.emod_add_mul_ediv m (M : ℤ)).symm
          simp only [ζ]
          have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
          have hqc : (m : ℂ) = (kNat : ℂ) + (M : ℂ) * ((m / (M : ℤ) : ℤ) : ℂ) := by
            exact_mod_cast hqm
          have hexp : 2 * ↑Real.pi * Complex.I * ((m : ℂ) / (M : ℂ)) =
              2 * ↑Real.pi * Complex.I * ((kNat : ℂ) / (M : ℂ)) +
              ((m / (M : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            calc 2 * ↑Real.pi * Complex.I * ((m : ℂ) * (M : ℂ)⁻¹)
                = 2 * ↑Real.pi * Complex.I *
                    (((kNat : ℂ) + (M : ℂ) * ((m / (M : ℤ) : ℤ) : ℂ)) * (M : ℂ)⁻¹) := by
                    rw [hqc]
              _ = 2 * ↑Real.pi * Complex.I * ((kNat : ℂ) * (M : ℂ)⁻¹) +
                    2 * ↑Real.pi * Complex.I *
                      (((m / (M : ℤ) : ℤ) : ℂ) * ((M : ℂ) * (M : ℂ)⁻¹)) := by ring
              _ = _ := by rw [mul_inv_cancel₀ hMc]; ring
          push_cast; rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hζ_eq]
        have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I w).symm
        conv_rhs => rw [hw_polar]
        have hprod : Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / (M : ℝ) : ℂ)) *
            ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) =
            (‖w‖ : ℂ) * Complex.exp
              (((2 * Real.pi * ((m : ℝ) / (M : ℝ)) - θ : ℝ) : ℂ) * Complex.I) := by
          rw [mul_left_comm, ← Complex.exp_add]
          congr 1; congr 1; simp only [θ]; push_cast; ring
        rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
        rw [← Real.cos_abs (2 * Real.pi * ((m : ℝ) / (M : ℝ)) - θ)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [div_le_self Real.pi_pos.le (show (1 : ℝ) ≤ M by exact_mod_cast
            (show 1 ≤ M by omega))]) hdiff
    let ΩM : Type := Fin n → Fin M
    let Y : Type u := ULift.{u} (ΩM → ℂ)
    let actY : Y → C₀(S, ℂ) → Y := fun y f => onePointEval f p • y
    have hactY : IsRightBanachModule actY :=
      ⟨fun x y a => smul_add _ x y,
       fun x a b => by
         have h : onePointEval (a + b) p = onePointEval a p + onePointEval b p := by
           cases p <;> simp [onePointEval]
         change onePointEval (a + b) p • x = _; rw [h, add_smul],
       fun c x a => smul_comm _ c x,
       fun c x a => by
         have h : onePointEval (c • a) p = c * onePointEval a p := by
           cases p <;> simp [onePointEval]
         change onePointEval (c • a) p • x = _; rw [h, mul_smul],
       fun x a b => by
         have h : onePointEval (a * b) p = onePointEval b p * onePointEval a p := by
           cases p <;> simp [onePointEval, mul_comm]
         change onePointEval (a * b) p • x = _; rw [h, mul_smul],
       fun x a => by
         rw [norm_smul, mul_comm]
         exact mul_le_mul_of_nonneg_left (heval_le a) (norm_nonneg x)⟩
    let ξlin : (Fin n → ℂ) →ₗ[ℂ] Y :=
      { toFun := fun c => ULift.up fun α => ∑ j, ζ M (α j).val * c j
        map_add' := fun c d => ULift.ext _ _ (funext fun α => by
          change (∑ j, ζ M (α j).val * (c j + d j)) =
            (∑ j, ζ M (α j).val * c j) + (∑ j, ζ M (α j).val * d j)
          simp [mul_add, Finset.sum_add_distrib])
        map_smul' := fun r c => ULift.ext _ _ (funext fun α => by
          change (∑ j, ζ M (α j).val * (r * c j)) = r * ∑ j, ζ M (α j).val * c j
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring) }
    have hξ_lower : ∀ c : Fin n → ℂ,
        (∑ j, ‖c j‖) * Real.cos (Real.pi / (M : ℝ)) ≤ ‖ξlin c‖ := fun c => by
      choose α hα using fun j : Fin n => halign (c j)
      have hpt : ‖(ξlin c).down α‖ ≤ ‖ξlin c‖ := norm_le_pi_norm (ξlin c).down α
      have hre : (∑ j, (ζ M (α j).val * c j).re) ≤ ‖(ξlin c).down α‖ := by
        have : ∑ j, (ζ M (α j).val * c j).re = ((ξlin c).down α).re :=
          (Complex.re_sum _ _).symm
        rw [this]; exact Complex.re_le_norm _
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun j _ => hα j).trans (hre.trans hpt)
    have hξ_inj : Injective ξlin := fun c d hcd => by
      have h := hξ_lower (c - d)
      rw [map_sub, hcd, sub_self, norm_zero] at h
      have hsum : ∑ j, ‖(c - d) j‖ = 0 := le_antisymm
        (nonpos_of_mul_nonpos_left h hcos_pos) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ext j
      have hj : ‖(c - d) j‖ = 0 := le_antisymm
        ((Finset.single_le_sum (fun i _ => norm_nonneg ((c - d) i)) (Finset.mem_univ j)).trans
          hsum.le) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hj)
    let Xsub : Submodule ℂ Y := LinearMap.range ξlin
    have _ : FiniteDimensional ℂ Xsub := Module.Finite.range ξlin
    have _ : CompleteSpace Xsub := FiniteDimensional.complete ℂ Xsub
    let actX : Xsub → C₀(S, ℂ) → Xsub := fun x f => onePointEval f p • x
    have hactX : IsRightBanachModule actX :=
      ⟨fun x y a => smul_add _ x y,
       fun x a b => by
         have h : onePointEval (a + b) p = onePointEval a p + onePointEval b p := by
           cases p <;> simp [onePointEval]
         change onePointEval (a + b) p • x = _; rw [h, add_smul],
       fun c x a => smul_comm _ c x,
       fun c x a => by
         have h : onePointEval (c • a) p = c * onePointEval a p := by
           cases p <;> simp [onePointEval]
         change onePointEval (c • a) p • x = _; rw [h, mul_smul],
       fun x a b => by
         have h : onePointEval (a * b) p = onePointEval b p * onePointEval a p := by
           cases p <;> simp [onePointEval, mul_comm]
         change onePointEval (a * b) p • x = _; rw [h, mul_smul],
       fun x a => by
         rw [norm_smul, mul_comm]
         exact mul_le_mul_of_nonneg_left (heval_le a) (norm_nonneg x)⟩
    let φlin : Xsub →ₗ[ℂ] J :=
      { toFun := fun x => ∑ j, x.2.choose j • v j
        map_add' := fun x₁ x₂ => by
          have hc : x₁.2.choose + x₂.2.choose = (x₁ + x₂).2.choose := hξ_inj
            ((map_add ξlin _ _).trans ((congrArg₂ (· + ·) x₁.2.choose_spec
              x₂.2.choose_spec).trans (x₁ + x₂).2.choose_spec.symm))
          rw [← hc]; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          have hc : r • x.2.choose = (r • x).2.choose := hξ_inj
            ((map_smul ξlin r _).trans ((congrArg (r • ·) x.2.choose_spec).trans
              (r • x).2.choose_spec.symm))
          rw [← hc]; simp [mul_smul, Finset.smul_sum] }
    let φ : Xsub →L[ℂ] J := LinearMap.mkContinuous φlin (Real.cos (Real.pi / (M : ℝ)))⁻¹ fun x => by
      calc ‖∑ j, x.2.choose j • v j‖
          ≤ ∑ j, ‖x.2.choose j‖ * ‖v j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_smul _ _).le)
        _ ≤ ∑ j, ‖x.2.choose j‖ := Finset.sum_le_sum fun j _ =>
            (mul_le_mul_of_nonneg_left (hv_norm j) (norm_nonneg _)).trans (mul_one _).le
        _ ≤ (Real.cos (Real.pi / (M : ℝ)))⁻¹ * ‖x‖ := by
            rw [inv_mul_eq_div, le_div_iff₀ hcos_pos]
            have hx : ‖ξlin x.2.choose‖ = ‖x‖ := congrArg norm x.2.choose_spec
            rw [← hx]; exact hξ_lower x.2.choose
    have hφ_ej : ∀ j : Fin n,
        φ ⟨ξlin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ = v j := fun j => by
      change ∑ i, (⟨ξlin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ : Xsub).2.choose i • v i = v j
      have hc := hξ_inj (⟨ξlin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ : Xsub).2.choose_spec
      rw [hc]; simp [Pi.single_apply]
    have hφ_morph : IsRightModuleMorphism actX actJ φ := fun x f => by
      let actLin : J →ₗ[ℂ] J :=
        { toFun := fun z => actJ z f
          map_add' := fun z₁ z₂ => hJ.1 z₁ z₂ f
          map_smul' := fun c z => hJ.2.2.1 c z f }
      calc φ (onePointEval f p • x)
          = onePointEval f p • ∑ j, x.2.choose j • v j := map_smul φ _ x
        _ = ∑ j, onePointEval f p • (x.2.choose j • v j) := Finset.smul_sum
        _ = ∑ j, actLin (x.2.choose j • v j) := ?_
        _ = actLin (∑ j, x.2.choose j • v j) := (map_sum actLin _ _).symm
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      change _ = x.2.choose j • actJ (v j) f
      rw [hv_act j f, smul_comm]
    have hφ_norm : ‖φ‖ ≤ (Real.cos (Real.pi / (M : ℝ)))⁻¹ :=
      LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hcos_pos.le) _
    obtain ⟨ψ, _, hψ_comp, hψ_norm⟩ := hinj.2 Xsub actX hactX Y actY hactY
      Xsub.subtypeL (fun _ _ => rfl) (fun _ _ => rfl) φ hφ_morph
    have hψ_le : ‖ψ‖ ≤ C / Real.cos (Real.pi / (M : ℝ)) := by
      rw [div_eq_mul_inv]
      exact hψ_norm.trans (mul_le_mul_of_nonneg_left hφ_norm hC)
    let r : Fin n → ΩM → ℂ := fun j α => P j (ψ (ULift.up (Pi.single α 1)))
    have hexpand : ∀ (j : Fin n) (w : ΩM → ℂ),
        P j (ψ (ULift.up w)) = ∑ α : ΩM, r j α * w α := fun j w => by
      have hw : ULift.up w = ∑ α : ΩM, w α • (ULift.up (Pi.single α (1 : ℂ)) : Y) := by
        ext α; change w α = (∑ β : ΩM, w β • (ULift.up (Pi.single β (1 : ℂ)) : Y)).down α
        have hdown : ∀ s : Finset ΩM,
            (∑ β ∈ s, w β • (ULift.up (Pi.single β (1 : ℂ)) : Y)).down α =
            ∑ β ∈ s, w β * (Pi.single β (1 : ℂ) : ΩM → ℂ) α := fun s =>
          Finset.induction_on s rfl fun β s hβ ih => by
            rw [Finset.sum_insert hβ, Finset.sum_insert hβ, ← ih]; rfl
        rw [hdown]; simp [Pi.single_apply]
      rw [hw, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    have htrace : ∑ j : Fin n, ∑ α : ΩM, r j α * ζ M (α j).val = (n : ℂ) := by
      have hterm : ∀ j : Fin n, ∑ α : ΩM, r j α * ζ M (α j).val = 1 := fun j => by
        have hw : (ξlin (Pi.single j 1)).down = fun α : ΩM => ζ M (α j).val := by
          ext α; change (∑ i, ζ M (α i).val * (Pi.single j (1 : ℂ) : Fin n → ℂ) i) = _
          simp [Pi.single_apply]
        have hsumw : ∑ α : ΩM, r j α * ζ M (α j).val =
            ∑ α : ΩM, r j α * (ξlin (Pi.single j 1)).down α := by rw [hw]
        rw [hsumw, ← hexpand j]
        have h1 : ψ (ξlin (Pi.single j 1)) =
            φ ⟨ξlin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ :=
          DFunLike.congr_fun hψ_comp ⟨ξlin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
        rw [show ULift.up (ξlin (Pi.single j 1)).down = ξlin (Pi.single j 1) from rfl,
          h1, hφ_ej j, hP_biorth j j, if_pos rfl]
      simp_rw [hterm]; simp
    let sgnC : ℂ → ℂ := fun z => if z = 0 then 0 else z / (‖z‖ : ℂ)
    have hsgn_norm : ∀ z : ℂ, ‖sgnC z‖ ≤ 1 := fun z => by
      dsimp [sgnC]; split_ifs with hz
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz)]
    let Su : ΩM → ℂ := fun u => ∑ k : Fin n, ζ M (u k).val
    have hτ_bound : ∀ τ : ΩM,
        (∑ j : Fin n, ∑ α : ΩM,
          r j α * (ζ M (τ j).val * sgnC (Su (α - τ)))).re ≤
        C / Real.cos (Real.pi / (M : ℝ)) := fun τ => by
      let wτ : ΩM → ℂ := fun α => sgnC (Su (α - τ))
      have hwτ_norm : ‖(ULift.up wτ : Y)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun α => hsgn_norm _
      have hlhs : (∑ j : Fin n, ∑ α : ΩM, r j α * (ζ M (τ j).val * wτ α)) =
          ∑ j : Fin n, ζ M (τ j).val * P j (ψ (ULift.up wτ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hexpand j wτ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      calc (∑ j : Fin n, ∑ α : ΩM, r j α * (ζ M (τ j).val * wτ α)).re
          ≤ ‖∑ j : Fin n, ζ M (τ j).val * P j (ψ (ULift.up wτ))‖ := by
            rw [hlhs]; exact Complex.re_le_norm _
        _ ≤ ∑ j : Fin n, ‖P j (ψ (ULift.up wτ))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [norm_mul, hζ_norm, one_mul])
        _ ≤ ‖ψ (ULift.up wτ)‖ := hP_norm _
        _ ≤ ‖ψ‖ * 1 := (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hwτ_norm (norm_nonneg ψ))
        _ ≤ C / Real.cos (Real.pi / (M : ℝ)) := by rw [mul_one]; exact hψ_le
    have hζ_sub : ∀ a b : Fin M,
        ζ M ((a - b : Fin M).val) = ζ M a.val * starRingEnd ℂ (ζ M b.val) := fun a b => by
      have hab : ζ M a.val = ζ M ((a - b : Fin M).val) * ζ M b.val := by
        simpa [sub_add_cancel] using hζ_add hMpos (a - b) b
      have hunit : ζ M b.val * starRingEnd ℂ (ζ M b.val) = 1 := by
        rw [Complex.mul_conj', hζ_norm]; simp
      calc ζ M ((a - b : Fin M).val)
          = ζ M ((a - b : Fin M).val) * (ζ M b.val * starRingEnd ℂ (ζ M b.val)) := by
            rw [hunit, mul_one]
        _ = ζ M a.val * starRingEnd ℂ (ζ M b.val) := by rw [← mul_assoc, ← hab]
    have hkernel : ∀ j : Fin n,
        ∑ u : ΩM, starRingEnd ℂ (ζ M (u j).val) * sgnC (Su u) =
        (((∑ u : ΩM, ‖Su u‖) / (n : ℝ) : ℝ) : ℂ) := by
      have hsym : ∀ i j : Fin n,
          ∑ u : ΩM, starRingEnd ℂ (ζ M (u i).val) * sgnC (Su u) =
          ∑ u : ΩM, starRingEnd ℂ (ζ M (u j).val) * sgnC (Su u) := fun i j => by
        let σ : ΩM ≃ ΩM := Equiv.piCongrLeft' (fun _ => Fin M) (Equiv.swap i j)
        refine Fintype.sum_equiv σ _ _ fun u => ?_
        have hSu : Su (σ u) = Su u := by
          dsimp [Su]
          exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun k => by
            change ζ M (u ((Equiv.swap i j).symm k)).val = ζ M (u (Equiv.swap i j k)).val
            rw [Equiv.symm_swap]
        have hui : σ u j = u i := by
          change u ((Equiv.swap i j).symm j) = u i; simp
        rw [hSu, hui]
      intro j
      have hsum_j : ∑ i : Fin n, ∑ u : ΩM, starRingEnd ℂ (ζ M (u i).val) * sgnC (Su u) =
          ((∑ u : ΩM, ‖Su u‖ : ℝ) : ℂ) := by
        rw [Finset.sum_comm, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_mul, ← map_sum]
        change starRingEnd ℂ (Su u) * sgnC (Su u) = (‖Su u‖ : ℂ)
        dsimp [sgnC]; split_ifs with h0
        · simp [h0]
        · rw [← mul_div_assoc, mul_comm (starRingEnd ℂ (Su u)), Complex.mul_conj', sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
      have hconst : ∑ i : Fin n, ∑ u : ΩM, starRingEnd ℂ (ζ M (u i).val) * sgnC (Su u) =
          (n : ℂ) * ∑ u : ΩM, starRingEnd ℂ (ζ M (u j).val) * sgnC (Su u) := by
        simp_rw [fun i => hsym i j]; simp
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
      exact mul_left_cancel₀ hnc (by rw [← hconst, hsum_j, mul_div_cancel₀ _ hnc])
    have havg : ∑ τ : ΩM, (∑ j : Fin n, ∑ α : ΩM,
        r j α * (ζ M (τ j).val * sgnC (Su (α - τ)))) =
        ((∑ u : ΩM, ‖Su u‖ : ℝ) : ℂ) := by
      have hswap : ∑ τ : ΩM, ∑ j : Fin n, ∑ α : ΩM,
          r j α * (ζ M (τ j).val * sgnC (Su (α - τ))) =
          ∑ j : Fin n, ∑ α : ΩM, r j α * ζ M (α j).val *
            (∑ τ : ΩM, starRingEnd ℂ (ζ M ((α - τ) j).val) * sgnC (Su (α - τ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hτ : ζ M (τ j).val = ζ M (α j).val * starRingEnd ℂ (ζ M ((α - τ) j).val) := by
          have hsub := hζ_sub (α j) (α j - τ j)
          rw [sub_sub_cancel] at hsub; exact hsub
        rw [hτ]; ring
      rw [hswap]
      have hshift : ∀ (j : Fin n) (α : ΩM),
          ∑ τ : ΩM, starRingEnd ℂ (ζ M ((α - τ) j).val) * sgnC (Su (α - τ)) =
          (((∑ u : ΩM, ‖Su u‖) / (n : ℝ) : ℝ) : ℂ) := fun j α => by
        rw [← hkernel j]
        exact Fintype.sum_equiv (Equiv.subLeft α) _ _ fun τ => rfl
      simp_rw [hshift, ← Finset.sum_mul, htrace]
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel₀ _ hnc]
    have hcard : (Fintype.card ΩM : ℝ) = (M : ℝ) ^ n := by simp [ΩM]
    have hsum_le : ∑ u : ΩM, ‖Su u‖ ≤ (M : ℝ) ^ n * (C / Real.cos (Real.pi / (M : ℝ))) := by
      have h1 : (∑ τ : ΩM, (∑ j : Fin n, ∑ α : ΩM,
          r j α * (ζ M (τ j).val * sgnC (Su (α - τ)))).re) ≤
          ∑ _ : ΩM, (C / Real.cos (Real.pi / (M : ℝ))) :=
        Finset.sum_le_sum fun τ _ => hτ_bound τ
      rw [← Complex.re_sum, havg, Complex.ofReal_re, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, hcard] at h1
      exact h1
    have hMn_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (by exact_mod_cast hMpos) n
    have hdg_le : discGamma M ≤ C / Real.cos (Real.pi / (M : ℝ)) := by
      dsimp [discGamma]
      rw [inv_mul_le_iff₀ hMn_pos]
      exact hsum_le
    exact (le_div_iff₀ hcos_pos).mp hdg_le
  have hriem : ∀ M : ℕ, 1 ≤ M →
      |rutovitzConst n - discGamma M| ≤ 2 * Real.pi * (n : ℝ) / (M : ℝ) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have _ : NeZero M := ⟨by omega⟩
    let cell : (Fin n → Fin M) → Set (Fin n → ℝ) := fun u =>
      Set.pi Set.univ fun k => Set.Ico ((u k : ℝ) / (M : ℝ)) (((u k : ℝ) + 1) / (M : ℝ))
    have hcell_meas : ∀ u, MeasurableSet (cell u) := fun u =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hcell_disj : Pairwise (fun u v : Fin n → Fin M => Disjoint (cell u) (cell v)) := by
      intro u v huv
      rw [Set.disjoint_left]
      intro θ hθu hθv
      apply huv; ext k
      have hu := hθu k trivial
      have hv := hθv k trivial
      have h1 : ((u k : ℝ) : ℝ) < (v k : ℝ) + 1 := by
        have := lt_of_le_of_lt hu.1 hv.2
        rwa [div_lt_div_iff_of_pos_right hMpos] at this
      have h2 : ((v k : ℝ) : ℝ) < (u k : ℝ) + 1 := by
        have := lt_of_le_of_lt hv.1 hu.2
        rwa [div_lt_div_iff_of_pos_right hMpos] at this
      have h1n : (u k).val < (v k).val + 1 := by exact_mod_cast h1
      have h2n : (v k).val < (u k).val + 1 := by exact_mod_cast h2
      omega
    have hcell_vol : ∀ u : Fin n → Fin M, volume.real (cell u) = ((M : ℝ) ^ n)⁻¹ := fun u => by
      simp only [cell, Measure.real, volume_pi, Measure.pi_pi, Real.volume_Ico]
      have hlen : ∀ k : Fin n, (((u k : ℝ) + 1) / (M : ℝ) - (u k : ℝ) / (M : ℝ)) = (M : ℝ)⁻¹ :=
        fun k => by field_simp [hMpos.ne']; ring
      simp_rw [hlen, ENNReal.toReal_prod, ENNReal.toReal_ofReal (inv_nonneg.mpr hMpos.le)]
      simp
    have hunion_eq : (⋃ u : Fin n → Fin M, cell u) =
        Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
      ext θ; constructor
      · rintro ⟨_, ⟨u, rfl⟩, hθ⟩ k _
        have hk := hθ k trivial
        refine ⟨le_trans (by positivity) hk.1, lt_of_lt_of_le hk.2 ?_⟩
        rw [div_le_one hMpos]
        exact_mod_cast Nat.succ_le_of_lt (u k).2
      · intro hθ
        have hk_bound : ∀ k : Fin n, ⌊θ k * (M : ℝ)⌋₊ < M := fun k => by
          have hk := hθ k trivial
          rw [Nat.floor_lt (mul_nonneg hk.1 hMpos.le)]
          simpa using mul_lt_mul_of_pos_right hk.2 hMpos
        refine Set.mem_iUnion.mpr ⟨fun k => ⟨⌊θ k * (M : ℝ)⌋₊, hk_bound k⟩, fun k _ => ?_⟩
        have hk := hθ k trivial
        refine ⟨(div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hk.1 hMpos.le)),
          (lt_div_iff₀ hMpos).mpr (by
            simpa using Nat.lt_floor_add_one (θ k * (M : ℝ)))⟩
    have hnull_diff : volume ((Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) \
        (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1)) = 0 := by
      have hsub : (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) \
          (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1) ⊆
          ⋃ k : Fin n, Set.pi Set.univ (Function.update
            (fun _ : Fin n => Set.Icc (0 : ℝ) 1) k {(1 : ℝ)}) := by
        intro θ ⟨h1, h2⟩
        simp only [Set.mem_univ_pi] at h1 h2
        obtain ⟨k, hk⟩ := not_forall.mp h2
        refine Set.mem_iUnion.mpr ⟨k, fun i _ => ?_⟩
        by_cases hik : i = k
        · subst hik
          rw [Function.update_self, Set.mem_singleton_iff]
          exact le_antisymm (h1 i).2 (not_lt.mp fun hlt => hk ⟨(h1 i).1, hlt⟩)
        · rw [Function.update_of_ne hik]; exact h1 i
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      rw [volume_pi, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    let g : (Fin n → ℝ) → ℝ := fun θ =>
      ‖∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (θ k : ℂ))‖
    have hg_cont : Continuous g := continuous_norm.comp (continuous_finsetSum _ fun k _ =>
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k))))
    have hg_int : IntegrableOn g (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      hg_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
    have hsub_ico : (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1) ⊆
        (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      fun θ hθ k _ => Set.Ico_subset_Icc_self (hθ k trivial)
    have hint_eq : rutovitzConst n = ∑ u : Fin n → Fin M, ∫ θ in cell u, g θ := by
      have hae : (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1) =ᵐ[volume]
          (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
        ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub_ico ▸ Set.Subset.rfl)
          measure_empty, hnull_diff⟩
      calc rutovitzConst n
          = ∫ θ in (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1), g θ :=
            (setIntegral_congr_set hae).symm
        _ = ∫ θ in (⋃ u : Fin n → Fin M, cell u), g θ := by rw [hunion_eq]
        _ = ∑ u : Fin n → Fin M, ∫ θ in cell u, g θ := by
            rw [integral_iUnion_fintype hcell_meas hcell_disj
              (fun u => (hg_int.mono_set hsub_ico).mono_set
                ((Set.subset_iUnion cell u).trans hunion_eq.subset))]
    have hdg_sum : discGamma M = ∑ u : Fin n → Fin M,
        ∫ _ in cell u, ‖∑ k : Fin n, ζ M (u k).val‖ := by
      simp_rw [setIntegral_const, smul_eq_mul, hcell_vol]
      dsimp only [discGamma]; rw [Finset.mul_sum]
    have hlip : ∀ (u : Fin n → Fin M) (θ : Fin n → ℝ), θ ∈ cell u →
        |g θ - ‖∑ k : Fin n, ζ M (u k).val‖| ≤ 2 * Real.pi * (n : ℝ) / (M : ℝ) := by
      intro u θ hθ
      calc |g θ - ‖∑ k : Fin n, ζ M (u k).val‖|
          ≤ ‖(∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (θ k : ℂ))) -
              (∑ k : Fin n, ζ M (u k).val)‖ := abs_norm_sub_norm_le _ _
        _ ≤ ∑ k : Fin n, ‖Complex.exp (2 * Real.pi * Complex.I * (θ k : ℂ)) -
              ζ M (u k).val‖ := by
            rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, (2 * Real.pi / (M : ℝ)) := Finset.sum_le_sum fun k _ => by
            have hk := hθ k trivial
            let δ : ℝ := 2 * Real.pi * (θ k - (u k : ℝ) / (M : ℝ))
            have hfac : Complex.exp (2 * Real.pi * Complex.I * (θ k : ℂ)) - ζ M (u k).val =
                ζ M (u k).val * (Complex.exp ((δ : ℂ) * Complex.I) - 1) := by
              simp only [ζ, δ, mul_sub, mul_one, ← Complex.exp_add]
              congr 1; congr 1; push_cast; ring
            rw [hfac, norm_mul, hζ_norm, one_mul]
            have hexp_lip : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ≤ |δ| := by
              have hcs : Complex.exp ((δ : ℂ) * Complex.I) - 1 =
                  ((Real.cos δ - 1 : ℝ) : ℂ) + ((Real.sin δ : ℝ) : ℂ) * Complex.I := by
                rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
                push_cast; ring
              have hsq : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ^ 2 =
                  (2 * |Real.sin (δ / 2)|) ^ 2 := by
                rw [hcs, Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, sq_abs]
                have hc2 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
                  have := Real.cos_two_mul (δ / 2)
                  have hsc := Real.sin_sq_add_cos_sq (δ / 2)
                  rw [show 2 * (δ / 2) = δ by ring] at this; nlinarith
                have hs2 : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
                  simpa [show 2 * (δ / 2) = δ by ring] using Real.sin_two_mul (δ / 2)
                have hsc := Real.sin_sq_add_cos_sq (δ / 2)
                rw [hc2, hs2]; nlinarith
              have hbd : 2 * |Real.sin (δ / 2)| ≤ |δ| := by
                have := Real.abs_sin_le_abs (x := δ / 2)
                have : 2 * |δ / 2| = |δ| := by
                  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
                linarith
              nlinarith [norm_nonneg (Complex.exp ((δ : ℂ) * Complex.I) - 1),
                abs_nonneg (Real.sin (δ / 2))]
            refine hexp_lip.trans ?_
            have hδ0 : 0 ≤ θ k - (u k : ℝ) / (M : ℝ) := sub_nonneg.mpr hk.1
            have hδ1 : θ k - (u k : ℝ) / (M : ℝ) ≤ (M : ℝ)⁻¹ := by
              have : ((u k : ℝ) + 1) / (M : ℝ) - (u k : ℝ) / (M : ℝ) = (M : ℝ)⁻¹ := by
                field_simp [hMpos.ne']; ring
              linarith [hk.2]
            rw [abs_of_nonneg (mul_nonneg (by positivity) hδ0), div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ = 2 * Real.pi * (n : ℝ) / (M : ℝ) := by simp; ring
    rw [hint_eq, hdg_sum, ← Finset.sum_sub_distrib]
    calc |∑ u : Fin n → Fin M,
          ((∫ θ in cell u, g θ) - (∫ _ in cell u, ‖∑ k : Fin n, ζ M (u k).val‖))|
        ≤ ∑ u : Fin n → Fin M,
          |∫ θ in cell u, (g θ - ‖∑ k : Fin n, ζ M (u k).val‖)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          have hsub_u : cell u ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
            (Set.subset_iUnion cell u).trans (hunion_eq.subset.trans hsub_ico)
          have hfin_u : volume (cell u) < ∞ := by
            rw [volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ => by simp
          rw [integral_sub (hg_int.mono_set hsub_u) (integrableOn_const hfin_u.ne)]
      _ ≤ ∑ u : Fin n → Fin M, ∫ _ in cell u, (2 * Real.pi * (n : ℝ) / (M : ℝ)) :=
          Finset.sum_le_sum fun u _ => by
            have hsub_u : cell u ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
              (Set.subset_iUnion cell u).trans (hunion_eq.subset.trans hsub_ico)
            have hfin_u : volume (cell u) < ∞ := by
              rw [volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ => by simp
            refine (abs_integral_le_integral_abs).trans ?_
            exact setIntegral_mono_on
              (((hg_int.mono_set hsub_u).sub (integrableOn_const hfin_u.ne)).abs)
              (integrableOn_const hfin_u.ne) (hcell_meas u) (hlip u)
      _ = 2 * Real.pi * (n : ℝ) / (M : ℝ) := by
          simp_rw [setIntegral_const, smul_eq_mul, hcell_vol, ← Finset.sum_mul]
          have hMn_ne : (M : ℝ) ^ n ≠ 0 := pow_ne_zero n hMpos.ne'
          simp [hMn_ne]
  have htend_dg : Tendsto discGamma atTop (𝓝 (rutovitzConst n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * Real.pi * (n : ℝ) / ε)
    refine ⟨max M₀ 1, fun M hM => ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    rw [Real.dist_eq, abs_sub_comm]
    refine (hriem M hM1).trans_lt ?_
    rw [div_lt_iff₀ hMpos]
    have hlt : 2 * Real.pi * (n : ℝ) < (M₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hM₀
    have hle : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hM
    nlinarith
  have htend_cos : Tendsto (fun M : ℕ => Real.cos (Real.pi / (M : ℝ))) atTop (𝓝 1) := by
    rw [← Real.cos_zero]
    exact (Real.continuous_cos.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have htend_prod : Tendsto (fun M : ℕ => discGamma M * Real.cos (Real.pi / (M : ℝ)))
      atTop (𝓝 (rutovitzConst n)) := by
    simpa only [mul_one] using htend_dg.mul htend_cos
  exact le_of_tendsto htend_prod (eventually_atTop.mpr ⟨4, hstep⟩)

private lemma c0Pullback_isLeftBanachModule {S Ω : Type u} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace Ω] [CompactSpace Ω] (π : C(Ω, OnePoint S)) :
    IsLeftBanachModule (c0PullbackAction π) := by
  have heval : ∀ (f : C₀(S, ℂ)) (h : C(Ω, ℂ)) (ω : Ω),
      c0PullbackAction π f h ω = onePointEval f (π ω) * h ω := fun f h ω => by
    cases hπ : π ω <;> (simp only [c0PullbackAction, onePointEval, ContinuousMap.mul_apply,
      ContinuousMap.comp_apply, hπ]; rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; ext ω
    simp only [heval, ContinuousMap.add_apply]
    cases π ω <;> simp [onePointEval, add_mul]
  · intro a h₁ h₂; ext ω
    simp only [heval, ContinuousMap.add_apply, mul_add]
  · intro c a h; ext ω
    simp only [heval, ContinuousMap.smul_apply, smul_eq_mul]
    cases π ω <;> simp [onePointEval, mul_assoc]
  · intro c a h; ext ω
    simp only [heval, ContinuousMap.smul_apply, smul_eq_mul]; ring
  · intro a b h; ext ω
    simp only [heval]
    cases π ω <;> simp [onePointEval, mul_assoc]
  · intro a h
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg h))).mpr fun ω => ?_
    rw [heval, norm_mul]
    refine mul_le_mul ?_ (ContinuousMap.norm_coe_le_norm h ω) (norm_nonneg _) (norm_nonneg a)
    cases π ω with
    | infty => simp [onePointEval]
    | coe s => exact a.toBCF.norm_coe_le_norm s

private lemma rutovitzConst_le_c0PullbackDual {S Ω : Type u} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω] (π : C(Ω, OnePoint S)) {C : ℝ}
    (hinj : IsStrictlyInjectiveWith (dualAct (c0Pullback_isLeftBanachModule π)) C)
    (p : OnePoint S) {n : ℕ} (hcard : (n : ℕ∞) ≤ (π ⁻¹' {p}).encard) :
    rutovitzConst n ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · rw [rutovitzConst_values_and_bounds.1]; exact hinj.1
  · let _ : MeasurableSpace Ω := borel Ω
    have _ : BorelSpace Ω := ⟨rfl⟩
    obtain ⟨F, hFsub, hFcard⟩ := Set.exists_subset_encard_eq hcard
    have hFfin : F.Finite := Set.finite_of_encard_eq_coe hFcard
    have hFnc : hFfin.toFinset.card = n := by
      have : (hFfin.toFinset.card : ℕ∞) = (n : ℕ∞) := by
        rw [← hFcard, ← hFfin.encard_eq_coe_toFinset_card]
      exact_mod_cast this
    let e : Fin n ≃ hFfin.toFinset :=
      (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hFnc)).symm
    let ω : Fin n → Ω := fun j => (e j).1
    have hω_inj : Injective ω := fun i j hij => e.injective (Subtype.ext hij)
    have hω_pi : ∀ j, π (ω j) = p := fun j => hFsub (hFfin.mem_toFinset.mp (e j).2)
    let hM := c0Pullback_isLeftBanachModule π
    let v : Fin n → StrongDual ℂ C(Ω, ℂ) := fun j => evalCLM Ω (ω j)
    have hv_norm : ∀ j, ‖v j‖ ≤ 1 := fun j => LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hv_act : ∀ j (f : C₀(S, ℂ)), dualAct hM (v j) f = onePointEval f p • v j := fun j f => by
      ext h
      change c0PullbackAction π f h (ω j) = onePointEval f p * h (ω j)
      have : π (ω j) = p := hω_pi j
      cases hp : p <;> (simp only [c0PullbackAction, onePointEval, ContinuousMap.mul_apply,
        ContinuousMap.comp_apply, this, hp]; rfl)
    let ind : Fin n → Ω → ℂ := fun j => Set.indicator {ω j} (fun _ => (1 : ℂ))
    have hind_meas : ∀ j, Measurable (ind j) := fun j =>
      measurable_const.indicator (isClosed_singleton.measurableSet)
    have hind_bdd : ∀ j x, ‖ind j x‖ ≤ 1 := fun j x => by
      dsimp [ind]; by_cases h : x = ω j <;> simp [h]
    let P : Fin n → StrongDual ℂ (StrongDual ℂ C(Ω, ℂ)) := fun j =>
      LinearMap.mkContinuous
        { toFun := fun φ => rieszBorelExt φ (ind j)
          map_add' := fun φ₁ φ₂ =>
            (rieszBorelExt_linear_func φ₁ φ₂ 1 (hind_meas j) zero_le_one (hind_bdd j)).1
          map_smul' := fun c φ =>
            (rieszBorelExt_linear_func φ φ c (hind_meas j) zero_le_one (hind_bdd j)).2 }
        1 fun φ => by
          have h := norm_rieszBorelExt_le φ (hind_meas j) zero_le_one (hind_bdd j)
          rw [mul_one] at h; rw [one_mul]; exact h
    have hP_biorth : ∀ i j, P i (v j) = if i = j then 1 else 0 := fun i j => by
      change rieszBorelExt (evalCLM Ω (ω j)) (ind i) = _
      rw [rieszBorelExt_evalCLM (ω j) (hind_meas i) zero_le_one (hind_bdd i)]
      by_cases hij : i = j
      · subst hij; simp [ind]
      · rw [if_neg hij]
        have hne : ω j ≠ ω i := fun h => hij (hω_inj h.symm)
        simp [ind, hne]
    have hP_norm : ∀ φ : StrongDual ℂ C(Ω, ℂ), ∑ i, ‖P i φ‖ ≤ ‖φ‖ := fun φ => by
      let phase : Fin n → ℂ := fun i =>
        if P i φ = 0 then 0 else starRingEnd ℂ (P i φ) / (‖P i φ‖ : ℂ)
      have hph_norm : ∀ i, ‖phase i‖ ≤ 1 := fun i => by
        dsimp [phase]; split_ifs with h
        · simp
        · rw [norm_div, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
      have hph_mul : ∀ i, phase i * P i φ = (‖P i φ‖ : ℂ) := fun i => by
        dsimp [phase]; split_ifs with h
        · simp [h]
        · rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
      let G : Ω → ℂ := fun x => ∑ i : Fin n, phase i * ind i x
      have hG_meas : Measurable G := Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (hind_meas i)
      have hG_bdd : ∀ x, ‖G x‖ ≤ 1 := fun x => by
        by_cases hx : ∃ i, x = ω i
        · obtain ⟨i₀, rfl⟩ := hx
          have : G (ω i₀) = phase i₀ := by
            dsimp [G]
            rw [Finset.sum_eq_single i₀]
            · simp [ind]
            · intro i _ hi
              have hne : ω i₀ ≠ ω i := fun h => hi (hω_inj h).symm
              simp [ind, hne]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [this]; exact hph_norm i₀
        · have : G x = 0 := Finset.sum_eq_zero fun i _ => by
            have hne : x ≠ ω i := fun h => hx ⟨i, h⟩
            simp [ind, hne]
          simp [this]
      have hsum_ext : ∀ s : Finset (Fin n),
          rieszBorelExt φ (fun x => ∑ i ∈ s, phase i * ind i x) =
          ∑ i ∈ s, phase i * rieszBorelExt φ (ind i) := fun s => by
        refine Finset.induction_on s ?_ fun i s his ih => ?_
        · simp only [Finset.sum_empty]
          simpa using rieszBorelExt_smul_fn φ 0 (fun _ => 0)
        · simp_rw [Finset.sum_insert his]
          have hadd := rieszBorelExt_add_fn φ (g₁ := fun x => phase i * ind i x)
              (g₂ := fun x => ∑ k ∈ s, phase k * ind k x)
              (measurable_const.mul (hind_meas i))
              (Finset.measurable_sum s fun k _ => measurable_const.mul (hind_meas k))
              (B₁ := 1) (B₂ := s.card)
              (fun x => (norm_mul _ _).le.trans
                ((mul_le_mul (hph_norm i) (hind_bdd i x) (norm_nonneg _) zero_le_one).trans
                  (mul_one 1).le))
              (fun x => (norm_sum_le _ _).trans
                ((Finset.sum_le_sum fun k _ => (norm_mul _ _).le.trans
                  ((mul_le_mul (hph_norm k) (hind_bdd k x) (norm_nonneg _) zero_le_one).trans
                    (mul_one 1).le)).trans (by simp)))
          rw [hadd, rieszBorelExt_smul_fn, ih]
      have heq : ((∑ i, ‖P i φ‖ : ℝ) : ℂ) = rieszBorelExt φ G := by
        rw [Complex.ofReal_sum]
        simp_rw [← hph_mul]
        exact (hsum_ext Finset.univ).symm
      calc ∑ i, ‖P i φ‖ = ‖((∑ i, ‖P i φ‖ : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        _ = ‖rieszBorelExt φ G‖ := by rw [heq]
        _ ≤ ‖φ‖ := by
            simpa only [mul_one] using norm_rieszBorelExt_le φ hG_meas zero_le_one hG_bdd
    exact rutovitzConst_le_of_scalar_l1_retract (dualAct_isRightBanachModule hM) hinj p hnpos
      v hv_norm hv_act P hP_biorth hP_norm

private lemma two_le_c0PullbackDual_of_infty_fiber {S Ω : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
    (π : C(Ω, OnePoint S)) (s₀ : S) (ω0 : Ω) (hω0 : π ω0 = none) {C : ℝ}
    (hinj : IsStrictlyInjectiveWith (dualAct (c0Pullback_isLeftBanachModule π)) C) :
    2 ≤ C := by
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Ω := ⟨rfl⟩
  obtain ⟨U, hU_comp, hU_mem⟩ := exists_compact_mem_nhds s₀
  obtain ⟨a₀r, ha₀_eq, ha₀_supp, _, ha₀_01⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := s₀))
      (isClosed_compl_iff.mpr isOpen_interior)
      (Set.disjoint_singleton_left.mpr fun h => h (mem_interior_iff_mem_nhds.mpr hU_mem))
  have ha₀_cs : HasCompactSupport a₀r :=
    HasCompactSupport.of_support_subset_isCompact hU_comp fun x hx =>
      interior_subset (by_contra fun hni => hx (ha₀_supp (Set.mem_compl hni)))
  let a₀cc : C_c(S, ℂ) :=
    ⟨⟨fun x => (a₀r x : ℂ), Complex.continuous_ofReal.comp a₀r.continuous⟩,
     ha₀_cs.comp_left Complex.ofReal_zero⟩
  let a₀ : C₀(S, ℂ) := a₀cc
  have ha₀_s₀ : a₀ s₀ = 1 := by
    change (a₀r s₀ : ℂ) = 1
    have h1 : a₀r s₀ = 1 := ha₀_eq (Set.mem_singleton s₀)
    rw [h1, Complex.ofReal_one]
  let Y : Type u := ULift.{u} (Fin 2 → ℂ)
  let actY : Y → C₀(S, ℂ) → Y := fun y a => ULift.up ![a s₀ * y.down 0, a s₀ * y.down 0]
  have hactY : IsRightBanachModule actY := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y₁ y₂ a; apply ULift.ext; ext i
      fin_cases i <;> exact mul_add (a s₀) (y₁.down 0) (y₂.down 0)
    · intro y a b; apply ULift.ext; ext i
      fin_cases i <;> (change (a s₀ + b s₀) * y.down 0 = a s₀ * y.down 0 + b s₀ * y.down 0; ring)
    · intro c y a; apply ULift.ext; ext i
      fin_cases i <;> (change a s₀ * (c * y.down 0) = c * (a s₀ * y.down 0); ring)
    · intro c y a; apply ULift.ext; ext i
      fin_cases i <;> (change (c * a s₀) * y.down 0 = c * (a s₀ * y.down 0); ring)
    · intro y a b; apply ULift.ext; ext i
      fin_cases i <;> (change (a s₀ * b s₀) * y.down 0 = b s₀ * (a s₀ * y.down 0); ring)
    · intro y a
      change ‖(actY y a).down‖ ≤ ‖y.down‖ * ‖a‖
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg y.down) (norm_nonneg a))).mpr
        fun i => ?_
      have h : ‖(actY y a).down i‖ = ‖y.down 0‖ * ‖a s₀‖ := by
        fin_cases i <;> exact (norm_mul (a s₀) (y.down 0)).trans (mul_comm _ _)
      rw [h]
      exact mul_le_mul (norm_le_pi_norm y.down 0)
        (a.toBCF.norm_coe_le_norm s₀) (norm_nonneg _) (norm_nonneg y.down)
  let e₀ : Y := ULift.up ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖e₀.down‖ = 1
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by fin_cases i <;> simp [e₀])
      (by simpa [e₀] using norm_le_pi_norm e₀.down 1)
  let Xsub : Submodule ℂ Y := Submodule.span ℂ {e₀}
  have _ : FiniteDimensional ℂ Xsub := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e₀)
  have _ : CompleteSpace Xsub := FiniteDimensional.complete ℂ Xsub
  let actX : Xsub → C₀(S, ℂ) → Xsub := fun _ _ => 0
  have hactX : IsRightBanachModule actX :=
    ⟨fun _ _ _ => (add_zero 0).symm, fun _ _ _ => (add_zero 0).symm,
     fun _ _ _ => (smul_zero _).symm, fun _ _ _ => (smul_zero _).symm,
     fun _ _ _ => rfl,
     fun x a => by rw [norm_zero]; exact mul_nonneg (norm_nonneg x) (norm_nonneg a)⟩
  have hsub_morph : IsRightModuleMorphism actX actY Xsub.subtypeL := fun x a => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    change (0 : Y) = actY x.1 a
    rw [← hc]
    apply ULift.ext; ext i; fin_cases i <;> (change (0 : ℂ) = a s₀ * (c * 0); ring)
  let hM := c0Pullback_isLeftBanachModule π
  let v0 : StrongDual ℂ C(Ω, ℂ) := evalCLM Ω ω0
  have hv0_norm : ‖v0‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound v0 zero_le_one fun h => by
      rw [one_mul]; exact h.norm_coe_le_norm ω0
  have hv0_act : ∀ a : C₀(S, ℂ), dualAct hM v0 a = 0 := fun a => by
    ext h
    have hpt : (c0PullbackAction π a h) ω0 = 0 := by
      unfold c0PullbackAction
      rw [ContinuousMap.mul_apply, ContinuousMap.comp_apply, hω0]
      change (0 : ℂ) * h ω0 = 0
      exact zero_mul (h ω0)
    exact hpt
  let φ : Xsub →L[ℂ] StrongDual ℂ C(Ω, ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun x => x.1.down 1 • v0
        map_add' := fun x₁ x₂ => add_smul _ _ _
        map_smul' := fun c x => mul_smul c _ _ }
      1 fun x => by
        rw [one_mul]
        calc ‖x.1.down 1 • v0‖ = ‖x.1.down 1‖ * ‖v0‖ := norm_smul _ _
          _ ≤ ‖x.1.down 1‖ * 1 :=
              mul_le_mul_of_nonneg_left hv0_norm (norm_nonneg _)
          _ = ‖x.1.down 1‖ := mul_one _
          _ ≤ ‖x‖ := norm_le_pi_norm x.1.down 1
  have hφ_morph : IsRightModuleMorphism actX (dualAct hM) φ := fun x a => by
    change φ 0 = dualAct hM (x.1.down 1 • v0) a
    rw [map_zero, (dualAct_isRightBanachModule hM).2.2.1, hv0_act a, smul_zero]
  have hφ_norm : ‖φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨ψ, hψ_morph, hψ_comp, hψ_norm⟩ := hinj.2 Xsub actX hactX Y actY hactY
    Xsub.subtypeL hsub_morph (fun _ _ => rfl) φ hφ_morph
  have hψ_le : ‖ψ‖ ≤ C := hψ_norm.trans ((mul_le_mul_of_nonneg_left hφ_norm hinj.1).trans
    (mul_one C).le)
  have hψ_e₀ : ψ e₀ = v0 := by
    have h := DFunLike.congr_fun hψ_comp ⟨e₀, Submodule.subset_span rfl⟩
    simpa [φ, e₀] using h
  let ind0 : Ω → ℂ := Set.indicator {ω0} (fun _ => (1 : ℂ))
  have hind_meas : Measurable ind0 := measurable_const.indicator isClosed_singleton.measurableSet
  have hind_bdd : ∀ ω, ‖ind0 ω‖ ≤ 1 := fun ω => by
    dsimp [ind0]; by_cases h : ω = ω0 <;> simp [h]
  have hP_v0 : rieszBorelExt v0 ind0 = 1 := by
    rw [rieszBorelExt_evalCLM ω0 hind_meas zero_le_one hind_bdd]; simp [ind0]
  let e₁ : Y := ULift.up ![1, 1]
  have he₁_fix : actY e₁ a₀ = e₁ := by
    ext i; fin_cases i <;> (change a₀ s₀ * 1 = 1; rw [ha₀_s₀, mul_one])
  have hP_e₁ : rieszBorelExt (ψ e₁) ind0 = 0 := by
    have h1 : ψ e₁ = dualAct hM (ψ e₁) a₀ := by
      conv_lhs => rw [← he₁_fix]
      exact hψ_morph e₁ a₀
    rw [h1]
    let aExt : C(Ω, ℂ) := (OnePoint.continuousMapMk a₀.toContinuousMap 0
      (@coclosedCompact_eq_cocompact S _ _ ▸ zero_at_infty a₀)).comp π
    have hcomp := rieszBorelExt_mul_cont (ψ e₁) aExt hind_meas zero_le_one hind_bdd
    have hfn : (fun ω => aExt ω * ind0 ω) = fun _ => (0 : ℂ) := by
      ext ω; by_cases h : ω = ω0
      · subst h
        have ha0 : aExt ω = 0 := by
          dsimp only [aExt]; rw [ContinuousMap.comp_apply, hω0]; rfl
        rw [ha0, zero_mul]
      · simp [ind0, h]
    have hzero : rieszBorelExt (ψ e₁) (fun _ => (0 : ℂ)) = 0 := by
      simpa using rieszBorelExt_smul_fn (ψ e₁) 0 (fun _ => 0)
    let mulALin : C(Ω, ℂ) →ₗ[ℂ] C(Ω, ℂ) :=
      { toFun := fun h => aExt * h
        map_add' := mul_add aExt
        map_smul' := fun c h => ContinuousMap.ext fun ω => mul_left_comm (aExt ω) c (h ω) }
    have hdual_eq : dualAct hM (ψ e₁) a₀ = (ψ e₁).comp
        (mulALin.mkContinuous ‖aExt‖ fun h => norm_mul_le aExt h) := by
      ext h; rfl
    rw [hdual_eq, hcomp, hfn, hzero]
  let yStar : Y := ULift.up ![-1, 1]
  have hy_norm : ‖yStar‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by fin_cases i <;> simp [yStar]
  have hy_eq : yStar = (2 : ℂ) • e₀ + (-1 : ℂ) • e₁ := by
    apply ULift.ext; ext i
    fin_cases i
    · change (-1 : ℂ) = 2 * 0 + (-1) * 1; norm_num
    · change (1 : ℂ) = 2 * 1 + (-1) * 1; norm_num
  have hP_y : rieszBorelExt (ψ yStar) ind0 = 2 := by
    rw [hy_eq, map_add, map_smul, map_smul,
      (rieszBorelExt_linear_func ((2 : ℂ) • ψ e₀) ((-1 : ℂ) • ψ e₁) 1
        hind_meas zero_le_one hind_bdd).1,
      (rieszBorelExt_linear_func (ψ e₀) 0 2 hind_meas zero_le_one hind_bdd).2,
      (rieszBorelExt_linear_func (ψ e₁) 0 (-1) hind_meas zero_le_one hind_bdd).2,
      hψ_e₀, hP_v0, hP_e₁]
    norm_num
  calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
    _ = ‖rieszBorelExt (ψ yStar) ind0‖ := by rw [hP_y]
    _ ≤ ‖ψ yStar‖ := by
        simpa only [mul_one] using norm_rieszBorelExt_le (ψ yStar) hind_meas zero_le_one hind_bdd
    _ ≤ ‖ψ‖ * 1 := (ψ.le_opNorm yStar).trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg ψ))
    _ ≤ C := by rw [mul_one]; exact hψ_le

/-! ### Section 3: Strict flatness of pullback modules `C(Ω, ℂ)` over `C₀(S, ℂ)` -/

private lemma weaklyRegular_add_of_finite {K : Type u} [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ₁ μ₂ : Measure K) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [μ₁.WeaklyRegular] [μ₂.WeaklyRegular] : (μ₁ + μ₂).WeaklyRegular := by
  refine Measure.InnerRegularWRT.weaklyRegular_of_finite (μ₁ + μ₂) fun V hV r hr => ?_
  change r < μ₁ V + μ₂ V at hr
  have h1 : μ₁ V ≠ ∞ := measure_ne_top μ₁ V
  have h2 : μ₂ V ≠ ∞ := measure_ne_top μ₂ V
  have hr_top : r ≠ ∞ := (lt_of_lt_of_le hr (by exact le_top)).ne
  have hgap : 0 < (μ₁ V).toReal + (μ₂ V).toReal - r.toReal := by
    have hlt : r.toReal < (μ₁ V + μ₂ V).toReal :=
      ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hr
    rw [ENNReal.toReal_add h1 h2] at hlt
    linarith
  set δ := ((μ₁ V).toReal + (μ₂ V).toReal - r.toReal) / 3
  have hδ : 0 < δ := by positivity
  have hex₁ : ∃ F₁, F₁ ⊆ V ∧ IsClosed F₁ ∧ (μ₁ V).toReal - δ ≤ (μ₁ F₁).toReal := by
    by_cases hpos : 0 < (μ₁ V).toReal - δ
    · have hlt₁ : ENNReal.ofReal ((μ₁ V).toReal - δ) < μ₁ V := by
        have hlt' : ENNReal.ofReal ((μ₁ V).toReal - δ) < ENNReal.ofReal (μ₁ V).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (sub_lt_self _ hδ)
        rwa [ENNReal.ofReal_toReal h1] at hlt'
      obtain ⟨F₁, hF₁V, hF₁c, hF₁m⟩ :=
        Measure.WeaklyRegular.innerRegular hV _ hlt₁
      refine ⟨F₁, hF₁V, hF₁c, ?_⟩
      have := ENNReal.toReal_mono (measure_ne_top μ₁ F₁) hF₁m.le
      rwa [ENNReal.toReal_ofReal hpos.le] at this
    · exact ⟨∅, empty_subset V, isClosed_empty, by simp; linarith⟩
  have hex₂ : ∃ F₂, F₂ ⊆ V ∧ IsClosed F₂ ∧ (μ₂ V).toReal - δ ≤ (μ₂ F₂).toReal := by
    by_cases hpos : 0 < (μ₂ V).toReal - δ
    · have hlt₂ : ENNReal.ofReal ((μ₂ V).toReal - δ) < μ₂ V := by
        have hlt' : ENNReal.ofReal ((μ₂ V).toReal - δ) < ENNReal.ofReal (μ₂ V).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (sub_lt_self _ hδ)
        rwa [ENNReal.ofReal_toReal h2] at hlt'
      obtain ⟨F₂, hF₂V, hF₂c, hF₂m⟩ :=
        Measure.WeaklyRegular.innerRegular hV _ hlt₂
      refine ⟨F₂, hF₂V, hF₂c, ?_⟩
      have := ENNReal.toReal_mono (measure_ne_top μ₂ F₂) hF₂m.le
      rwa [ENNReal.toReal_ofReal hpos.le] at this
    · exact ⟨∅, empty_subset V, isClosed_empty, by simp; linarith⟩
  obtain ⟨F₁, hF₁V, hF₁c, hF₁m⟩ := hex₁
  obtain ⟨F₂, hF₂V, hF₂c, hF₂m⟩ := hex₂
  refine ⟨F₁ ∪ F₂, union_subset hF₁V hF₂V, hF₁c.union hF₂c, ?_⟩
  change r < μ₁ (F₁ ∪ F₂) + μ₂ (F₁ ∪ F₂)
  have hm₁ : (μ₁ F₁).toReal ≤ (μ₁ (F₁ ∪ F₂)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ₁ _) (measure_mono subset_union_left)
  have hm₂ : (μ₂ F₂).toReal ≤ (μ₂ (F₁ ∪ F₂)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ₂ _) (measure_mono subset_union_right)
  have hsum : r.toReal < ((μ₁ (F₁ ∪ F₂)) + (μ₂ (F₁ ∪ F₂))).toReal := by
    rw [ENNReal.toReal_add (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)]
    have : 3 * δ = (μ₁ V).toReal + (μ₂ V).toReal - r.toReal := by dsimp [δ]; ring
    linarith
  exact (ENNReal.toReal_lt_toReal hr_top
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ₁ _, measure_ne_top μ₂ _⟩)).mp hsum

private lemma weaklyRegular_map_restrict {Ω₀ K : Type*} [TopologicalSpace Ω₀] [T2Space Ω₀]
    [MeasurableSpace Ω₀] [BorelSpace Ω₀] [TopologicalSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure Ω₀) [IsFiniteMeasure ν] [ν.Regular]
    (B : Set Ω₀) {π₀ : Ω₀ → K} (hπ₀ : Continuous π₀) :
    ((ν.restrict B).map π₀).WeaklyRegular := by
  have hreg : (ν.restrict B).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top ν B)
  have hfin : IsFiniteMeasure ((ν.restrict B).map π₀) :=
    Measure.isFiniteMeasure_map (ν.restrict B) π₀
  refine Measure.InnerRegularWRT.weaklyRegular_of_finite _ fun V hV r hr => ?_
  rw [Measure.map_apply hπ₀.measurable hV.measurableSet] at hr
  obtain ⟨L, hLV, hLc, hLr⟩ := hreg.innerRegular (hV.preimage hπ₀) r hr
  refine ⟨π₀ '' L, image_subset_iff.mpr hLV, (hLc.image hπ₀).isClosed, ?_⟩
  rw [Measure.map_apply hπ₀.measurable (hLc.image hπ₀).isClosed.measurableSet]
  exact lt_of_lt_of_le hLr (measure_mono (subset_preimage_image π₀ L))

private lemma norm_ind_le {α : Type*} (B : Set α) (f : α → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M) (x : α) : ‖B.indicator f x‖ ≤ M := by
  by_cases hx : x ∈ B <;> simp [hx, hM, hf x]

private noncomputable def pushRestrict {Ω₀ K : Type u} [TopologicalSpace Ω₀] [T2Space Ω₀]
    [CompactSpace Ω₀] [MeasurableSpace Ω₀] [BorelSpace Ω₀] [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (π₀ : C(Ω₀, K)) (B : Set Ω₀)
    (hB : MeasurableSet B) (ν : StrongDual ℂ C(Ω₀, ℂ)) : StrongDual ℂ C(K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => rieszBorelExt ν (B.indicator (f ∘ π₀))
      map_add' := fun f₁ f₂ => by
        have h1 : Measurable (B.indicator ((f₁ : K → ℂ) ∘ π₀)) :=
          (f₁.continuous.comp π₀.continuous).measurable.indicator hB
        have h2 : Measurable (B.indicator ((f₂ : K → ℂ) ∘ π₀)) :=
          (f₂.continuous.comp π₀.continuous).measurable.indicator hB
        have heq : B.indicator (((f₁ + f₂ : C(K, ℂ)) : K → ℂ) ∘ π₀) =
            B.indicator (f₁ ∘ π₀) + B.indicator (f₂ ∘ π₀) := by
          ext ω; by_cases hω : ω ∈ B <;> simp [hω]
        rw [heq]
        exact rieszBorelExt_add_fn ν h1 h2
          (norm_ind_le B _ (norm_nonneg f₁) fun _ => f₁.norm_coe_le_norm _)
          (norm_ind_le B _ (norm_nonneg f₂) fun _ => f₂.norm_coe_le_norm _)
      map_smul' := fun c f => by
        have h1 : Measurable (B.indicator ((f : K → ℂ) ∘ π₀)) :=
          (f.continuous.comp π₀.continuous).measurable.indicator hB
        have heq : B.indicator (((c • f : C(K, ℂ)) : K → ℂ) ∘ π₀) =
            fun ω => c * B.indicator (f ∘ π₀) ω := by
          ext ω; by_cases hω : ω ∈ B <;> simp [hω]
        rw [heq, smul_eq_mul]
        exact rieszBorelExt_smul_fn ν c _ }
    ‖ν‖ fun f =>
      norm_rieszBorelExt_le ν ((f.continuous.comp π₀.continuous).measurable.indicator hB)
        (norm_nonneg f) fun ω => norm_ind_le B _ (norm_nonneg f) (fun _ => f.norm_coe_le_norm _) ω

private lemma rieszBorelExt_pushRestrict {Ω₀ K : Type u} [TopologicalSpace Ω₀] [T2Space Ω₀]
    [CompactSpace Ω₀] [MeasurableSpace Ω₀] [BorelSpace Ω₀] [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (π₀ : C(Ω₀, K)) {B : Set Ω₀}
    (hB : MeasurableSet B) (ν : StrongDual ℂ C(Ω₀, ℂ)) {g : K → ℂ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ p, ‖g p‖ ≤ M) :
    rieszBorelExt (pushRestrict π₀ B hB ν) g = rieszBorelExt ν (B.indicator (g ∘ π₀)) := by
  let μ := pushRestrict π₀ B hB ν
  let σ₁ : Measure K := rieszTotalMeasure μ
  let τ : Measure Ω₀ := rieszTotalMeasure ν
  obtain ⟨_, _⟩ := rieszTotalMeasure_finite_regular μ
  obtain ⟨_, _⟩ := rieszTotalMeasure_finite_regular ν
  let σ₂ : Measure K := (τ.restrict B).map π₀
  have _ : IsFiniteMeasure σ₂ := Measure.isFiniteMeasure_map (τ.restrict B) π₀
  have _ : σ₂.WeaklyRegular := weaklyRegular_map_restrict τ B π₀.continuous
  have _ : (σ₁ + σ₂).WeaklyRegular := weaklyRegular_add_of_finite σ₁ σ₂
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, hfM, hfint⟩ :=
    exists_continuous_L1_approx_bounded (σ₁ + σ₂) hg hM hgM (half_pos hε)
  have hfg : Measurable (fun p => ‖f p - g p‖) := (f.continuous.measurable.sub hg).norm
  have hint₁ : Integrable (fun p => ‖f p - g p‖) σ₁ :=
    Integrable.of_bound hfg.aestronglyMeasurable (2 * M) (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hfM p, hgM p]))
  have hint₂ : Integrable (fun p => ‖f p - g p‖) σ₂ :=
    Integrable.of_bound hfg.aestronglyMeasurable (2 * M) (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hfM p, hgM p]))
  rw [integral_add_measure hint₁ hint₂] at hfint
  have hnn₁ : 0 ≤ ∫ p, ‖f p - g p‖ ∂σ₁ := integral_nonneg fun _ => norm_nonneg _
  have hnn₂ : 0 ≤ ∫ p, ‖f p - g p‖ ∂σ₂ := integral_nonneg fun _ => norm_nonneg _
  have hd₁ : ‖rieszBorelExt μ g - μ f‖ ≤ ∫ p, ‖f p - g p‖ ∂σ₁ := by
    rw [← rieszBorelExt_continuous μ f, norm_sub_rev]
    exact norm_rieszBorelExt_sub_le_total μ f.continuous.measurable hg hfM hgM
  have hd₂ : ‖μ f - rieszBorelExt ν (B.indicator (g ∘ π₀))‖ ≤ ∫ p, ‖f p - g p‖ ∂σ₂ := by
    change ‖rieszBorelExt ν (B.indicator (f ∘ π₀)) - rieszBorelExt ν (B.indicator (g ∘ π₀))‖ ≤ _
    refine (norm_rieszBorelExt_sub_le_total ν
      ((f.continuous.comp π₀.continuous).measurable.indicator hB)
      ((hg.comp π₀.continuous.measurable).indicator hB)
      (fun ω => norm_ind_le B _ hM (fun _ => hfM _) ω)
      (fun ω => norm_ind_le B _ hM (fun _ => hgM _) ω)).trans_eq ?_
    have hind : (fun ω => ‖B.indicator (f ∘ π₀) ω - B.indicator (g ∘ π₀) ω‖) =
        B.indicator (fun ω => ‖f (π₀ ω) - g (π₀ ω)‖) := by
      ext ω; by_cases hω : ω ∈ B <;> simp [hω]
    rw [hind, integral_indicator hB,
      integral_map π₀.continuous.aemeasurable hfg.aestronglyMeasurable]
  rw [dist_eq_norm]
  calc ‖rieszBorelExt μ g - rieszBorelExt ν (B.indicator (g ∘ π₀))‖
      ≤ ‖rieszBorelExt μ g - μ f‖ + ‖μ f - rieszBorelExt ν (B.indicator (g ∘ π₀))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ (μ f) _
    _ ≤ (∫ p, ‖f p - g p‖ ∂σ₁) + (∫ p, ‖f p - g p‖ ∂σ₂) := add_le_add hd₁ hd₂
    _ ≤ ε := by linarith

private lemma sum_norm_pushRestrict_le {Ω₀ K : Type u} [TopologicalSpace Ω₀] [T2Space Ω₀]
    [CompactSpace Ω₀] [MeasurableSpace Ω₀] [BorelSpace Ω₀] [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (π₀ : C(Ω₀, K)) {N : ℕ}
    (B : Fin N → Set Ω₀) (hB : ∀ j, MeasurableSet (B j))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j))) (ν : StrongDual ℂ C(Ω₀, ℂ)) :
    ∑ j : Fin N, ‖pushRestrict π₀ (B j) (hB j) ν‖ ≤ ‖ν‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hex : ∀ j : Fin N, ∃ f : C(K, ℂ), ‖f‖ ≤ 1 ∧
      ‖pushRestrict π₀ (B j) (hB j) ν‖ - δ ≤ (pushRestrict π₀ (B j) (hB j) ν f).re := by
    intro j
    set μ := pushRestrict π₀ (B j) (hB j) ν
    obtain ⟨f₀, hf₀n, hf₀v⟩ : ∃ f₀ : C(K, ℂ), ‖f₀‖ ≤ 1 ∧ ‖μ‖ - δ ≤ ‖μ f₀‖ := by
      by_cases hpos : 0 < ‖μ‖ - δ
      · obtain ⟨g, hgv⟩ : ∃ g : C(K, ℂ), (‖μ‖ - δ) * ‖g‖ < ‖μ g‖ := by
          by_contra hall
          have hle : ‖μ‖ ≤ ‖μ‖ - δ := ContinuousLinearMap.opNorm_le_bound μ hpos.le
            fun g => not_lt.mp fun hlt => hall ⟨g, hlt⟩
          linarith
        have hgn : 0 < ‖g‖ := by
          by_contra h0
          have hg0 : g = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
          simp [hg0] at hgv
        refine ⟨(‖g‖⁻¹ : ℝ) • g, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn.le), inv_mul_cancel₀ hgn.ne']
        · rw [show ((‖g‖⁻¹ : ℝ) • g) = ((‖g‖⁻¹ : ℝ) : ℂ) • g from rfl, map_smul, smul_eq_mul,
            norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hgn.le),
            inv_mul_eq_div, le_div_iff₀ hgn]
          exact hgv.le
      · exact ⟨0, by simp, by simp; linarith⟩
    let w := μ f₀
    let c : ℂ := if w = 0 then 1 else (star w) / (‖w‖ : ℂ)
    have hc : ‖c‖ = 1 := by
      dsimp only [c]; split_ifs with hw
      · simp
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
          div_self (norm_ne_zero_iff.mpr hw)]
    refine ⟨c • f₀, by rwa [norm_smul, hc, one_mul], ?_⟩
    have hre : (μ (c • f₀)).re = ‖w‖ := by
      rw [map_smul, smul_eq_mul]; dsimp only [c]
      split_ifs with hw
      · simp [w, hw]
      · have hmul : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]; simpa [sq] using Complex.mul_conj' w
        rw [div_mul_eq_mul_div, hmul, show ((‖w‖ ^ 2 : ℝ) : ℂ) / (‖w‖ : ℂ) = (‖w‖ : ℂ) by
          have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
          field_simp; push_cast; ring, Complex.ofReal_re]
    linarith
  choose f hfn hfv using hex
  let G : Ω₀ → ℂ := fun ω => ∑ j : Fin N, (B j).indicator ((f j : K → ℂ) ∘ π₀) ω
  have hGm : Measurable G := Finset.measurable_sum Finset.univ fun j _ =>
    ((f j).continuous.comp π₀.continuous).measurable.indicator (hB j)
  have hGb : ∀ ω, ‖G ω‖ ≤ 1 := fun ω => by
    by_cases hexj : ∃ j₀, ω ∈ B j₀
    · obtain ⟨j₀, hj₀⟩ := hexj
      have hsingle : G ω = f j₀ (π₀ ω) := by
        dsimp only [G]; rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne
          exact indicator_of_notMem (disjoint_left.mp (hdisj hne.symm) hj₀) _
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hsingle]; exact ((f j₀).norm_coe_le_norm _).trans (hfn j₀)
    · have h0 : G ω = 0 := Finset.sum_eq_zero fun j _ =>
        indicator_of_notMem (fun hj => hexj ⟨j, hj⟩) _
      rw [h0, norm_zero]; exact zero_le_one
  have hsum_eq : rieszBorelExt ν G = ∑ j : Fin N, pushRestrict π₀ (B j) (hB j) ν (f j) := by
    change rieszBorelExt ν G = ∑ j : Fin N, rieszBorelExt ν ((B j).indicator (f j ∘ π₀))
    have : ∀ s : Finset (Fin N),
        rieszBorelExt ν (fun ω => ∑ j ∈ s, (B j).indicator ((f j : K → ℂ) ∘ π₀) ω) =
          ∑ j ∈ s, rieszBorelExt ν ((B j).indicator (f j ∘ π₀)) := by
      intro s
      refine Finset.induction_on s
        (by simpa using rieszBorelExt_smul_fn ν 0 (fun _ => 0)) fun a s has ih => ?_
      simp_rw [Finset.sum_insert has]
      have hadd := rieszBorelExt_add_fn ν
        (g₁ := (B a).indicator ((f a : K → ℂ) ∘ π₀))
        (g₂ := fun ω => ∑ j ∈ s, (B j).indicator ((f j : K → ℂ) ∘ π₀) ω)
        (((f a).continuous.comp π₀.continuous).measurable.indicator (hB a))
        (Finset.measurable_sum s fun j _ =>
          ((f j).continuous.comp π₀.continuous).measurable.indicator (hB j))
        (norm_ind_le (B a) _ zero_le_one fun _ => ((f a).norm_coe_le_norm _).trans (hfn a))
        (fun ω => (norm_sum_le s _).trans ((Finset.sum_le_sum fun j (_ : j ∈ s) =>
          norm_ind_le (B j) _ zero_le_one (fun _ =>
            ((f j).norm_coe_le_norm _).trans (hfn j)) ω).trans
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])))
      rw [hadd, ih]
    exact this Finset.univ
  have hre_le : ∑ j : Fin N, (pushRestrict π₀ (B j) (hB j) ν (f j)).re ≤ ‖ν‖ := by
    rw [← Complex.re_sum, ← hsum_eq]
    exact (Complex.re_le_norm _).trans (by
      simpa using norm_rieszBorelExt_le ν hGm zero_le_one hGb)
  have h1 : (∑ j : Fin N, ‖pushRestrict π₀ (B j) (hB j) ν‖) - (N : ℝ) * δ ≤
      ∑ j : Fin N, (pushRestrict π₀ (B j) (hB j) ν (f j)).re := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hfv j
    simpa [Finset.sum_sub_distrib] using this
  have hNδ : (N : ℝ) * δ ≤ ε := by
    dsimp only [δ]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  linarith

private def closedRatBox {d : ℕ} (q : Fin d → ℚ × ℚ × ℚ × ℚ) : Set (Fin d → ℂ) :=
  {z | ∀ l : Fin d, ((q l).1 : ℝ) ≤ (z l).re ∧ (z l).re ≤ ((q l).2.1 : ℝ) ∧
    ((q l).2.2.1 : ℝ) ≤ (z l).im ∧ (z l).im ≤ ((q l).2.2.2 : ℝ)}

private lemma isClosed_closedRatBox {d : ℕ} (q : Fin d → ℚ × ℚ × ℚ × ℚ) :
    IsClosed (closedRatBox q) := by
  have heq : closedRatBox q = ⋂ l : Fin d,
      {z : Fin d → ℂ | ((q l).1 : ℝ) ≤ (z l).re} ∩
      {z : Fin d → ℂ | (z l).re ≤ ((q l).2.1 : ℝ)} ∩
      {z : Fin d → ℂ | ((q l).2.2.1 : ℝ) ≤ (z l).im} ∩
      {z : Fin d → ℂ | (z l).im ≤ ((q l).2.2.2 : ℝ)} := by
    ext z; simp [closedRatBox, and_assoc]
  rw [heq]
  refine isClosed_iInter fun l => ?_
  have hre : Continuous (fun z : Fin d → ℂ => (z l).re) :=
    Complex.continuous_re.comp (continuous_apply l)
  have him : Continuous (fun z : Fin d → ℂ => (z l).im) :=
    Complex.continuous_im.comp (continuous_apply l)
  exact (((isClosed_le continuous_const hre).inter (isClosed_le hre continuous_const)).inter
    (isClosed_le continuous_const him)).inter (isClosed_le him continuous_const)

private lemma exists_disjoint_closedRatBox {d r : ℕ} {z : Fin r → Fin d → ℂ}
    (hinj : Function.Injective z) :
    ∃ q : Fin r → Fin d → ℚ × ℚ × ℚ × ℚ,
      (∀ j, z j ∈ closedRatBox (q j)) ∧
      Pairwise (fun i j => Disjoint (closedRatBox (q i)) (closedRatBox (q j))) := by
  have hexδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin r, i ≠ j → δ ≤ ‖z i - z j‖ := by
    let pairs : Finset (Fin r × Fin r) := Finset.univ.filter fun p => p.1 ≠ p.2
    by_cases hne : pairs.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := pairs.exists_min_image (fun p => ‖z p.1 - z p.2‖) hne
      have hp₀ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      refine ⟨‖z p₀.1 - z p₀.2‖, norm_sub_pos_iff.mpr (hinj.ne hp₀ne), fun i j hij =>
        hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
    · exact ⟨1, one_pos, fun i j hij =>
        absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hne⟩
  obtain ⟨δ, hδ, hsep⟩ := hexδ
  have hcoord : ∀ (j : Fin r) (l : Fin d), ∃ c : ℚ × ℚ × ℚ × ℚ,
      (z j l).re - δ / 4 < (c.1 : ℝ) ∧ (c.1 : ℝ) ≤ (z j l).re ∧
      (z j l).re ≤ (c.2.1 : ℝ) ∧ (c.2.1 : ℝ) < (z j l).re + δ / 4 ∧
      (z j l).im - δ / 4 < (c.2.2.1 : ℝ) ∧ (c.2.2.1 : ℝ) ≤ (z j l).im ∧
      (z j l).im ≤ (c.2.2.2 : ℝ) ∧ (c.2.2.2 : ℝ) < (z j l).im + δ / 4 := fun j l => by
    obtain ⟨a₁, ha₁l, ha₁u⟩ := exists_rat_btwn (x := (z j l).re - δ / 4) (y := (z j l).re)
      (by linarith)
    obtain ⟨b₁, hb₁l, hb₁u⟩ := exists_rat_btwn (x := (z j l).re) (y := (z j l).re + δ / 4)
      (by linarith)
    obtain ⟨a₂, ha₂l, ha₂u⟩ := exists_rat_btwn (x := (z j l).im - δ / 4) (y := (z j l).im)
      (by linarith)
    obtain ⟨b₂, hb₂l, hb₂u⟩ := exists_rat_btwn (x := (z j l).im) (y := (z j l).im + δ / 4)
      (by linarith)
    exact ⟨(a₁, b₁, a₂, b₂), ha₁l, ha₁u.le, hb₁l.le, hb₁u, ha₂l, ha₂u.le, hb₂l.le, hb₂u⟩
  choose q hq using hcoord
  refine ⟨q, fun j l => ⟨(hq j l).2.1, (hq j l).2.2.1, (hq j l).2.2.2.2.2.1,
    (hq j l).2.2.2.2.2.2.1⟩, fun i j hij => Set.disjoint_left.mpr fun w hwi hwj => ?_⟩
  have hlt : ‖z i - z j‖ < δ := by
    refine (pi_norm_lt_iff hδ).mpr fun l => ?_
    have hi := hwi l; have hj := hwj l
    have hqi := hq i l; have hqj := hq j l
    have hre : |(z i l - z j l).re| < δ / 2 := by
      rw [Complex.sub_re, abs_lt]; constructor <;> linarith
    have him : |(z i l - z j l).im| < δ / 2 := by
      rw [Complex.sub_im, abs_lt]; constructor <;> linarith
    exact (Complex.norm_le_abs_re_add_abs_im (z i l - z j l)).trans_lt (by linarith)
  exact not_lt_of_ge (hsep i j hij) hlt

private lemma exists_borel_fiber_lift {K : Type u} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {d N : ℕ}
    (_hN : 1 ≤ N)
    {Ω₀ : Set (K × (Fin d → ℂ))} (hΩ₀ : IsCompact Ω₀)
    [CompactSpace Ω₀]
    (hfib : ∀ p : K, ({z : Fin d → ℂ | (p, z) ∈ Ω₀}).encard ≤ (N : ℕ∞)) :
    ∃ (B : Fin N → Set Ω₀) (lift : Fin N → C(Ω₀, ℂ) → K → ℂ),
      (∀ j, MeasurableSet (B j)) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (⋃ j, B j) = Set.univ ∧
      (∀ j (h : C(Ω₀, ℂ)), Measurable (lift j h)) ∧
      (∀ j (h : C(Ω₀, ℂ)) (p : K), ‖lift j h p‖ ≤ ‖h‖) ∧
      (∀ j (h : C(Ω₀, ℂ)) (u : Ω₀), u ∈ B j → lift j h u.1.1 = h u) ∧
      (∀ j (h₁ h₂ : C(Ω₀, ℂ)) (p : K), lift j (h₁ + h₂) p = lift j h₁ p + lift j h₂ p) ∧
      (∀ j (c : ℂ) (h : C(Ω₀, ℂ)) (p : K), lift j (c • h) p = c * lift j h p) ∧
      (∀ j (F : C(K, ℂ)) (h : C(Ω₀, ℂ)) (p : K),
        lift j (⟨fun u => F u.1.1,
          F.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩ *
          h) p = F p * lift j h p) := by
  let BoxCode := Fin d → ℚ × ℚ × ℚ × ℚ
  let BoxTuple (r : ℕ) :=
    {q : Fin r → BoxCode //
      Pairwise (fun i j => Disjoint (closedRatBox (q i)) (closedRatBox (q j)))}
  have hcnt : ∀ r : ℕ, Countable (BoxTuple r) := fun _ => inferInstance
  let projBox (c : BoxCode) : Set K :=
    Prod.fst '' (Ω₀ ∩ Set.univ ×ˢ closedRatBox c)
  have hproj_closed : ∀ c : BoxCode, IsClosed (projBox c) := fun c =>
    ((hΩ₀.inter_right (isClosed_univ.prod (isClosed_closedRatBox c))).image continuous_fst).isClosed
  let cell (r : ℕ) (t : BoxTuple r) : Set K := ⋂ j : Fin r, projBox (t.1 j)
  have hcell_meas : ∀ r (t : BoxTuple r), MeasurableSet (cell r t) := fun r t =>
    (isClosed_iInter fun j => hproj_closed (t.1 j)).measurableSet
  let geSet (r : ℕ) : Set K := ⋃ t : BoxTuple r, cell r t
  have hge_meas : ∀ r, MeasurableSet (geSet r) := fun r =>
    MeasurableSet.iUnion fun t => hcell_meas r t
  have hmem_ge : ∀ (r : ℕ) (p : K),
      p ∈ geSet r ↔ (r : ℕ∞) ≤ ({z : Fin d → ℂ | (p, z) ∈ Ω₀}).encard := by
    intro r p; constructor
    · rintro ⟨_, ⟨t, rfl⟩, hp⟩
      have hex : ∀ j : Fin r, ∃ z ∈ closedRatBox (t.1 j), (p, z) ∈ Ω₀ := fun j => by
        obtain ⟨⟨p', z⟩, ⟨hzΩ, _, hzb⟩, hp'⟩ := Set.mem_iInter.mp hp j
        subst hp'; exact ⟨z, hzb, hzΩ⟩
      choose z hzb hzΩ using hex
      have hinj : Function.Injective z := fun i j hij => by
        by_contra hne
        exact Set.disjoint_left.mp (t.2 hne) (hzb i) (hij ▸ hzb j)
      have hsub : Set.range z ⊆ {w | (p, w) ∈ Ω₀} := by rintro _ ⟨j, rfl⟩; exact hzΩ j
      calc (r : ℕ∞) = (Set.range z).encard := by
            rw [← Set.image_univ, hinj.encard_image Set.univ]; simp
        _ ≤ ({w | (p, w) ∈ Ω₀}).encard := Set.encard_le_encard hsub
    · intro hle
      obtain ⟨s, hs, hsc⟩ := Set.exists_subset_encard_eq (s := {w : Fin d → ℂ | (p, w) ∈ Ω₀})
        (by exact_mod_cast hle : (r : ℕ∞) ≤ _)
      have hfin : s.Finite := Set.finite_of_encard_eq_coe hsc
      have hcard : hfin.toFinset.card = r := by
        have : (hfin.toFinset.card : ℕ∞) = (r : ℕ∞) := by
          rw [← hsc, ← hfin.encard_eq_coe_toFinset_card]
        exact_mod_cast this
      let e : Fin r ≃ hfin.toFinset :=
        (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
      let z : Fin r → Fin d → ℂ := fun j => (e j).1
      have hinj : Function.Injective z := fun i j hij => e.injective (Subtype.ext hij)
      obtain ⟨q, hqz, hqd⟩ := exists_disjoint_closedRatBox hinj
      refine Set.mem_iUnion.mpr ⟨⟨q, hqd⟩, Set.mem_iInter.mpr fun j => ?_⟩
      refine ⟨(p, z j), ⟨hs ((hfin.mem_toFinset).mp (e j).2), trivial, hqz j⟩, rfl⟩
  have henc : ∀ r : ℕ, ∃ enc : BoxTuple r → ℕ, Function.Injective enc := fun r =>
    exists_injective_nat (BoxTuple r)
  choose enc henc_inj using henc
  let strat (r : ℕ) (t : BoxTuple r) : Set K :=
    (cell r t \ geSet (r + 1)) \ ⋃ (t' : BoxTuple r) (_ : enc r t' < enc r t), cell r t'
  have hstrat_meas : ∀ r (t : BoxTuple r), MeasurableSet (strat r t) := fun r t =>
    ((hcell_meas r t).diff (hge_meas (r + 1))).diff
      (MeasurableSet.iUnion fun t' => MeasurableSet.iUnion fun _ => hcell_meas r t')
  have hstrat_disj : ∀ {r₁ r₂ : ℕ} {t₁ : BoxTuple r₁} {t₂ : BoxTuple r₂} {p : K},
      p ∈ strat r₁ t₁ → p ∈ strat r₂ t₂ → r₁ = r₂ ∧ HEq t₁ t₂ := by
    intro r₁ r₂ t₁ t₂ p hp₁ hp₂
    have hcard₁ : ({z | (p, z) ∈ Ω₀}).encard = (r₁ : ℕ∞) := by
      have hge : (r₁ : ℕ∞) ≤ _ := (hmem_ge r₁ p).mp ⟨_, ⟨t₁, rfl⟩, hp₁.1.1⟩
      have hlt : ¬ ((r₁ + 1 : ℕ) : ℕ∞) ≤ _ := fun h => hp₁.1.2 ((hmem_ge (r₁ + 1) p).mpr h)
      exact le_antisymm (ENat.lt_natCast_add_one_iff.mp (lt_of_not_ge hlt)) hge
    have hcard₂ : ({z | (p, z) ∈ Ω₀}).encard = (r₂ : ℕ∞) := by
      have hge : (r₂ : ℕ∞) ≤ _ := (hmem_ge r₂ p).mp ⟨_, ⟨t₂, rfl⟩, hp₂.1.1⟩
      have hlt : ¬ ((r₂ + 1 : ℕ) : ℕ∞) ≤ _ := fun h => hp₂.1.2 ((hmem_ge (r₂ + 1) p).mpr h)
      exact le_antisymm (ENat.lt_natCast_add_one_iff.mp (lt_of_not_ge hlt)) hge
    have hr : r₁ = r₂ := by exact_mod_cast hcard₁.symm.trans hcard₂
    subst hr
    refine ⟨rfl, heq_of_eq ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne ((henc_inj r₁).ne hne) with hlt | hgt
    · exact hp₂.2 (Set.mem_iUnion₂.mpr ⟨t₁, hlt, hp₁.1.1⟩)
    · exact hp₁.2 (Set.mem_iUnion₂.mpr ⟨t₂, hgt, hp₂.1.1⟩)
  have hstrat_exhaust : ∀ {r : ℕ} {t : BoxTuple r} {p : K}, p ∈ strat r t →
      (∀ j : Fin r, ∃! z : Fin d → ℂ, z ∈ closedRatBox (t.1 j) ∧ (p, z) ∈ Ω₀) ∧
      (∀ z : Fin d → ℂ, (p, z) ∈ Ω₀ → ∃ j : Fin r, z ∈ closedRatBox (t.1 j)) := by
    intro r t p hp
    have hex : ∀ j : Fin r, ∃ z, z ∈ closedRatBox (t.1 j) ∧ (p, z) ∈ Ω₀ := fun j => by
      obtain ⟨⟨p', z⟩, ⟨hzΩ, _, hzb⟩, hp'⟩ := Set.mem_iInter.mp hp.1.1 j
      subst hp'; exact ⟨z, hzb, hzΩ⟩
    choose z hzb hzΩ using hex
    have hinj : Function.Injective z := fun i j hij => by
      by_contra hne
      exact Set.disjoint_left.mp (t.2 hne) (hzb i) (hij ▸ hzb j)
    have hnot_extra : ∀ w : Fin d → ℂ, (p, w) ∈ Ω₀ → w ∈ Set.range z := by
      intro w hw; by_contra hnw
      let s : Set (Fin d → ℂ) := insert w (Set.range z)
      have hsub : s ⊆ {v | (p, v) ∈ Ω₀} := by
        rintro v (rfl | ⟨j, rfl⟩); exacts [hw, hzΩ j]
      have hsc : s.encard = ((r + 1 : ℕ) : ℕ∞) := by
        rw [Set.encard_insert_of_notMem hnw, ← Set.image_univ,
          hinj.encard_image Set.univ]; simp
      exact hp.1.2 ((hmem_ge (r + 1) p).mpr (hsc ▸ Set.encard_le_encard hsub))
    refine ⟨fun j => ⟨z j, ⟨hzb j, hzΩ j⟩, fun w ⟨hwb, hwΩ⟩ => ?_⟩,
      fun w hwΩ => by obtain ⟨j, rfl⟩ := hnot_extra w hwΩ; exact ⟨j, hzb j⟩⟩
    obtain ⟨i, rfl⟩ := hnot_extra w hwΩ
    by_cases hij : i = j
    · rw [hij]
    · exact absurd hwb (Set.disjoint_left.mp (t.2 hij) (hzb i))
  let sec (r : ℕ) (t : BoxTuple r) (j : Fin r) (p : strat r t) : Ω₀ :=
    ⟨(p.1, (hstrat_exhaust p.2).1 j |>.choose),
      ((hstrat_exhaust p.2).1 j |>.choose_spec.1).2⟩
  have hsec_cont : ∀ r (t : BoxTuple r) (j : Fin r), Continuous (sec r t j) := by
    intro r t j
    rw [continuous_iff_isClosed]
    intro C hC
    let F : Set Ω₀ := {u : Ω₀ | u.1.2 ∈ closedRatBox (t.1 j)}
    have hFc : IsClosed F :=
      (isClosed_closedRatBox (t.1 j)).preimage (continuous_snd.comp continuous_subtype_val)
    let P : Set K := Prod.fst '' (Subtype.val '' (C ∩ F))
    have hPc : IsClosed P :=
      (((hC.inter hFc).isCompact.image continuous_subtype_val).image continuous_fst).isClosed
    have hpre : sec r t j ⁻¹' C = (Subtype.val : strat r t → K) ⁻¹' P := by
      ext p; constructor
      · intro hp
        exact ⟨(sec r t j p).1, ⟨sec r t j p, ⟨hp, ((hstrat_exhaust p.2).1 j).choose_spec.1.1⟩,
          rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, ⟨huC, huF⟩, rfl⟩, hup⟩
        have heq : u = sec r t j p := by
          apply Subtype.ext; apply Prod.ext
          · exact hup
          · exact ((hstrat_exhaust p.2).1 j).choose_spec.2 u.1.2 ⟨huF, hup ▸ u.2⟩
        change sec r t j p ∈ C; rwa [← heq]
    rw [hpre]; exact hPc.preimage continuous_subtype_val
  have hcover : ∀ u : Ω₀, ∃ (r : Fin N) (t : BoxTuple (r.1 + 1)), u.1.1 ∈ strat (r.1 + 1) t := by
    intro u
    let fib : Set (Fin d → ℂ) := {z | (u.1.1, z) ∈ Ω₀}
    have hle : fib.encard ≤ (N : ℕ∞) := hfib u.1.1
    have hpos : (1 : ℕ∞) ≤ fib.encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨u.1.2, u.2⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, fib.encard = (m : ℕ∞) :=
      let ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top N)).ne
      ⟨m, hm.symm⟩
    have hm1 : 1 ≤ m := by exact_mod_cast hm.symm ▸ hpos
    have hmN : m ≤ N := by exact_mod_cast hm.symm ▸ hle
    have hge_m : u.1.1 ∈ geSet m := (hmem_ge m u.1.1).mpr (by rw [hm])
    have hnge : u.1.1 ∉ geSet (m + 1) := fun h => by
      have : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hm ▸ (hmem_ge (m + 1) u.1.1).mp h
      exact absurd (by exact_mod_cast this : m + 1 ≤ m) (by omega)
    let Pnat : ℕ → Prop := fun k => ∃ t : BoxTuple m, enc m t = k ∧ u.1.1 ∈ cell m t
    have hexk : ∃ k, Pnat k := by
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hge_m
      exact ⟨enc m t, t, rfl, ht⟩
    classical
    obtain ⟨t₀, ht₀k, ht₀c⟩ := Nat.find_spec hexk
    have hmin : u.1.1 ∉ ⋃ (t' : BoxTuple m) (_ : enc m t' < enc m t₀), cell m t' := by
      intro h
      obtain ⟨t', hlt, ht'c⟩ := Set.mem_iUnion₂.mp h
      rw [ht₀k] at hlt
      exact Nat.find_min hexk hlt ⟨t', rfl, ht'c⟩
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    have hmr : (m - 1) + 1 = m := by omega
    rw [hmr]; exact ⟨t₀, ⟨ht₀c, hnge⟩, hmin⟩
  let Idx (j : Fin N) := Σ (r : {r : Fin N // j.1 < r.1 + 1}), BoxTuple (r.1.1 + 1)
  have hcnt_idx : ∀ j : Fin N, Countable (Idx j) := fun j =>
    Function.Injective.countable (f := fun α : Idx j => Nat.pair α.1.1.1 (enc _ α.2))
      fun ⟨⟨r₁, _⟩, t₁⟩ ⟨⟨r₂, _⟩, t₂⟩ h => by
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
        have hr : r₁ = r₂ := Fin.ext h1
        subst hr; cases henc_inj _ h2; rfl
  let piece (j : Fin N) (α : Idx j) : Set K := strat (α.1.1.1 + 1) α.2
  have hpiece_disj : ∀ (j : Fin N) {α β : Idx j} {p : K},
      p ∈ piece j α → p ∈ piece j β → α = β := by
    intro j ⟨⟨r₁, hr₁⟩, t₁⟩ ⟨⟨r₂, hr₂⟩, t₂⟩ p hp₁ hp₂
    obtain ⟨hr, ht⟩ := hstrat_disj hp₁ hp₂
    have hreq : r₁ = r₂ := Fin.ext (Nat.succ.inj hr)
    subst hreq; cases eq_of_heq ht; rfl
  let B (j : Fin N) : Set Ω₀ :=
    ⋃ α : Idx j, {u : Ω₀ | u.1.1 ∈ piece j α ∧ u.1.2 ∈ closedRatBox (α.2.1 ⟨j.1, α.1.2⟩)}
  have hBm : ∀ j, MeasurableSet (B j) := fun j =>
    @MeasurableSet.iUnion _ _ _ (hcnt_idx j) _ fun α =>
      ((hstrat_meas _ α.2).preimage (continuous_fst.comp continuous_subtype_val).measurable).inter
        ((isClosed_closedRatBox _).preimage
          (continuous_snd.comp continuous_subtype_val)).measurableSet
  have hBdisj : Pairwise (fun i j => Disjoint (B i) (B j)) := fun i j hij =>
    Set.disjoint_left.mpr fun u hui huj => by
      obtain ⟨_, ⟨α, rfl⟩, huα₁, huα₂⟩ := hui
      obtain ⟨_, ⟨β, rfl⟩, huβ₁, huβ₂⟩ := huj
      obtain ⟨hr, ht⟩ := hstrat_disj huα₁ huβ₁
      have hreq : α.1.1 = β.1.1 := Fin.ext (Nat.succ.inj hr)
      rcases α with ⟨⟨r, hi⟩, t₁⟩; rcases β with ⟨⟨r', hj⟩, t₂⟩
      dsimp at hreq ht huα₂ huβ₂
      subst hreq; cases eq_of_heq ht
      have hne : (⟨i.1, hi⟩ : Fin (r.1 + 1)) ≠ ⟨j.1, hj⟩ := fun h =>
        hij (Fin.ext (Fin.mk.inj h))
      exact Set.disjoint_left.mp (t₁.2 hne) huα₂ huβ₂
  have hBcov : (⋃ j, B j) = Set.univ := Set.eq_univ_of_forall fun u => by
    obtain ⟨r, t, hur⟩ := hcover u
    obtain ⟨j, hjb⟩ := (hstrat_exhaust hur).2 u.1.2 u.2
    have hjN : j.1 < N := lt_of_lt_of_le j.2 r.2
    exact Set.mem_iUnion.mpr ⟨⟨j.1, hjN⟩, Set.mem_iUnion.mpr
      ⟨⟨⟨r, j.2⟩, t⟩, hur, hjb⟩⟩
  classical
  let lift (j : Fin N) (h : C(Ω₀, ℂ)) (p : K) : ℂ :=
    if hex : ∃ α : Idx j, p ∈ piece j α then
      h (sec (hex.choose.1.1.1 + 1) hex.choose.2 ⟨j.1, hex.choose.1.2⟩ ⟨p, hex.choose_spec⟩)
    else 0
  have hlift_on : ∀ j (h : C(Ω₀, ℂ)) (α : Idx j) (p : K) (hp : p ∈ piece j α),
      lift j h p = h (sec (α.1.1.1 + 1) α.2 ⟨j.1, α.1.2⟩ ⟨p, hp⟩) := by
    intro j h α p hp
    have hex : ∃ β : Idx j, p ∈ piece j β := ⟨α, hp⟩
    have heq : hex.choose = α := hpiece_disj j hex.choose_spec hp
    dsimp only [lift]; rw [dif_pos hex]
    have hsec_eq : sec (hex.choose.1.1.1 + 1) hex.choose.2 ⟨j.1, hex.choose.1.2⟩
        ⟨p, hex.choose_spec⟩ = sec (α.1.1.1 + 1) α.2 ⟨j.1, α.1.2⟩ ⟨p, hp⟩ := by
      cases heq; rfl
    exact congrArg h hsec_eq
  have hlift_meas : ∀ j (h : C(Ω₀, ℂ)), Measurable (lift j h) := by
    intro j h U hU
    let rest : Set K := (⋃ α : Idx j, piece j α)ᶜ
    have hrest_m : MeasurableSet rest :=
      (@MeasurableSet.iUnion _ _ _ (hcnt_idx j) _ fun α => hstrat_meas _ α.2).compl
    let fn (α : Idx j) (q : piece j α) : ℂ := h (sec (α.1.1.1 + 1) α.2 ⟨j.1, α.1.2⟩ q)
    have hpre : lift j h ⁻¹' U =
        (⋃ α : Idx j, Subtype.val '' (fn α ⁻¹' U)) ∪ (if (0 : ℂ) ∈ U then rest else ∅) := by
      ext p; constructor
      · intro hp
        by_cases hex : ∃ α : Idx j, p ∈ piece j α
        · obtain ⟨α, hpα⟩ := hex
          left; refine Set.mem_iUnion.mpr ⟨α, ⟨p, hpα⟩, ?_, rfl⟩
          change h (sec _ α.2 _ ⟨p, hpα⟩) ∈ U
          rwa [← hlift_on j h α p hpα]
        · right
          have h0 : (0 : ℂ) ∈ U := (dif_neg hex : lift j h p = 0) ▸ hp
          rw [if_pos h0]
          exact fun hmem => hex (Set.mem_iUnion.mp hmem)
      · rintro (hmem | hmem)
        · obtain ⟨_, ⟨α, rfl⟩, ⟨q, hqU, rfl⟩⟩ := hmem
          change lift j h q.1 ∈ U
          rwa [hlift_on j h α q.1 q.2]
        · split_ifs at hmem with h0
          · have hnex : ¬ ∃ α : Idx j, p ∈ piece j α := fun ⟨α, hpα⟩ =>
              hmem (Set.mem_iUnion.mpr ⟨α, hpα⟩)
            have heq : lift j h p = 0 := dif_neg hnex
            change lift j h p ∈ U; rwa [heq]
          · exact False.elim hmem
    rw [hpre]
    refine (@MeasurableSet.iUnion _ _ _ (hcnt_idx j) _ fun α => ?_).union (by
      split_ifs; exacts [hrest_m, MeasurableSet.empty])
    have hfm : Measurable (fn α) := (h.continuous.comp (hsec_cont _ α.2 _)).measurable
    exact (MeasurableEmbedding.subtype_coe (hstrat_meas _ α.2)).measurableSet_image.mpr (hfm hU)
  refine ⟨B, lift, hBm, hBdisj, hBcov, hlift_meas, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h p; dsimp only [lift]; split_ifs
    · exact h.norm_coe_le_norm _
    · exact norm_zero.le.trans (norm_nonneg h)
  · intro j h u hu
    obtain ⟨_, ⟨α, rfl⟩, huα₁, huα₂⟩ := hu
    rw [hlift_on j h α u.1.1 huα₁]
    congr 1; apply Subtype.ext
    exact Prod.ext rfl
      (((hstrat_exhaust huα₁).1 ⟨j.1, α.1.2⟩).choose_spec.2 u.1.2 ⟨huα₂, u.2⟩).symm
  · intro j h₁ h₂ p; dsimp only [lift]; split_ifs <;> simp
  · intro j c h p; dsimp only [lift]; split_ifs <;> simp
  · intro j F h p; dsimp only [lift]; split_ifs
    · rfl
    · simp

private noncomputable def c0ExtendOnePoint {S : Type u} [TopologicalSpace S] [T2Space S]
    (f : C₀(S, ℂ)) : C(OnePoint S, ℂ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0
    (@coclosedCompact_eq_cocompact S _ _ ▸ zero_at_infty f)

private lemma c0ExtendOnePoint_apply {S : Type u} [TopologicalSpace S] [T2Space S]
    (f : C₀(S, ℂ)) (p : OnePoint S) : c0ExtendOnePoint f p = onePointEval f p := by
  cases p <;> rfl

private noncomputable def onePointSubInfty {S : Type u} [TopologicalSpace S] [T2Space S]
    (F : C(OnePoint S, ℂ)) : C₀(S, ℂ) :=
  ⟨⟨fun s => F s - F OnePoint.infty,
    (F.continuous.comp OnePoint.continuous_coe).sub continuous_const⟩, by
    rw [← @coclosedCompact_eq_cocompact S _ _]
    have h0 : Tendsto (fun s : S => F s) (coclosedCompact S) (𝓝 (F OnePoint.infty)) :=
      (F.continuous.tendsto OnePoint.infty).comp OnePoint.tendsto_coe_infty
    have h1 := h0.sub (tendsto_const_nhds (x := F OnePoint.infty))
    rwa [sub_self] at h1⟩

private lemma norm_onePointSubInfty_le {S : Type u} [TopologicalSpace S] [T2Space S]
    (F : C(OnePoint S, ℂ)) : ‖onePointSubInfty F‖ ≤ 2 * ‖F‖ := by
  change ‖(onePointSubInfty F).toBCF‖ ≤ 2 * ‖F‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun s => ?_
  change ‖F s - F OnePoint.infty‖ ≤ 2 * ‖F‖
  exact (norm_sub_le _ _).trans
    (by linarith [F.norm_coe_le_norm s, F.norm_coe_le_norm OnePoint.infty])

private lemma onePoint_dual_extension_bounded {S X Y : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {actX : X → C₀(S, ℂ) → X}
    {actY : Y → C₀(S, ℂ) → Y} (hY : IsBoundedRightBanachModule actY) {K_Y : ℝ} (hKY : 0 ≤ K_Y)
    (hYnorm : ∀ y a, ‖actY y a‖ ≤ K_Y * ‖y‖ * ‖a‖) {ξ : X →L[ℂ] Y}
    (hξ : IsRightModuleMorphism actX actY ξ) (hiso : Isometry ξ)
    (τ : X →L[ℂ] StrongDual ℂ C(OnePoint S, ℂ))
    (hτ : IsRightModuleMorphism actX
      (dualAct (c0Pullback_isLeftBanachModule (S := S) (ContinuousMap.id (OnePoint S)))) τ) :
    (∃ τ' : Y →L[ℂ] StrongDual ℂ C(OnePoint S, ℂ),
      IsRightModuleMorphism actY
        (dualAct (c0Pullback_isLeftBanachModule (S := S) (ContinuousMap.id (OnePoint S)))) τ' ∧
      τ'.comp ξ = τ ∧ ‖τ'‖ ≤ (2 * K_Y + 1) * ‖τ‖) ∧
    (∀ {K₀ : Set S}, IsCompact K₀ →
      (∀ (x : X) (F : C(OnePoint S, ℂ)), (∀ s ∈ K₀, F s = 0) → τ x F = 0) →
      ∃ τ' : Y →L[ℂ] StrongDual ℂ C(OnePoint S, ℂ),
        IsRightModuleMorphism actY
          (dualAct (c0Pullback_isLeftBanachModule (S := S) (ContinuousMap.id (OnePoint S)))) τ' ∧
        τ'.comp ξ = τ ∧ ‖τ'‖ ≤ K_Y * ‖τ‖) := by
  let oneF : C(OnePoint S, ℂ) := 1
  let ℓ : StrongDual ℂ X :=
    LinearMap.mkContinuous
      { toFun := fun x => τ x oneF
        map_add' := fun x₁ x₂ => by simp
        map_smul' := fun c x => by simp }
      ‖τ‖ fun x => ((τ x).le_opNorm oneF).trans (by
        have h1 : ‖oneF‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => by simp [oneF]
        nlinarith [τ.le_opNorm x, norm_nonneg (τ x)])
  obtain ⟨ℓ', hℓ'c, hℓ'n⟩ := exists_dual_extension_of_isometry hiso ℓ
  have hℓ'_le : ‖ℓ'‖ ≤ ‖τ‖ := hℓ'n.le.trans (LinearMap.mkContinuous_norm_le _ (norm_nonneg τ) _)
  have hℓ'_ξ : ∀ x : X, ℓ' (ξ x) = τ x oneF := fun x =>
    DFunLike.congr_fun hℓ'c x
  have hτ_a : ∀ (x : X) (a : C₀(S, ℂ)), τ x (c0ExtendOnePoint a) = ℓ (actX x a) := fun x a => by
    have h := DFunLike.congr_fun (hτ x a) oneF
    change τ (actX x a) oneF = τ x (c0ExtendOnePoint a * oneF) at h
    rw [mul_one] at h; exact h.symm
  constructor
  · let τ' : Y →L[ℂ] StrongDual ℂ C(OnePoint S, ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun y =>
            LinearMap.mkContinuous
              { toFun := fun F => ℓ' (actY y (onePointSubInfty F)) + F OnePoint.infty * ℓ' y
                map_add' := fun F₁ F₂ => by
                  have hsub : onePointSubInfty (F₁ + F₂) =
                      onePointSubInfty F₁ + onePointSubInfty F₂ := by
                    ext s; simp [onePointSubInfty]; ring
                  rw [hsub, hY.2.1, map_add]; dsimp; ring
                map_smul' := fun c F => by
                  have hsub : onePointSubInfty (c • F) = c • onePointSubInfty F := by
                    ext s; simp [onePointSubInfty]; ring
                  rw [hsub, hY.2.2.2.1, map_smul]; dsimp; ring }
              ((2 * K_Y + 1) * ‖τ‖ * ‖y‖) fun F => by
                calc ‖ℓ' (actY y (onePointSubInfty F)) + F OnePoint.infty * ℓ' y‖
                    ≤ ‖ℓ' (actY y (onePointSubInfty F))‖ + ‖F OnePoint.infty‖ * ‖ℓ' y‖ := by
                      rw [← norm_mul]; exact norm_add_le _ _
                  _ ≤ ‖τ‖ * (K_Y * ‖y‖ * (2 * ‖F‖)) + ‖F‖ * (‖τ‖ * ‖y‖) := by
                      refine add_le_add ?_ (mul_le_mul (F.norm_coe_le_norm OnePoint.infty)
                        ((ℓ'.le_opNorm y).trans (mul_le_mul_of_nonneg_right hℓ'_le (norm_nonneg y)))
                        (norm_nonneg _) (norm_nonneg F))
                      exact (ℓ'.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hℓ'_le
                        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
                          ((hYnorm y _).trans (mul_le_mul_of_nonneg_left
                            (norm_onePointSubInfty_le F) (by positivity))) (norm_nonneg τ)))
                  _ = (2 * K_Y + 1) * ‖τ‖ * ‖y‖ * ‖F‖ := by ring
          map_add' := fun y₁ y₂ => by
            ext F
            change ℓ' (actY (y₁ + y₂) _) + F OnePoint.infty * ℓ' (y₁ + y₂) =
              (ℓ' (actY y₁ _) + F OnePoint.infty * ℓ' y₁) +
              (ℓ' (actY y₂ _) + F OnePoint.infty * ℓ' y₂)
            rw [hY.1, map_add, map_add]; ring
          map_smul' := fun c y => by
            ext F
            change ℓ' (actY (c • y) _) + F OnePoint.infty * ℓ' (c • y) =
              c * (ℓ' (actY y _) + F OnePoint.infty * ℓ' y)
            rw [hY.2.2.1, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring }
        ((2 * K_Y + 1) * ‖τ‖) fun y =>
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F => by
            calc ‖ℓ' (actY y (onePointSubInfty F)) + F OnePoint.infty * ℓ' y‖
                ≤ ‖ℓ' (actY y (onePointSubInfty F))‖ + ‖F OnePoint.infty‖ * ‖ℓ' y‖ := by
                  rw [← norm_mul]; exact norm_add_le _ _
              _ ≤ ‖τ‖ * (K_Y * ‖y‖ * (2 * ‖F‖)) + ‖F‖ * (‖τ‖ * ‖y‖) := by
                  refine add_le_add ?_ (mul_le_mul (F.norm_coe_le_norm OnePoint.infty)
                    ((ℓ'.le_opNorm y).trans (mul_le_mul_of_nonneg_right hℓ'_le (norm_nonneg y)))
                    (norm_nonneg _) (norm_nonneg F))
                  exact (ℓ'.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hℓ'_le
                    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
                      ((hYnorm y _).trans (mul_le_mul_of_nonneg_left
                        (norm_onePointSubInfty_le F) (by positivity))) (norm_nonneg τ)))
              _ = (2 * K_Y + 1) * ‖τ‖ * ‖y‖ * ‖F‖ := by ring
    refine ⟨τ', ?_, ?_, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
    · intro y a; ext F
      let aF : C(OnePoint S, ℂ) := c0ExtendOnePoint a * F
      change ℓ' (actY (actY y a) (onePointSubInfty F)) + F OnePoint.infty * ℓ' (actY y a) =
        ℓ' (actY y (onePointSubInfty aF)) + aF OnePoint.infty * ℓ' y
      have haF_none : aF OnePoint.infty = 0 := by
        change c0ExtendOnePoint a OnePoint.infty * F OnePoint.infty = 0
        rw [c0ExtendOnePoint_apply]; simp [onePointEval]
      have haF_sub : onePointSubInfty aF = a * onePointSubInfty F + F OnePoint.infty • a := by
        ext s; change aF s - aF OnePoint.infty =
          a s * (F s - F OnePoint.infty) + F OnePoint.infty * a s
        rw [haF_none]; change a s * F s - 0 = _; ring
      rw [haF_none, zero_mul, add_zero, haF_sub, hY.2.1, hY.2.2.2.2.1, hY.2.2.2.1, map_add,
        map_smul, smul_eq_mul]
    · ext x F
      change ℓ' (actY (ξ x) (onePointSubInfty F)) + F OnePoint.infty * ℓ' (ξ x) = τ x F
      rw [← hξ x _, hℓ'_ξ, hℓ'_ξ]
      have hF_eq : F = c0ExtendOnePoint (onePointSubInfty F) + F OnePoint.infty • oneF := by
        ext p
        change F p = c0ExtendOnePoint (onePointSubInfty F) p + F OnePoint.infty * 1
        rw [c0ExtendOnePoint_apply, mul_one]
        cases p with
        | infty => simp [onePointEval]
        | coe s => change F s = (F s - F OnePoint.infty) + F OnePoint.infty; ring
      have h1 := hτ_a x (onePointSubInfty F)
      change τ x (c0ExtendOnePoint (onePointSubInfty F)) =
        τ (actX x (onePointSubInfty F)) oneF at h1
      conv_rhs => rw [hF_eq]
      rw [map_add, map_smul, smul_eq_mul, h1]
  · intro K₀ hK₀ hsupp
    obtain ⟨e, he1, _, hec, heIcc⟩ :=
      exists_continuous_one_zero_of_isCompact hK₀ isClosed_empty (disjoint_empty K₀)
    let cutF (F : C(OnePoint S, ℂ)) : C₀(S, ℂ) :=
      ⟨⟨fun s => (e s : ℂ) * F s,
        (Complex.continuous_ofReal.comp e.continuous).mul
          (F.continuous.comp OnePoint.continuous_coe)⟩, by
        have hcs : HasCompactSupport (fun s => (e s : ℂ) * F s) :=
          hec.mono fun s hs h0 => hs (by simp [h0])
        exact tendsto_nhds.mpr fun U _ h0U =>
          Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨_, hcs, Set.Subset.rfl⟩) fun s hs => by
            have h0 : (e s : ℂ) * F s = 0 :=
              notMem_support.mp fun h => hs (subset_tsupport _ h)
            change (e s : ℂ) * F s ∈ U; rwa [h0]⟩
    have hcut_norm : ∀ F : C(OnePoint S, ℂ), ‖cutF F‖ ≤ ‖F‖ := fun F =>
      (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun s => by
        change ‖(e s : ℂ) * F s‖ ≤ ‖F‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heIcc s).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (heIcc s).2).trans
          (F.norm_coe_le_norm s)
    let τ' : Y →L[ℂ] StrongDual ℂ C(OnePoint S, ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun y =>
            LinearMap.mkContinuous
              { toFun := fun F => ℓ' (actY y (cutF F))
                map_add' := fun F₁ F₂ => by
                  have : cutF (F₁ + F₂) = cutF F₁ + cutF F₂ := by
                    ext s; dsimp [cutF]; ring
                  rw [this, hY.2.1, map_add]
                map_smul' := fun c F => by
                  have : cutF (c • F) = c • cutF F := by
                    ext s; dsimp [cutF]; ring
                  rw [this, hY.2.2.2.1, map_smul]; rfl }
              (K_Y * ‖τ‖ * ‖y‖) fun F =>
                (ℓ'.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hℓ'_le (norm_nonneg _)).trans
                  (by
                    have := (hYnorm y (cutF F)).trans
                      (mul_le_mul_of_nonneg_left (hcut_norm F) (by positivity))
                    have := mul_le_mul_of_nonneg_left this (norm_nonneg τ)
                    linarith))
          map_add' := fun y₁ y₂ => by
            ext F; change ℓ' (actY (y₁ + y₂) (cutF F)) = _; rw [hY.1, map_add]; rfl
          map_smul' := fun c y => by
            ext F; change ℓ' (actY (c • y) (cutF F)) = _; rw [hY.2.2.1, map_smul]; rfl }
        (K_Y * ‖τ‖) fun y =>
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F =>
            (ℓ'.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hℓ'_le (norm_nonneg _)).trans (by
              have h1 := (hYnorm y (cutF F)).trans
                (mul_le_mul_of_nonneg_left (hcut_norm F) (by positivity))
              have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg τ)
              linarith))
    refine ⟨τ', ?_, ?_, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
    · intro y a; ext F
      change ℓ' (actY (actY y a) (cutF F)) = ℓ' (actY y (cutF (c0ExtendOnePoint a * F)))
      have : cutF (c0ExtendOnePoint a * F) = a * cutF F := by
        ext s; change (e s : ℂ) * (a s * F s) = a s * ((e s : ℂ) * F s); ring
      rw [this, hY.2.2.2.2.1]
    · ext x F
      change ℓ' (actY (ξ x) (cutF F)) = τ x F
      rw [← hξ x (cutF F), hℓ'_ξ]
      have h1 := hτ_a x (cutF F)
      change τ x (c0ExtendOnePoint (cutF F)) = τ (actX x (cutF F)) oneF at h1
      rw [← h1]
      have hvan : τ x (c0ExtendOnePoint (cutF F) - F) = 0 :=
        hsupp x _ fun s hs => by
          change (e s : ℂ) * F s - F s = 0
          have hes : e s = 1 := he1 hs
          rw [hes, Complex.ofReal_one, one_mul, sub_self]
      rwa [map_sub, sub_eq_zero] at hvan

private lemma balancingSubmodule_rep {A Y F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {actY : Y → A → Y} (hYsmul : ∀ (c : ℂ) y a, actY (c • y) a = c • actY y a)
    {actF : A → F → F} {b : TensorProduct ℂ Y F} (hb : b ∈ balancingSubmodule actY actF) :
    ∃ (m : ℕ) (z : Fin m → Y) (a : Fin m → A) (w : Fin m → F),
      b = ∑ l : Fin m, (TensorProduct.tmul ℂ (actY (z l) (a l)) (w l) -
        TensorProduct.tmul ℂ (z l) (actF (a l) (w l))) := by
  refine Submodule.span_induction ?_ ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩ ?_ ?_ hb
  · rintro _ ⟨z, a, w, rfl⟩
    exact ⟨1, fun _ => z, fun _ => a, fun _ => w, by simp⟩
  · rintro _ _ _ _ ⟨m₁, z₁, a₁, w₁, rfl⟩ ⟨m₂, z₂, a₂, w₂, rfl⟩
    exact ⟨m₁ + m₂, Fin.addCases z₁ z₂, Fin.addCases a₁ a₂, Fin.addCases w₁ w₂, by
      rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]⟩
  · rintro c _ _ ⟨m, z, a, w, rfl⟩
    refine ⟨m, fun l => c • z l, a, w, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_sub, hYsmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']

private lemma c0Pullback_tensor_lower_bound {S Ω X Y : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
    (π : C(Ω, OnePoint S)) {N : ℕ} (hfib : ∀ p : OnePoint S, (π ⁻¹' {p}).encard ≤ (N : ℕ∞))
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {actX : X → C₀(S, ℂ) → X} {actY : Y → C₀(S, ℂ) → Y} (hY : IsBoundedRightBanachModule actY)
    {K_Y : ℝ} (hKY : 0 ≤ K_Y) (hYnorm : ∀ y a, ‖actY y a‖ ≤ K_Y * ‖y‖ * ‖a‖)
    {ξ : X →L[ℂ] Y} (hξ : IsRightModuleMorphism actX actY ξ) (hiso : Isometry ξ)
    (t : TensorProduct ℂ X C(Ω, ℂ)) :
    ∀ M : ℝ, ((OnePoint.infty ∈ Set.range π ∧ M = (2 * K_Y + 1) * (N : ℝ)) ∨
      (OnePoint.infty ∉ Set.range π ∧ M = K_Y * (N : ℝ))) →
    modProjTensorNorm actX (c0PullbackAction π) t ≤
      M * modProjTensorNorm actY (c0PullbackAction π)
        (LinearMap.rTensor C(Ω, ℂ) ξ.toLinearMap t) := by
  classical
  intro M₀ hM₀_cases
  let M : ℝ := if OnePoint.infty ∈ Set.range π then (2 * K_Y + 1) * (N : ℝ) else K_Y * (N : ℝ)
  have hM₀_eq : M₀ = M := by
    rcases hM₀_cases with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact (if_pos h).symm
    · exact (if_neg h).symm
  rw [hM₀_eq]
  have hMnn : 0 ≤ M := by dsimp only [M]; split_ifs <;> positivity
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hemp : IsEmpty Ω := ⟨fun ω => by
      have hle := hfib (π ω)
      have h1 : (1 : ℕ∞) ≤ (π ⁻¹' {π ω}).encard :=
        Set.one_le_encard_iff_nonempty.mpr ⟨ω, rfl⟩
      exact absurd (h1.trans hle) (by simp)⟩
    have hsub : ∀ h : C(Ω, ℂ), h = 0 := fun h => by ext ω; exact hemp.elim ω
    have ht0 : t = 0 := TensorProduct.induction_on t rfl
      (fun x h => by rw [hsub h, TensorProduct.tmul_zero])
      (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
    rw [ht0, modProjTensorNorm_zero]
    exact mul_nonneg hMnn (modProjTensorNorm_nonneg _ _ _)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set r := modProjTensorNorm actY (c0PullbackAction π)
      (LinearMap.rTensor C(Ω, ℂ) ξ.toLinearMap t)
    set δ := ε / (M + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨_, m₁, x, h₁, ht_rep, _⟩ := projRepSet_nonempty X C(Ω, ℂ) t
    obtain ⟨b, hb, m₂, y, h₂, htb_rep, hsum_lt⟩ :=
      exists_modProjRep_lt actY (c0PullbackAction π)
        (LinearMap.rTensor C(Ω, ℂ) ξ.toLinearMap t) hδ
    obtain ⟨m₃, z, a, h₃, hb_rep⟩ := balancingSubmodule_rep hY.2.2.1 hb
    let d : ℕ := (m₁ + m₂) + m₃
    let g : Fin d → C(Ω, ℂ) := Fin.addCases (Fin.addCases h₁ h₂) h₃
    let in₁ (i : Fin m₁) : Fin d := Fin.castAdd m₃ (Fin.castAdd m₂ i)
    let in₂ (k : Fin m₂) : Fin d := Fin.castAdd m₃ (Fin.natAdd m₁ k)
    let in₃ (l : Fin m₃) : Fin d := Fin.natAdd (m₁ + m₂) l
    have hg₁ : ∀ i, g (in₁ i) = h₁ i := fun i => by simp [g, in₁]
    have hg₂ : ∀ k, g (in₂ k) = h₂ k := fun k => by simp [g, in₂]
    have hg₃ : ∀ l, g (in₃ l) = h₃ l := fun l => by simp [g, in₃]
    let _ : MeasurableSpace (OnePoint S) := borel (OnePoint S)
    have _ : BorelSpace (OnePoint S) := ⟨rfl⟩
    let qfun : Ω → OnePoint S × (Fin d → ℂ) := fun ω => (π ω, fun idx => g idx ω)
    have hq_cont : Continuous qfun :=
      π.continuous.prodMk (continuous_pi fun idx => (g idx).continuous)
    let Ω₀ : Set (OnePoint S × (Fin d → ℂ)) := Set.range qfun
    have hΩ₀ : IsCompact Ω₀ := isCompact_range hq_cont
    have _ : CompactSpace Ω₀ := isCompact_iff_compactSpace.mp hΩ₀
    have hfib₀ : ∀ p : OnePoint S, ({w : Fin d → ℂ | (p, w) ∈ Ω₀}).encard ≤ (N : ℕ∞) := fun p => by
      have hsub : {w : Fin d → ℂ | (p, w) ∈ Ω₀} ⊆
          (fun ω idx => g idx ω) '' (π ⁻¹' {p}) := by
        rintro w ⟨ω, hω⟩
        exact ⟨ω, congrArg Prod.fst hω, congrArg Prod.snd hω⟩
      exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans (hfib p))
    let π₀ : C(Ω₀, OnePoint S) :=
      ⟨fun u => u.1.1, continuous_fst.comp continuous_subtype_val⟩
    let q₀ : C(Ω, Ω₀) := ⟨fun ω => ⟨qfun ω, ⟨ω, rfl⟩⟩, hq_cont.subtype_mk _⟩
    have hq₀_surj : Function.Surjective q₀ := fun ⟨_, ω, hω⟩ => ⟨ω, Subtype.ext hω⟩
    let G (idx : Fin d) : C(Ω₀, ℂ) :=
      ⟨fun u => u.1.2 idx, (continuous_apply idx).comp (continuous_snd.comp continuous_subtype_val)⟩
    let qStar : C(Ω₀, ℂ) →ₗ[ℂ] C(Ω, ℂ) :=
      { toFun := fun H => H.comp q₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hqStar_norm : ∀ H : C(Ω₀, ℂ), ‖qStar H‖ = ‖H‖ := fun H => le_antisymm
      ((ContinuousMap.norm_le _ (norm_nonneg H)).mpr fun ω => H.norm_coe_le_norm (q₀ ω))
      ((ContinuousMap.norm_le _ (norm_nonneg (qStar H))).mpr fun u => by
        obtain ⟨ω, rfl⟩ := hq₀_surj u; exact (qStar H).norm_coe_le_norm ω)
    have hqStar_inj : Function.Injective qStar := fun H₁ H₂ h => by
      ext u; obtain ⟨ω, rfl⟩ := hq₀_surj u; exact DFunLike.congr_fun h ω
    have hqStar_mod : ∀ (f : C₀(S, ℂ)) (H : C(Ω₀, ℂ)),
        qStar (c0PullbackAction π₀ f H) = c0PullbackAction π f (qStar H) := fun _ _ => rfl
    obtain ⟨ret, hret⟩ := qStar.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hqStar_inj)
    let t₀ : TensorProduct ℂ X C(Ω₀, ℂ) :=
      ∑ i : Fin m₁, TensorProduct.tmul ℂ (x i) (G (in₁ i))
    have ht₀_map : LinearMap.lTensor X qStar t₀ = t := by
      simp only [t₀, map_sum, LinearMap.lTensor_tmul]
      rw [ht_rep]; refine Finset.sum_congr rfl fun i _ => by
        congr 1; exact (hg₁ i)
    have ht_le_t₀ : modProjTensorNorm actX (c0PullbackAction π) t ≤
        modProjTensorNorm actX (c0PullbackAction π₀) t₀ := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨b', hb', n', x', H', ht₀b, hsum'⟩ :=
        exists_modProjRep_lt actX (c0PullbackAction π₀) t₀ hη
      have hb'_map : LinearMap.lTensor X qStar b' ∈
          balancingSubmodule actX (c0PullbackAction π) := by
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ c h1) hb'
        rintro _ ⟨x₀, a₀, H₀, rfl⟩
        rw [map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hqStar_mod]
        exact Submodule.subset_span ⟨x₀, a₀, qStar H₀, rfl⟩
      have hrep' : t - LinearMap.lTensor X qStar b' =
          ∑ i, TensorProduct.tmul ℂ (x' i) (qStar (H' i)) := by
        rw [← ht₀_map, ← map_sub, ht₀b, map_sum]
        exact Finset.sum_congr rfl fun _ _ => rfl
      have h1 : modProjTensorNorm actX (c0PullbackAction π) t ≤
          ∑ i, ‖x' i‖ * ‖qStar (H' i)‖ :=
        (csInf_le (modProjSet_bddBelow _ _ t) ⟨_, hb'_map, rfl⟩).trans
          (csInf_le (projRepSet_bddBelow _ _ _) ⟨n', x', fun i => qStar (H' i), hrep', rfl⟩)
      simp_rw [hqStar_norm] at h1
      linarith
    let b₀ : TensorProduct ℂ Y C(Ω₀, ℂ) :=
      ∑ l : Fin m₃, (TensorProduct.tmul ℂ (actY (z l) (a l)) (G (in₃ l)) -
        TensorProduct.tmul ℂ (z l) (c0PullbackAction π₀ (a l) (G (in₃ l))))
    have hb₀ : b₀ ∈ balancingSubmodule actY (c0PullbackAction π₀) :=
      Submodule.sum_mem _ fun l _ => Submodule.subset_span ⟨z l, a l, G (in₃ l), rfl⟩
    have hrt₀_eq : LinearMap.rTensor C(Ω₀, ℂ) ξ.toLinearMap t₀ - b₀ =
        ∑ k : Fin m₂, TensorProduct.tmul ℂ (y k) (G (in₂ k)) := by
      have hinjY : Function.Injective (LinearMap.lTensor Y qStar) := fun u₁ u₂ hu => by
        have hcomp : (LinearMap.lTensor Y ret).comp (LinearMap.lTensor Y qStar) =
            LinearMap.id := by rw [← LinearMap.lTensor_comp, hret, LinearMap.lTensor_id]
        simpa using congrArg (LinearMap.lTensor Y ret) hu |> fun h => by
          have h1 := DFunLike.congr_fun hcomp u₁
          have h2 := DFunLike.congr_fun hcomp u₂
          exact h1.symm.trans (h.trans h2)
      apply hinjY
      have hl : LinearMap.lTensor Y qStar (LinearMap.rTensor C(Ω₀, ℂ) ξ.toLinearMap t₀ - b₀) =
          LinearMap.rTensor C(Ω, ℂ) ξ.toLinearMap t - b := by
        rw [map_sub, ← ht₀_map]
        congr 1
        · simp only [t₀, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
        · simp only [b₀, hb_rep, map_sum, map_sub, LinearMap.lTensor_tmul, hqStar_mod]
          refine Finset.sum_congr rfl fun l _ => by rw [show qStar (G (in₃ l)) = h₃ l from hg₃ l]
      have hr : LinearMap.lTensor Y qStar (∑ k : Fin m₂, TensorProduct.tmul ℂ (y k) (G (in₂ k))) =
          ∑ k : Fin m₂, TensorProduct.tmul ℂ (y k) (h₂ k) := by
        simp only [map_sum, LinearMap.lTensor_tmul]
        refine Finset.sum_congr rfl fun k _ => by rw [show qStar (G (in₂ k)) = h₂ k from hg₂ k]
      rw [hl, hr, htb_rep]
    have hrt₀_le : modProjTensorNorm actY (c0PullbackAction π₀)
        (LinearMap.rTensor C(Ω₀, ℂ) ξ.toLinearMap t₀) ≤ r + δ := by
      have h1 : modProjTensorNorm actY (c0PullbackAction π₀)
          (LinearMap.rTensor C(Ω₀, ℂ) ξ.toLinearMap t₀) ≤
          ∑ k : Fin m₂, ‖y k‖ * ‖G (in₂ k)‖ :=
        (csInf_le (modProjSet_bddBelow _ _ _) ⟨b₀, hb₀, rfl⟩).trans
          (csInf_le (projRepSet_bddBelow _ _ _) ⟨m₂, y, fun k => G (in₂ k), hrt₀_eq, rfl⟩)
      have h2 : ∑ k : Fin m₂, ‖y k‖ * ‖G (in₂ k)‖ = ∑ k : Fin m₂, ‖y k‖ * ‖h₂ k‖ :=
        Finset.sum_congr rfl fun k _ => by
          rw [← hqStar_norm, show qStar (G (in₂ k)) = h₂ k from hg₂ k]
      linarith
    have hF₀ := c0Pullback_isLeftBanachModule π₀
    have hFS := c0Pullback_isLeftBanachModule (S := S) (ContinuousMap.id (OnePoint S))
    obtain ⟨φ, hφm, hφn, hφt⟩ := exists_normOne_morphism_attaining actX hF₀ t₀
    obtain ⟨B, lift, hBm, hBdisj, hBcov, hlm, hlb, hlon, hladd, hlsmul, hlmod⟩ :=
      exists_borel_fiber_lift (K := OnePoint S) hNpos hΩ₀ hfib₀
    let τ (j : Fin N) : X →L[ℂ] StrongDual ℂ C(OnePoint S, ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun x₀ => pushRestrict π₀ (B j) (hBm j) (φ x₀)
          map_add' := fun x₁ x₂ => by
            ext F; change rieszBorelExt (φ (x₁ + x₂)) _ = _
            rw [map_add]
            exact (rieszBorelExt_linear_func (φ x₁) (φ x₂) 1
              ((F.continuous.comp π₀.continuous).measurable.indicator (hBm j)) (norm_nonneg F)
              fun u => norm_ind_le (B j) _ (norm_nonneg F) (fun _ => F.norm_coe_le_norm _) u).1
          map_smul' := fun c x₀ => by
            ext F; change rieszBorelExt (φ (c • x₀)) _ = _
            rw [map_smul]
            exact (rieszBorelExt_linear_func (φ x₀) 0 c
              ((F.continuous.comp π₀.continuous).measurable.indicator (hBm j)) (norm_nonneg F)
              fun u => norm_ind_le (B j) _ (norm_nonneg F) (fun _ => F.norm_coe_le_norm _) u).2 }
        1 fun x₀ => (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (φ x₀)) fun F =>
            norm_rieszBorelExt_le (φ x₀)
              ((F.continuous.comp π₀.continuous).measurable.indicator (hBm j)) (norm_nonneg F)
              fun u => norm_ind_le (B j) _ (norm_nonneg F) (fun _ => F.norm_coe_le_norm _) u).trans
          ((φ.le_opNorm x₀).trans
            (by simpa using mul_le_mul_of_nonneg_right hφn (norm_nonneg x₀)))
    have hτ_norm : ∀ j, ‖τ j‖ ≤ 1 := fun j => LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hτ_morph : ∀ j, IsRightModuleMorphism actX (dualAct hFS) (τ j) := fun j x₀ a₀ => by
      ext F
      let gB : Ω₀ → ℂ := (B j).indicator ((F : OnePoint S → ℂ) ∘ π₀)
      change rieszBorelExt (φ (actX x₀ a₀)) gB =
        rieszBorelExt (φ x₀) ((B j).indicator (((c0ExtendOnePoint a₀ * F : C(OnePoint S, ℂ)) :
          OnePoint S → ℂ) ∘ π₀))
      rw [hφm x₀ a₀]
      have hmul := rieszBorelExt_mul_cont (φ x₀) ((c0ExtendOnePoint a₀).comp π₀)
        ((F.continuous.comp π₀.continuous).measurable.indicator (hBm j)) (norm_nonneg F)
        (fun u => norm_ind_le (B j) _ (norm_nonneg F) (fun _ => F.norm_coe_le_norm _) u)
      refine hmul.trans (congrArg (rieszBorelExt (φ x₀)) ?_)
      ext u; by_cases hu : u ∈ B j
      · rw [indicator_of_mem hu, indicator_of_mem hu]; rfl
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
    classical
    let C₁ : ℝ := if OnePoint.infty ∈ Set.range π then 2 * K_Y + 1 else K_Y
    have hC₁nn : 0 ≤ C₁ := by dsimp only [C₁]; split_ifs <;> positivity
    have hM_eq : M = C₁ * (N : ℝ) := by dsimp only [M, C₁]; split_ifs <;> rfl
    have hex_τ' : ∀ j : Fin N, ∃ τ' : Y →L[ℂ] StrongDual ℂ C(OnePoint S, ℂ),
        IsRightModuleMorphism actY (dualAct hFS) τ' ∧ τ'.comp ξ = τ j ∧ ‖τ'‖ ≤ C₁ := by
      intro j
      have hext := onePoint_dual_extension_bounded hY hKY hYnorm hξ hiso (τ j) (hτ_morph j)
      dsimp only [C₁]
      split_ifs with hinf
      · obtain ⟨τ', hm, hc, hn⟩ := hext.1
        exact ⟨τ', hm, hc, hn.trans (by nlinarith [hτ_norm j])⟩
      · let K₀ : Set S := ((↑) : S → OnePoint S) ⁻¹' Set.range π
        have hK₀ : IsCompact K₀ := by
          have hr_comp : IsCompact (Set.range π) := isCompact_range π.continuous
          have hsub : Set.range π ⊆ Set.range ((↑) : S → OnePoint S) := by
            rintro p hp
            cases p with
            | infty => exact absurd hp hinf
            | coe s => exact ⟨s, rfl⟩
          exact OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hr_comp hsub
        have hsupp : ∀ (x₀ : X) (F : C(OnePoint S, ℂ)),
            (∀ s ∈ K₀, F s = 0) → τ j x₀ F = 0 := fun x₀ F hF => by
          have hzero : (B j).indicator ((F : OnePoint S → ℂ) ∘ π₀) = 0 := by
            ext u; by_cases hu : u ∈ B j
            · obtain ⟨ω, hω⟩ := u.2
              have hπu : π₀ u = π ω := (congrArg Prod.fst hω).symm
              simp only [hu, indicator_of_mem, Function.comp_apply, Pi.zero_apply, hπu]
              cases hπω : π ω with
              | infty => exact absurd ⟨ω, hπω⟩ hinf
              | coe s => exact hF s ⟨ω, hπω⟩
            · simp [hu]
          change rieszBorelExt (φ x₀) ((B j).indicator (F ∘ π₀)) = 0
          have h0f : rieszBorelExt (φ x₀) (fun _ : Ω₀ => (0 : ℂ)) = 0 := by
            refine norm_le_zero_iff.mp ?_
            simpa using norm_rieszBorelExt_le (φ x₀) (measurable_const (a := (0 : ℂ)))
              (le_refl 0) fun _ => by simp
          rw [hzero]; exact h0f
        obtain ⟨τ', hm, hc, hn⟩ := hext.2 hK₀ hsupp
        exact ⟨τ', hm, hc, hn.trans (by nlinarith [hτ_norm j])⟩
    choose τ' hτ'm hτ'c hτ'n using hex_τ'
    let ψ : Y →L[ℂ] StrongDual ℂ C(Ω₀, ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun y₀ =>
            LinearMap.mkContinuous
              { toFun := fun H => ∑ j : Fin N, rieszBorelExt (τ' j y₀) (lift j H)
                map_add' := fun H₁ H₂ => by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have heq : lift j (H₁ + H₂) = lift j H₁ + lift j H₂ := funext (hladd j H₁ H₂)
                  rw [heq]
                  exact rieszBorelExt_add_fn (τ' j y₀) (hlm j H₁) (hlm j H₂)
                    (hlb j H₁) (hlb j H₂)
                map_smul' := fun c H => by
                  rw [smul_eq_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have heq : lift j (c • H) = fun p => c * lift j H p := funext (hlsmul j c H)
                  rw [heq]
                  exact rieszBorelExt_smul_fn (τ' j y₀) c (lift j H) }
              (M * ‖y₀‖) fun H =>
                (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := Finset.univ) fun j _ =>
                  show ‖rieszBorelExt (τ' j y₀) (lift j H)‖ ≤ C₁ * ‖y₀‖ * ‖H‖ from
                    (norm_rieszBorelExt_le (τ' j y₀) (hlm j H) (norm_nonneg H) (hlb j H)).trans
                      (mul_le_mul_of_nonneg_right
                        (((τ' j).le_opNorm y₀).trans
                          (mul_le_mul_of_nonneg_right (hτ'n j) (norm_nonneg y₀)))
                        (norm_nonneg H))).trans_eq (by
                    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hM_eq]; ring))
          map_add' := fun y₁ y₂ => by
            ext H; change (∑ j, rieszBorelExt (τ' j (y₁ + y₂)) (lift j H)) =
              (∑ j, rieszBorelExt (τ' j y₁) (lift j H)) + (∑ j, rieszBorelExt (τ' j y₂) (lift j H))
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by
              rw [map_add]; exact
              (rieszBorelExt_linear_func (τ' j y₁) (τ' j y₂) 1 (hlm j H) (norm_nonneg H)
                (hlb j H)).1
          map_smul' := fun c y₀ => by
            ext H; change (∑ j, rieszBorelExt (τ' j (c • y₀)) (lift j H)) =
              c * ∑ j, rieszBorelExt (τ' j y₀) (lift j H)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by
              rw [map_smul]; exact
              (rieszBorelExt_linear_func (τ' j y₀) 0 c (hlm j H) (norm_nonneg H) (hlb j H)).2 }
        M fun y₀ => ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg hMnn (norm_nonneg y₀)) fun H =>
            (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := Finset.univ) fun j _ =>
              show ‖rieszBorelExt (τ' j y₀) (lift j H)‖ ≤ C₁ * ‖y₀‖ * ‖H‖ from
                (norm_rieszBorelExt_le (τ' j y₀) (hlm j H) (norm_nonneg H) (hlb j H)).trans
                  (mul_le_mul_of_nonneg_right
                    (((τ' j).le_opNorm y₀).trans
                      (mul_le_mul_of_nonneg_right (hτ'n j) (norm_nonneg y₀)))
                    (norm_nonneg H))).trans_eq (by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hM_eq]; ring))
    have hψ_norm : ‖ψ‖ ≤ M := LinearMap.mkContinuous_norm_le _ hMnn _
    have hψ_morph : IsRightModuleMorphism actY (dualAct hF₀) ψ := fun y₀ a₀ => by
      ext H
      change (∑ j, rieszBorelExt (τ' j (actY y₀ a₀)) (lift j H)) =
        ∑ j, rieszBorelExt (τ' j y₀) (lift j (c0PullbackAction π₀ a₀ H))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hτ'm j y₀ a₀]
      refine (rieszBorelExt_mul_cont (τ' j y₀) (c0ExtendOnePoint a₀)
        (hlm j H) (norm_nonneg H) (hlb j H)).trans ?_
      congr 1; ext p; exact (hlmod j (c0ExtendOnePoint a₀) H p).symm
    have hψ_comp : ∀ x₀ : X, ψ (ξ x₀) = φ x₀ := fun x₀ => by
      ext H
      change (∑ j : Fin N, rieszBorelExt (τ' j (ξ x₀)) (lift j H)) = φ x₀ H
      have h1 : ∀ j : Fin N, rieszBorelExt (τ' j (ξ x₀)) (lift j H) =
          rieszBorelExt (φ x₀) ((B j).indicator H) := fun j => by
        have hcj : τ' j (ξ x₀) = pushRestrict π₀ (B j) (hBm j) (φ x₀) :=
          DFunLike.congr_fun (hτ'c j) x₀
        rw [hcj, rieszBorelExt_pushRestrict π₀ (hBm j) (φ x₀) (hlm j H) (norm_nonneg H) (hlb j H)]
        congr 1; ext u
        by_cases hu : u ∈ B j
        · simp only [hu, indicator_of_mem, Function.comp_apply]; exact hlon j H u hu
        · simp [hu]
      simp_rw [h1]
      have hsum_B : ∀ s : Finset (Fin N),
          ∑ j ∈ s, rieszBorelExt (φ x₀) ((B j).indicator H) =
          rieszBorelExt (φ x₀) (fun u => ∑ j ∈ s, (B j).indicator H u) := fun s => by
        refine Finset.induction_on s
          (by simpa using (rieszBorelExt_smul_fn (φ x₀) 0 (fun _ => 0)).symm)
          fun j₀ s hjs ih => ?_
        simp_rw [Finset.sum_insert hjs]
        rw [ih]
        exact (rieszBorelExt_add_fn (φ x₀)
          (g₁ := (B j₀).indicator H) (g₂ := fun u => ∑ j ∈ s, (B j).indicator H u)
          (H.continuous.measurable.indicator (hBm j₀))
          (Finset.measurable_sum s fun j _ => H.continuous.measurable.indicator (hBm j))
          (fun u => norm_ind_le _ _ (norm_nonneg H) (fun _ => H.norm_coe_le_norm _) u)
          (fun u => (norm_sum_le s _).trans ((Finset.sum_le_sum fun j (_ : j ∈ s) =>
            norm_ind_le _ _ (norm_nonneg H) (fun _ => H.norm_coe_le_norm _) u).trans
            (by rw [Finset.sum_const, nsmul_eq_mul])))).symm
      rw [hsum_B Finset.univ]
      have hpart : (fun u => ∑ j : Fin N, (B j).indicator H u) = H := by
        ext u
        obtain ⟨_, ⟨j₀, rfl⟩, hj₀⟩ := hBcov ▸ Set.mem_univ u
        rw [Finset.sum_eq_single j₀ (fun j _ hne => indicator_of_notMem
          (Set.disjoint_left.mp (hBdisj hne.symm) hj₀) _)
          (fun h => absurd (Finset.mem_univ j₀) h), indicator_of_mem hj₀]
      rw [hpart, rieszBorelExt_continuous]
    have hpair_eq : pairMorphism ψ (LinearMap.rTensor C(Ω₀, ℂ) ξ.toLinearMap t₀) =
        pairMorphism φ t₀ :=
      TensorProduct.induction_on t₀ (by simp)
        (fun x₀ H => by change ψ (ξ x₀) H = φ x₀ H; rw [hψ_comp x₀])
        (fun _ _ e₁ e₂ => by simp [map_add, e₁, e₂])
    have ht₀_le : modProjTensorNorm actX (c0PullbackAction π₀) t₀ ≤ M * (r + δ) := by
      calc modProjTensorNorm actX (c0PullbackAction π₀) t₀
          = ‖pairMorphism φ t₀‖ := by
            rw [hφt, Complex.norm_real, Real.norm_of_nonneg (modProjTensorNorm_nonneg _ _ _)]
        _ = ‖pairMorphism ψ (LinearMap.rTensor C(Ω₀, ℂ) ξ.toLinearMap t₀)‖ := by rw [hpair_eq]
        _ ≤ ‖ψ‖ * modProjTensorNorm actY (c0PullbackAction π₀)
              (LinearMap.rTensor C(Ω₀, ℂ) ξ.toLinearMap t₀) :=
            norm_pairMorphism_le hF₀ hψ_morph _
        _ ≤ M * (r + δ) := mul_le_mul hψ_norm hrt₀_le (modProjTensorNorm_nonneg _ _ _) hMnn
    have hMδ : M * δ ≤ ε := by
      dsimp only [δ]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- **Theorem 5 (Pullback module criterion and quantitative injectivity bounds).**
For a locally compact Hausdorff space `S`, a compact Hausdorff space `Ω`, and a continuous map
`π : C(Ω, OnePoint S)`, the pullback left Banach `C₀(S, ℂ)`-module `C(Ω, ℂ)` is strictly flat
(over contractive or arbitrary bounded right Banach `C₀(S, ℂ)`-modules, and equivalently has
strictly injective dual) if and only if the fiber cardinalities `(π ⁻¹' {p}).encard` are uniformly
bounded over `p ∈ OnePoint S`. Moreover, when every fiber has cardinality at most `N` and some
fiber has cardinality at least `N`,
`rutovitzConst N ≤ dualStrictInjectivityConst (c0PullbackAction π) ≤ 3 * N`, improving to `≤ N`
when `OnePoint.infty ∉ Set.range π`, and strengthening the lower bound to
`max 2 (rutovitzConst N)` when `OnePoint.infty ∈ Set.range π` and `Nonempty S`. -/
theorem continuousMap_strictlyFlat_iff_boundedFibers {S Ω : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
    (π : C(Ω, OnePoint S)) :
    ([IsStrictlyFlat (c0PullbackAction π),
      IsStrictlyFlatBounded (c0PullbackAction π),
      IsStrictlyInjectiveDual (c0PullbackAction π),
      ∃ N : ℕ, ∀ p : OnePoint S, (π ⁻¹' {p}).encard ≤ (N : ℕ∞)].TFAE) ∧
    (∀ N : ℕ, (∀ p : OnePoint S, (π ⁻¹' {p}).encard ≤ (N : ℕ∞)) →
      dualStrictInjectivityConst (c0PullbackAction π) ≤ 3 * (N : ℝ) ∧
      (OnePoint.infty ∉ Set.range π →
        dualStrictInjectivityConst (c0PullbackAction π) ≤ (N : ℝ))) ∧
    (∀ N : ℕ, (∃ p : OnePoint S, (N : ℕ∞) ≤ (π ⁻¹' {p}).encard) →
      IsStrictlyFlat (c0PullbackAction π) →
      rutovitzConst N ≤ dualStrictInjectivityConst (c0PullbackAction π)) ∧
    (Nonempty S → OnePoint.infty ∈ Set.range π → IsStrictlyFlat (c0PullbackAction π) →
      2 ≤ dualStrictInjectivityConst (c0PullbackAction π)) := by
  have hF := c0Pullback_isLeftBanachModule π
  have hdual_thm := strictlyFlat_iff_dual_strictlyInjective hF
  classical
  have hwith_of_bound : ∀ (N : ℕ), (∀ p : OnePoint S, (π ⁻¹' {p}).encard ≤ (N : ℕ∞)) →
      IsStrictlyInjectiveWith (dualAct hF)
        (if OnePoint.infty ∈ Set.range π then 3 * (N : ℝ) else (N : ℝ)) := by
    intro N hfib
    let M₀ : ℝ := if OnePoint.infty ∈ Set.range π then 3 * (N : ℝ) else (N : ℝ)
    have hM₀nn : 0 ≤ M₀ := by dsimp only [M₀]; split_ifs <;> positivity
    refine (isStrictlyInjectiveWith_dual_iff hF hM₀nn).mpr ?_
    intro X _ _ _ actX _ Y _ _ _ actY hY ξ hξ hiso t
    have hYbdd : IsBoundedRightBanachModule actY :=
      ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1,
        1, zero_le_one, fun y a => by simpa only [one_mul] using hY.2.2.2.2.2 y a⟩
    have hlow := c0Pullback_tensor_lower_bound π hfib hYbdd zero_le_one
      (fun y a => by simpa only [one_mul] using hY.2.2.2.2.2 y a) hξ hiso t
      (if OnePoint.infty ∈ Set.range π then (2 * 1 + 1) * (N : ℝ) else 1 * (N : ℝ))
      (by by_cases h : OnePoint.infty ∈ Set.range π
          · exact Or.inl ⟨h, if_pos h⟩
          · exact Or.inr ⟨h, if_neg h⟩)
    have hMeq : (if OnePoint.infty ∈ Set.range π then (2 * (1 : ℝ) + 1) * (N : ℝ)
        else (1 : ℝ) * (N : ℝ)) = M₀ := by
      dsimp only [M₀]; split_ifs <;> ring
    simpa only [hMeq] using hlow
  have hbound_of_flat : IsStrictlyFlat (c0PullbackAction π) →
      ∃ N : ℕ, ∀ p : OnePoint S, (π ⁻¹' {p}).encard ≤ (N : ℕ∞) := fun hflat => by
    obtain ⟨actR, hdual, _, hinjC⟩ := hdual_thm.2 hflat
    rw [← dualAct_unique (dualAct_isDual hF) hdual] at hinjC
    set C := dualStrictInjectivityConst (c0PullbackAction π)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * max C 0 ^ 2)
    refine ⟨N, fun p => ?_⟩
    by_contra hgt
    have hge : ((N + 1 : ℕ) : ℕ∞) ≤ (π ⁻¹' {p}).encard := by
      cases hc : (π ⁻¹' {p}).encard with
      | top => exact le_top
      | coe m =>
        rw [hc] at hgt
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
    have hrut : rutovitzConst (N + 1) ≤ C := rutovitzConst_le_c0PullbackDual π hinjC p hge
    have hlow : Real.sqrt (((N + 1 : ℕ) : ℝ) / 2) < rutovitzConst (N + 1) :=
      (rutovitzConst_values_and_bounds.2.2.2.2 (N + 1) (by omega)).2.1
    have hltC : Real.sqrt (((N + 1 : ℕ) : ℝ) / 2) < max C 0 :=
      (hlow.trans_le hrut).trans_le (le_max_left C 0)
    have hnn : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / 2 := by positivity
    have hsq : (Real.sqrt (((N + 1 : ℕ) : ℝ) / 2)) ^ 2 < max C 0 ^ 2 :=
      pow_lt_pow_left₀ hltC (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt hnn] at hsq
    push_cast at hsq; linarith
  have htfae : [IsStrictlyFlat (c0PullbackAction π),
      IsStrictlyFlatBounded (c0PullbackAction π),
      IsStrictlyInjectiveDual (c0PullbackAction π),
      ∃ N : ℕ, ∀ p : OnePoint S, (π ⁻¹' {p}).encard ≤ (N : ℕ∞)].TFAE := by
    tfae_have 2 → 1 := fun hbdd X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso TX _ _ ιX hTX
        TY _ _ ιY hTY =>
      hbdd X actX ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, 1, zero_le_one,
          fun x a => by simpa only [one_mul] using hX.2.2.2.2.2 x a⟩
        Y actY ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, 1, zero_le_one,
          fun y a => by simpa only [one_mul] using hY.2.2.2.2.2 y a⟩
        ξ hξ hiso TX ιX hTX TY ιY hTY
    tfae_have 1 ↔ 3 := hdual_thm.1
    tfae_have 1 → 4 := hbound_of_flat
    tfae_have 4 → 2 := by
      rintro ⟨N, hfib⟩
      intro X _ _ _ actX _ Y _ _ _ actY hY ξ hξ hiso TX _ _ ιX hTX TY _ _ ιY hTY
      obtain ⟨K_Y, hKY, hYnorm⟩ := hY.2.2.2.2.2
      let M : ℝ := if OnePoint.infty ∈ Set.range π then (2 * K_Y + 1) * (N : ℝ) else K_Y * (N : ℝ)
      have hMpos : 0 < M + 1 := by
        have : 0 ≤ M := by dsimp only [M]; split_ifs <;> positivity
        linarith
      obtain ⟨op, hop_t, _⟩ :=
        lift_op_on_tensors (actF := c0PullbackAction π) hξ hTX hTY
      refine ⟨op, (M + 1)⁻¹, fun x z => hop_t (TensorProduct.tmul ℂ x z), inv_pos.mpr hMpos,
        fun u => ?_⟩
      refine hTX.2.1.induction_on u
        (isClosed_le (continuous_const.mul continuous_norm)
          (continuous_norm.comp op.continuous)) fun t => ?_
      rw [hop_t, hTX.2.2 t, hTY.2.2 _, inv_mul_le_iff₀ hMpos]
      exact (c0Pullback_tensor_lower_bound π hfib hY hKY hYnorm hξ hiso t M
        (by by_cases h : OnePoint.infty ∈ Set.range π
            · exact Or.inl ⟨h, if_pos h⟩
            · exact Or.inr ⟨h, if_neg h⟩)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (modProjTensorNorm_nonneg _ _ _))
    tfae_finish
  refine ⟨htfae, ?_, ?_, ?_⟩
  · intro N hfib
    rw [dualStrictInjectivityConst_eq hF]
    have hle := csInf_le ⟨(0 : ℝ), fun _ (hC : IsStrictlyInjectiveWith (dualAct hF) _) => hC.1⟩
      (hwith_of_bound N hfib)
    refine ⟨hle.trans (by split_ifs <;> linarith), fun hni => by rwa [if_neg hni] at hle⟩
  · rintro N ⟨p, hp⟩ hflat
    obtain ⟨actR, hdual, _, hinjC⟩ := hdual_thm.2 hflat
    rw [← dualAct_unique (dualAct_isDual hF) hdual] at hinjC
    exact rutovitzConst_le_c0PullbackDual π hinjC p hp
  · rintro ⟨s₀⟩ ⟨ω0, hω0⟩ hflat
    obtain ⟨actR, hdual, _, hinjC⟩ := hdual_thm.2 hflat
    rw [← dualAct_unique (dualAct_isDual hF) hdual] at hinjC
    exact two_le_c0PullbackDual_of_infty_fiber π s₀ ω0 hω0 hinjC

/-- **Theorem 6 (Pointwise finiteness fails for general pullback modules `C(Ω, ℂ)`).**
There exist a compact Hausdorff space `S`, a compact Hausdorff space `Ω`, and a surjective
continuous map `π : C(Ω, OnePoint S)` with `OnePoint.infty ∉ Set.range π` such that every fiber
`π ⁻¹' {p}` is finite, yet `C(Ω, ℂ)` is NOT strictly flat over `C₀(S, ℂ)`. This contrasts sharply
with `L_∞(S, μ)`, where pointwise finiteness automatically implies uniform boundedness. -/
theorem continuousMap_pointwiseFinite_not_strictlyFlat :
    ∃ (S Ω : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : TopologicalSpace Ω) (_ : T2Space Ω) (_ : CompactSpace Ω)
      (π : C(Ω, OnePoint S)),
      (OnePoint.infty ∉ Set.range π) ∧
      (∀ p : OnePoint S, (π ⁻¹' {p}).Finite) ∧
      (∀ N : ℕ, ∃ s : S, (N : ℕ∞) ≤ (π ⁻¹' {(s : OnePoint S)}).encard) ∧
      ¬ IsStrictlyFlat (c0PullbackAction π) := by
  let Sset : Set ℝ := {(0 : ℝ)} ∪ Set.range fun k : ℕ => ((k : ℝ) + 1)⁻¹
  have hS_tend : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hS_comp : IsCompact Sset := by
    simpa only [Sset, Set.singleton_union] using hS_tend.isCompact_insert_range
  let Ωseq : ℕ → ℝ × ℝ := fun m =>
    let k := Nat.sqrt m
    let j := m - k * k
    (((k : ℝ) + 1)⁻¹, if j ≤ k then ((j : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 else (((k : ℝ) + 1)⁻¹) ^ 2)
  have hΩ_tend : Tendsto Ωseq atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have hsqrt : Tendsto (fun m : ℕ => ((Nat.sqrt m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      hS_tend.comp (Filter.tendsto_atTop.mpr fun K =>
        Filter.eventually_atTop.mpr ⟨K * K, fun m hm => Nat.le_sqrt.mpr hm⟩)
    refine Tendsto.prodMk_nhds hsqrt ?_
    refine squeeze_zero_norm (fun m => ?_) hsqrt
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    set k := Nat.sqrt m
    set j := m - k * k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    split_ifs with hjk
    · have hjle : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
      calc ((j : ℝ) + 1) / ((k : ℝ) + 1) ^ 2
          ≤ ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right hjle (by positivity)
        _ = ((k : ℝ) + 1)⁻¹ := by rw [sq, div_mul_eq_div_div, div_self hk1.ne', one_div]
    · rw [sq]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hk1.le) (inv_le_one_of_one_le₀ (by linarith))
  let Ωset : Set (ℝ × ℝ) := insert ((0 : ℝ), (0 : ℝ)) (Set.range Ωseq)
  have hΩ_comp : IsCompact Ωset := hΩ_tend.isCompact_insert_range
  have _ : CompactSpace Sset := isCompact_iff_compactSpace.mp hS_comp
  have _ : CompactSpace Ωset := isCompact_iff_compactSpace.mp hΩ_comp
  have hfst_mem : ∀ u : Ωset, u.1.1 ∈ Sset := by
    rintro ⟨_, rfl | ⟨m, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Nat.sqrt m, rfl⟩
  let π : C(Ωset, OnePoint Sset) :=
    ⟨fun u => (⟨u.1.1, hfst_mem u⟩ : Sset),
      OnePoint.continuous_coe.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)⟩
  have hno_inf : OnePoint.infty ∉ Set.range π := by rintro ⟨u, hu⟩; exact nomatch hu
  have hfin : ∀ p : OnePoint Sset, (π ⁻¹' {p}).Finite := by
    intro p; cases p with
    | infty =>
      convert Set.finite_empty
      ext u; simp [π]
    | coe s =>
      by_cases hs0 : s.1 = 0
      · refine (Set.finite_singleton (⟨(0, 0), Or.inl rfl⟩ : Ωset)).subset ?_
        rintro ⟨pt, rfl | ⟨m, rfl⟩⟩ hu
        · rfl
        · have h1 : ((Nat.sqrt m : ℝ) + 1)⁻¹ = s.1 :=
            congrArg Subtype.val (OnePoint.coe_injective hu)
          rw [hs0] at h1
          exact absurd h1 (inv_ne_zero (by positivity))
      · rcases s.2 with h0 | ⟨k₀, hk₀⟩
        · exact absurd h0 hs0
        · let img : Finset Ωset := (Finset.range ((k₀ + 1) * (k₀ + 1))).image
            fun m => ⟨Ωseq m, Or.inr ⟨m, rfl⟩⟩
          refine img.finite_toSet.subset ?_
          rintro ⟨pt, rfl | ⟨m, rfl⟩⟩ hu
          · have h1 : (0 : ℝ) = s.1 := congrArg Subtype.val (OnePoint.coe_injective hu)
            exact absurd h1.symm hs0
          · have h1 : ((Nat.sqrt m : ℝ) + 1)⁻¹ = ((k₀ : ℝ) + 1)⁻¹ :=
              (congrArg Subtype.val (OnePoint.coe_injective hu)).trans hk₀.symm
            have hkeq : Nat.sqrt m = k₀ := by
              have : (Nat.sqrt m : ℝ) + 1 = (k₀ : ℝ) + 1 := inv_injective h1
              exact_mod_cast (by linarith : (Nat.sqrt m : ℝ) = (k₀ : ℝ))
            have hmlt : m < (k₀ + 1) * (k₀ + 1) := by
              rw [← hkeq]; exact Nat.lt_succ_sqrt m
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmlt, rfl⟩)
  have hunbdd : ∀ N : ℕ, ∃ s : Sset, (N : ℕ∞) ≤ (π ⁻¹' {(s : OnePoint Sset)}).encard := fun N => by
    let s : Sset := ⟨((N : ℝ) + 1)⁻¹, Or.inr ⟨N, rfl⟩⟩
    refine ⟨s, ?_⟩
    let pts : Fin N → Ωset := fun j => ⟨Ωseq (N * N + j.1), Or.inr ⟨N * N + j.1, rfl⟩⟩
    have hsqrt_j : ∀ j : Fin N, Nat.sqrt (N * N + j.1) = N := fun j =>
      le_antisymm
        (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by have := j.2; nlinarith)))
        (Nat.le_sqrt.mpr (Nat.le_add_right _ _))
    have hinj : Function.Injective pts := fun i j hij => by
      have h2 := congrArg (fun u : Ωset => u.1.2) hij
      dsimp only [pts, Ωseq] at h2
      rw [hsqrt_j i, hsqrt_j j, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        if_pos (le_of_lt i.2), if_pos (le_of_lt j.2)] at h2
      have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
      have heq : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 :=
        (div_left_inj' hpos.ne').mp h2
      exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
    have hsub : Set.range pts ⊆ π ⁻¹' {(s : OnePoint Sset)} := by
      rintro _ ⟨j, rfl⟩
      change (⟨(Ωseq (N * N + j.1)).1, _⟩ : Sset) = (s : OnePoint Sset)
      congr 1; apply Subtype.ext; dsimp only [Ωseq, s]; rw [hsqrt_j j]
    calc (N : ℕ∞) = (Set.range pts).encard := by
          rw [← Set.image_univ, hinj.encard_image Set.univ]; simp
      _ ≤ (π ⁻¹' {(s : OnePoint Sset)}).encard := Set.encard_le_encard hsub
  refine ⟨Sset, Ωset, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, π, hno_inf, hfin, hunbdd, fun hflat => ?_⟩
  obtain ⟨N, hN⟩ :=
    ((continuousMap_strictlyFlat_iff_boundedFibers π).1.out 0 3).mp hflat
  obtain ⟨s, hs⟩ := hunbdd (N + 1)
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := hs.trans (hN (s : OnePoint Sset))
  exact absurd (by exact_mod_cast hle : N + 1 ≤ N) (by omega)

/-! ### Section 4: Gelfand fibers, automatic uniform boundedness, and main theorems -/

private lemma leftModule_isometry_transfer {A F₁ F₂ : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {act₁ : A → F₁ → F₁} {act₂ : A → F₂ → F₂} (hF₁ : IsLeftBanachModule act₁)
    (hF₂ : IsLeftBanachModule act₂) (e : F₁ ≃ₗᵢ[ℂ] F₂)
    (he : ∀ (a : A) (z : F₁), e (act₁ a z) = act₂ a (e z)) :
    (IsStrictlyFlat act₁ ↔ IsStrictlyFlat act₂) ∧
    (IsStrictlyFlatBounded act₁ ↔ IsStrictlyFlatBounded act₂) ∧
    (IsMetricallyFlat act₁ ↔ IsMetricallyFlat act₂) ∧
    (IsStrictlyInjectiveDual act₁ ↔ IsStrictlyInjectiveDual act₂) ∧
    (IsMetricallyInjectiveDual act₁ ↔ IsMetricallyInjectiveDual act₂) ∧
    (dualStrictInjectivityConst act₁ = dualStrictInjectivityConst act₂) := by
  have he_symm : ∀ (a : A) (w : F₂), e.symm (act₂ a w) = act₁ a (e.symm w) := fun a w =>
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  have hnorm_le : ∀ {G₁ G₂ : Type u} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] (a₁ : A → G₁ → G₁) (a₂ : A → G₂ → G₂)
      (ι : G₁ ≃ₗᵢ[ℂ] G₂), (∀ a z, ι (a₁ a z) = a₂ a (ι z)) →
      ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] (actX : X → A → X)
        (t : TensorProduct ℂ X G₁),
        modProjTensorNorm actX a₂ (LinearMap.lTensor X ι.toLinearMap t) ≤
          modProjTensorNorm actX a₁ t := by
    intro G₁ G₂ _ _ _ _ a₁ a₂ ι hι X _ _ actX t
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, hb, n, x, z, htb, hsum⟩ := exists_modProjRep_lt actX a₁ t hε
    have hb' : LinearMap.lTensor X ι.toLinearMap b ∈ balancingSubmodule actX a₂ := by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ h₁ => by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hb
      rintro _ ⟨x₀, a₀, z₀, rfl⟩
      rw [map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      change TensorProduct.tmul ℂ (actX x₀ a₀) (ι z₀) -
        TensorProduct.tmul ℂ x₀ (ι (a₁ a₀ z₀)) ∈ _
      rw [hι]; exact Submodule.subset_span ⟨x₀, a₀, ι z₀, rfl⟩
    have hrep : LinearMap.lTensor X ι.toLinearMap t - LinearMap.lTensor X ι.toLinearMap b =
        ∑ i, TensorProduct.tmul ℂ (x i) (ι (z i)) := by
      rw [← map_sub, htb, map_sum]; rfl
    have hle : modProjTensorNorm actX a₂ (LinearMap.lTensor X ι.toLinearMap t) ≤
        ∑ i, ‖x i‖ * ‖ι (z i)‖ :=
      (csInf_le (modProjSet_bddBelow _ _ _) ⟨_, hb', rfl⟩).trans
        (csInf_le (projRepSet_bddBelow _ _ _) ⟨n, x, fun i => ι (z i), hrep, rfl⟩)
    simp_rw [ι.norm_map] at hle
    linarith
  have hnorm_eq : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] (actX : X → A → X)
      (t : TensorProduct ℂ X F₁),
      modProjTensorNorm actX act₂ (LinearMap.lTensor X e.toLinearMap t) =
        modProjTensorNorm actX act₁ t := fun actX t => le_antisymm
    (hnorm_le act₁ act₂ e he actX t)
    (by
      have h := hnorm_le act₂ act₁ e.symm he_symm actX (LinearMap.lTensor _ e.toLinearMap t)
      have hid : LinearMap.lTensor _ e.symm.toLinearMap
          (LinearMap.lTensor _ e.toLinearMap t) = t :=
        TensorProduct.induction_on t (by simp)
          (fun x z => by simp [LinearMap.lTensor_tmul])
          (fun _ _ e₁ e₂ => by rw [map_add, map_add, e₁, e₂])
      rwa [hid] at h)
  have hcomm : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : X →ₗ[ℂ] Y) {G₁ G₂ : Type u}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
      (g : G₁ →ₗ[ℂ] G₂) (t : TensorProduct ℂ X G₁),
      LinearMap.rTensor G₂ f (LinearMap.lTensor X g t) =
        LinearMap.lTensor Y g (LinearMap.rTensor G₁ f t) := by
    intro X Y _ _ _ _ f G₁ G₂ _ _ _ _ g t
    exact TensorProduct.induction_on t (by rw [map_zero, map_zero, map_zero, map_zero])
      (fun _ _ => rfl) (fun _ _ h₁ h₂ => by rw [map_add, map_add, map_add, map_add, h₁, h₂])
  have hwith : ∀ C : ℝ,
      IsStrictlyInjectiveWith (dualAct hF₁) C ↔ IsStrictlyInjectiveWith (dualAct hF₂) C := by
    intro C
    by_cases hC : 0 ≤ C
    · rw [isStrictlyInjectiveWith_dual_iff hF₁ hC, isStrictlyInjectiveWith_dual_iff hF₂ hC]
      constructor
      · intro h X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso t
        have ht : ∀ u : TensorProduct ℂ X F₂,
            LinearMap.lTensor X e.toLinearMap (LinearMap.lTensor X e.symm.toLinearMap u) = u :=
          fun u => TensorProduct.induction_on u (by rw [map_zero, map_zero])
            (fun x z => by
              rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
              exact congrArg (TensorProduct.tmul ℂ x) (e.apply_symm_apply z))
            (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
        let t₁ := LinearMap.lTensor X e.symm.toLinearMap t
        rw [← ht t, hcomm, hnorm_eq, hnorm_eq]
        exact h X actX hX Y actY hY ξ hξ hiso t₁
      · intro h X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso t
        rw [← hnorm_eq actX t, ← hnorm_eq actY _, ← hcomm]
        exact h X actX hX Y actY hY ξ hξ hiso _
    · exact ⟨fun h => absurd h.1 hC, fun h => absurd h.1 hC⟩
  have hconst : dualStrictInjectivityConst act₁ = dualStrictInjectivityConst act₂ := by
    rw [dualStrictInjectivityConst_eq hF₁, dualStrictInjectivityConst_eq hF₂]
    unfold strictInjectivityConst
    congr 1; ext C; exact hwith C
  have hmf : IsMetricallyFlat act₁ ↔ IsMetricallyFlat act₂ := by
    rw [(metricallyFlat_iff_dual_metricallyInjective hF₁).1,
      (metricallyFlat_iff_dual_metricallyInjective hF₂).1]
    constructor
    · rintro ⟨actR, hd, _, h⟩
      rw [← dualAct_unique (dualAct_isDual hF₁) hd] at h
      exact ⟨dualAct hF₂, dualAct_isDual hF₂, dualAct_isRightBanachModule hF₂, (hwith 1).mp h⟩
    · rintro ⟨actR, hd, _, h⟩
      rw [← dualAct_unique (dualAct_isDual hF₂) hd] at h
      exact ⟨dualAct hF₁, dualAct_isDual hF₁, dualAct_isRightBanachModule hF₁, (hwith 1).mpr h⟩
  have hsf : IsStrictlyFlat act₁ ↔ IsStrictlyFlat act₂ := by
    constructor
    · intro h1
      obtain ⟨actR, hd, _, h⟩ := (strictlyFlat_iff_dual_strictlyInjective hF₁).2 h1
      rw [← dualAct_unique (dualAct_isDual hF₁) hd] at h
      have h2 := (hwith _).mp h
      exact (strictlyFlat_iff_dual_strictlyInjective hF₂).1.mpr
        ⟨dualAct hF₂, dualAct_isDual hF₂, dualAct_isRightBanachModule hF₂,
          fun X _ _ _ aX hX Y _ _ _ aY hY ξ hξ hi φ hφ =>
            let ⟨ψ, hm, hc, _⟩ := h2.2 X aX hX Y aY hY ξ hξ hi φ hφ; ⟨ψ, hm, hc⟩⟩
    · intro h2
      obtain ⟨actR, hd, _, h⟩ := (strictlyFlat_iff_dual_strictlyInjective hF₂).2 h2
      rw [← dualAct_unique (dualAct_isDual hF₂) hd] at h
      have h1 := (hwith _).mpr h
      exact (strictlyFlat_iff_dual_strictlyInjective hF₁).1.mpr
        ⟨dualAct hF₁, dualAct_isDual hF₁, dualAct_isRightBanachModule hF₁,
          fun X _ _ _ aX hX Y _ _ _ aY hY ξ hξ hi φ hφ =>
            let ⟨ψ, hm, hc, _⟩ := h1.2 X aX hX Y aY hY ξ hξ hi φ hφ; ⟨ψ, hm, hc⟩⟩
  have hsfb : IsStrictlyFlatBounded act₁ ↔ IsStrictlyFlatBounded act₂ := by
    have hdir : ∀ {G₁ G₂ : Type u} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
        [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] {a₁ : A → G₁ → G₁} {a₂ : A → G₂ → G₂}
        (ι : G₁ ≃ₗᵢ[ℂ] G₂),
        (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] (actX : X → A → X)
          (t : TensorProduct ℂ X G₁),
          modProjTensorNorm actX a₂ (LinearMap.lTensor X ι.toLinearMap t) =
            modProjTensorNorm actX a₁ t) →
        IsStrictlyFlatBounded a₂ → IsStrictlyFlatBounded a₁ := by
      intro G₁ G₂ _ _ _ _ a₁ a₂ ι hne h2 X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso
        TX _ _ ιX hTX TY _ _ ιY hTY
      obtain ⟨op, hop1, _⟩ := lift_op_on_tensors (actF := a₁) hξ hTX hTY
      have htmul : ∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) =
          ιY (TensorProduct.tmul ℂ (ξ x) z) := fun x z => hop1 _
      obtain ⟨op₂, c, htmul₂, hc, hlow₂⟩ := h2 X actX hX Y actY hY ξ hξ hiso
        _ (canonicalModProjInclusion actX a₂) (canonical_isModuleProjectiveTensor actX a₂)
        _ (canonicalModProjInclusion actY a₂) (canonical_isModuleProjectiveTensor actY a₂)
      refine ⟨op, c, htmul, hc, fun u => hTX.2.1.induction_on u
        (isClosed_le (continuous_const.mul continuous_norm)
          (continuous_norm.comp op.continuous)) fun t => ?_⟩
      let t₂ := LinearMap.lTensor X ι.toLinearMap t
      have hop2 : op₂ (canonicalModProjInclusion actX a₂ t₂) =
          canonicalModProjInclusion actY a₂ (LinearMap.rTensor G₂ ξ.toLinearMap t₂) :=
        TensorProduct.induction_on t₂ (by simp) htmul₂ (fun _ _ e₁ e₂ => by simp [map_add, e₁, e₂])
      have h := hlow₂ (canonicalModProjInclusion actX a₂ t₂)
      rw [hop2, (canonical_isModuleProjectiveTensor actX a₂).2.2,
        (canonical_isModuleProjectiveTensor actY a₂).2.2, hcomm, hne, hne] at h
      rwa [hop1, hTX.2.2, hTY.2.2]
    refine ⟨hdir e.symm (fun actX t => ?_), hdir e (fun actX t => hnorm_eq actX t)⟩
    have hid : LinearMap.lTensor _ e.toLinearMap (LinearMap.lTensor _ e.symm.toLinearMap t) = t :=
      TensorProduct.induction_on t (by rw [map_zero, map_zero])
        (fun x z => by
          rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
          exact congrArg (TensorProduct.tmul ℂ x) (e.apply_symm_apply z))
        (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
    have h0 := hnorm_eq actX (LinearMap.lTensor _ e.symm.toLinearMap t)
    rw [hid] at h0; exact h0.symm
  exact ⟨hsf, hsfb, hmf,
    (strictlyFlat_iff_dual_strictlyInjective hF₁).1.symm.trans
      (hsf.trans (strictlyFlat_iff_dual_strictlyInjective hF₂).1),
    (metricallyFlat_iff_dual_metricallyInjective hF₁).1.symm.trans
      (hmf.trans (metricallyFlat_iff_dual_metricallyInjective hF₂).1),
    hconst⟩

private lemma c0Linfty_isLeftBanachModule {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) : IsLeftBanachModule (c0LinftyAction μ) := by
  have hcoe : ∀ (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ),
      (c0LinftyAction μ f g : S → ℂ) =ᵐ[μ] fun s => f s * g s := fun f g => by
    filter_upwards [Lp.coeFn_lpSMul (r := ∞)
        ((BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp
        f.toBCF) g,
      (BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).coeFn_toLp] with s hs hf
    change ((BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp f.toBCF • g :
      Lp ℂ ∞ μ) s = f s * g s
    rw [hs, Pi.smul_apply', hf, smul_eq_mul]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b g; apply Lp.ext_iff.mpr
    filter_upwards [hcoe (a + b) g, Lp.coeFn_add (c0LinftyAction μ a g) (c0LinftyAction μ b g),
      hcoe a g, hcoe b g] with s h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; change (a s + b s) * g s = _; ring
  · intro a g₁ g₂; apply Lp.ext_iff.mpr
    filter_upwards [hcoe a (g₁ + g₂), Lp.coeFn_add g₁ g₂,
      Lp.coeFn_add (c0LinftyAction μ a g₁) (c0LinftyAction μ a g₂),
      hcoe a g₁, hcoe a g₂] with s h1 hg h2 h3 h4
    rw [h1, hg, Pi.add_apply, h2, Pi.add_apply, h3, h4, mul_add]
  · intro c a g; apply Lp.ext_iff.mpr
    filter_upwards [hcoe (c • a) g, Lp.coeFn_smul c (c0LinftyAction μ a g), hcoe a g]
      with s h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; change (c * a s) * g s = _; ring
  · intro c a g; apply Lp.ext_iff.mpr
    filter_upwards [hcoe a (c • g), Lp.coeFn_smul c g,
      Lp.coeFn_smul c (c0LinftyAction μ a g), hcoe a g] with s h1 hg h2 h3
    rw [h1, hg, Pi.smul_apply, h2, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]; ring
  · intro a b g; apply Lp.ext_iff.mpr
    filter_upwards [hcoe (a * b) g, hcoe a (c0LinftyAction μ b g), hcoe b g] with s h1 h2 h3
    rw [h1, h2, h3]; change (a s * b s) * g s = _; ring
  · intro a g
    refine (Lp.norm_smul_le _ g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg a) ?_
    calc eLpNorm ((BoundedContinuousFunction.memLp_top (μ := μ) a.toBCF).toLp a.toBCF) ∞ μ
        = eLpNorm (a.toBCF : S → ℂ) ∞ μ :=
          eLpNorm_congr_ae (BoundedContinuousFunction.memLp_top (μ := μ) a.toBCF).coeFn_toLp
      _ ≤ ENNReal.ofReal ‖a‖ := eLpNormEssSup_le_of_ae_bound
          (Eventually.of_forall fun s => a.toBCF.norm_coe_le_norm s)

private structure LinftyAlg {S : Type u} [MeasurableSpace S] (μ : Measure S) : Type u where
  val : Lp ℂ ∞ μ

private noncomputable def linftyOne {S : Type u} [MeasurableSpace S] (μ : Measure S) :
    Lp ℂ ∞ μ :=
  (memLp_top_const (μ := μ) (1 : ℂ)).toLp (fun _ => (1 : ℂ))

private lemma linftyOne_ae {S : Type u} [MeasurableSpace S] (μ : Measure S) :
    (linftyOne μ : S → ℂ) =ᵐ[μ] fun _ => (1 : ℂ) :=
  (memLp_top_const (μ := μ) (1 : ℂ)).coeFn_toLp

private lemma lp_top_ae_norm_le {S : Type u} [MeasurableSpace S] (μ : Measure S)
    (g : Lp ℂ ∞ μ) : ∀ᵐ s ∂μ, ‖g s‖ ≤ ‖g‖ := by
  have h : ∀ᵐ s ∂μ, ‖g s‖ₑ ≤ eLpNorm g ∞ μ := ae_le_eLpNormEssSup
  filter_upwards [h] with s hs
  rw [Lp.norm_def]
  have hfin : eLpNorm g ∞ μ ≠ ⊤ := Lp.eLpNorm_ne_top g
  have h1 : ENNReal.ofReal ‖g s‖ ≤ eLpNorm g ∞ μ := ofReal_norm (g s) ▸ hs
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1

private lemma linftyStar_memLp {S : Type u} [MeasurableSpace S] (μ : Measure S)
    (g : Lp ℂ ∞ μ) : MemLp (fun s => star (g s)) ∞ μ :=
  memLp_top_of_bound (Lp.aestronglyMeasurable g).star ‖g‖ (by
    filter_upwards [lp_top_ae_norm_le μ g] with s hs; rwa [norm_star])

private noncomputable def linftyStar {S : Type u} [MeasurableSpace S] (μ : Measure S)
    (g : Lp ℂ ∞ μ) : Lp ℂ ∞ μ :=
  (linftyStar_memLp μ g).toLp (fun s => star (g s))

private lemma linftyStar_ae {S : Type u} [MeasurableSpace S] (μ : Measure S) (g : Lp ℂ ∞ μ) :
    (linftyStar μ g : S → ℂ) =ᵐ[μ] fun s => star (g s) :=
  (linftyStar_memLp μ g).coeFn_toLp

private lemma linftyMul_ae {S : Type u} [MeasurableSpace S] (μ : Measure S) (g₁ g₂ : Lp ℂ ∞ μ) :
    ((g₁ • g₂ : Lp ℂ ∞ μ) : S → ℂ) =ᵐ[μ] fun s => g₁ s * g₂ s :=
  Lp.coeFn_lpSMul (r := ∞) g₁ g₂

private noncomputable instance {S : Type u} [MeasurableSpace S] (μ : Measure S) :
    MetricSpace (LinftyAlg μ) :=
  MetricSpace.induced LinftyAlg.val (fun ⟨_⟩ ⟨_⟩ h => congrArg LinftyAlg.mk h) inferInstance

private noncomputable instance {S : Type u} [MeasurableSpace S] (μ : Measure S) :
    CommRing (LinftyAlg μ) where
  zero := ⟨0⟩
  one := ⟨linftyOne μ⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨a.val • b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  npow n a := Nat.rec ⟨linftyOne μ⟩ (fun _ p => ⟨p.val • a.val⟩) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := ⟨(n : ℂ) • linftyOne μ⟩
  intCast n := ⟨(n : ℂ) • linftyOne μ⟩
  add_assoc a b c := congrArg LinftyAlg.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg LinftyAlg.mk (zero_add a.val)
  add_zero a := congrArg LinftyAlg.mk (add_zero a.val)
  add_comm a b := congrArg LinftyAlg.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg LinftyAlg.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg LinftyAlg.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg LinftyAlg.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg LinftyAlg.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg LinftyAlg.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg LinftyAlg.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg LinftyAlg.mk (SubNegMonoid.zsmul_neg' n a.val)
  natCast_zero := congrArg LinftyAlg.mk (by simp)
  natCast_succ n := congrArg LinftyAlg.mk (by
    change ((n + 1 : ℕ) : ℂ) • linftyOne μ = (n : ℂ) • linftyOne μ + linftyOne μ
    push_cast; rw [add_smul, one_smul])
  intCast_ofNat n := congrArg LinftyAlg.mk (by simp)
  intCast_negSucc n := congrArg LinftyAlg.mk (by
    change (Int.negSucc n : ℂ) • linftyOne μ = -(((n + 1 : ℕ) : ℂ) • linftyOne μ)
    push_cast; rw [neg_smul])
  mul_assoc a b c := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyMul_ae μ (a.val • b.val) c.val, linftyMul_ae μ a.val b.val,
      linftyMul_ae μ a.val (b.val • c.val), linftyMul_ae μ b.val c.val] with s h1 h2 h3 h4
    change ((a.val • b.val) • c.val : Lp ℂ ∞ μ) s = (a.val • (b.val • c.val) : Lp ℂ ∞ μ) s
    rw [h1, h2, h3, h4, mul_assoc]))
  one_mul a := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyMul_ae μ (linftyOne μ) a.val, linftyOne_ae μ] with s h1 h2
    change (linftyOne μ • a.val : Lp ℂ ∞ μ) s = a.val s; rw [h1, h2, one_mul]))
  mul_one a := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyMul_ae μ a.val (linftyOne μ), linftyOne_ae μ] with s h1 h2
    change (a.val • linftyOne μ : Lp ℂ ∞ μ) s = a.val s; rw [h1, h2, mul_one]))
  zero_mul a := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyMul_ae μ 0 a.val, Lp.coeFn_zero ℂ ∞ μ] with s h1 h2
    change ((0 : Lp ℂ ∞ μ) • a.val : Lp ℂ ∞ μ) s = (0 : Lp ℂ ∞ μ) s
    rw [h1, h2, Pi.zero_apply, zero_mul]))
  mul_zero a := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyMul_ae μ a.val 0, Lp.coeFn_zero ℂ ∞ μ] with s h1 h2
    change (a.val • (0 : Lp ℂ ∞ μ) : Lp ℂ ∞ μ) s = (0 : Lp ℂ ∞ μ) s
    rw [h1, h2, Pi.zero_apply, mul_zero]))
  left_distrib a b c := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyMul_ae μ a.val (b.val + c.val), Lp.coeFn_add b.val c.val,
      Lp.coeFn_add (a.val • b.val) (a.val • c.val),
      linftyMul_ae μ a.val b.val, linftyMul_ae μ a.val c.val] with s h1 h2 h3 h4 h5
    change (a.val • (b.val + c.val) : Lp ℂ ∞ μ) s = (a.val • b.val + a.val • c.val : Lp ℂ ∞ μ) s
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, mul_add]))
  right_distrib a b c := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyMul_ae μ (a.val + b.val) c.val, Lp.coeFn_add a.val b.val,
      Lp.coeFn_add (a.val • c.val) (b.val • c.val),
      linftyMul_ae μ a.val c.val, linftyMul_ae μ b.val c.val] with s h1 h2 h3 h4 h5
    change ((a.val + b.val) • c.val : Lp ℂ ∞ μ) s = (a.val • c.val + b.val • c.val : Lp ℂ ∞ μ) s
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, add_mul]))
  mul_comm a b := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyMul_ae μ a.val b.val, linftyMul_ae μ b.val a.val] with s h1 h2
    change (a.val • b.val : Lp ℂ ∞ μ) s = (b.val • a.val : Lp ℂ ∞ μ) s
    rw [h1, h2, mul_comm]))

private noncomputable instance {S : Type u} [MeasurableSpace S] (μ : Measure S) [NeZero μ] :
    CommCStarAlgebra (LinftyAlg μ) where
  toCommRing := inferInstance
  toMetricSpace := inferInstance
  norm a := ‖a.val‖
  star a := ⟨linftyStar μ a.val⟩
  dist_eq a b := by
    change dist a.val b.val = ‖-a.val + b.val‖
    rw [dist_eq_norm, show -a.val + b.val = -(a.val - b.val) by abel, norm_neg]
  norm_mul_le a b := Lp.norm_smul_le a.val b.val
  star_involutive a := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyStar_ae μ (linftyStar μ a.val),
      linftyStar_ae μ a.val] with s h1 h2
    rw [h1, h2, star_star]))
  star_mul a b := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyStar_ae μ (a.val • b.val),
      linftyMul_ae μ a.val b.val, linftyMul_ae μ (linftyStar μ b.val) (linftyStar μ a.val),
      linftyStar_ae μ b.val,
      linftyStar_ae μ a.val] with s h1 h2 h3 h4 h5
    change (linftyStar μ (a.val • b.val)) s = (linftyStar μ b.val • linftyStar μ a.val :
      Lp ℂ ∞ μ) s
    rw [h1, h2, h3, h4, h5, star_mul]))
  star_add a b := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyStar_ae μ (a.val + b.val),
      Lp.coeFn_add a.val b.val, Lp.coeFn_add (linftyStar μ a.val) (linftyStar μ b.val),
      linftyStar_ae μ a.val,
      linftyStar_ae μ b.val] with s h1 h2 h3 h4 h5
    change (linftyStar μ (a.val + b.val)) s =
      (linftyStar μ a.val + linftyStar μ b.val : Lp ℂ ∞ μ) s
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, star_add]))
  norm_mul_self_le a := by
    change ‖a.val‖ * ‖a.val‖ ≤ ‖linftyStar μ a.val • a.val‖
    by_contra hlt
    have hgt : ‖linftyStar μ a.val • a.val‖ < ‖a.val‖ ^ 2 := by nlinarith [not_le.mp hlt]
    have hpos : 0 < ‖a.val‖ := by
      by_contra h0
      have : ‖a.val‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [this, zero_pow two_ne_zero] at hgt
      linarith [norm_nonneg (linftyStar μ a.val • a.val)]
    set c := Real.sqrt ((‖linftyStar μ a.val • a.val‖ + ‖a.val‖ ^ 2) / 2)
    have hc_nn : 0 ≤ (‖linftyStar μ a.val • a.val‖ + ‖a.val‖ ^ 2) / 2 := by
      linarith [norm_nonneg (linftyStar μ a.val • a.val)]
    have hc_sq : c ^ 2 = (‖linftyStar μ a.val • a.val‖ + ‖a.val‖ ^ 2) / 2 := Real.sq_sqrt hc_nn
    have hc_lt : c < ‖a.val‖ := by
      rw [← Real.sqrt_sq hpos.le]; exact Real.sqrt_lt_sqrt hc_nn (by linarith)
    have hae : ∀ᵐ s ∂μ, ‖a.val s‖ ≤ c := by
      filter_upwards [lp_top_ae_norm_le μ (linftyStar μ a.val • a.val),
        linftyMul_ae μ (linftyStar μ a.val) a.val,
        linftyStar_ae μ a.val] with s h1 h2 h3
      rw [h2, h3, norm_mul, norm_star, ← sq] at h1
      have hsq : ‖a.val s‖ ^ 2 ≤ c ^ 2 := by linarith
      nlinarith [norm_nonneg (a.val s), Real.sqrt_nonneg ((‖linftyStar μ a.val • a.val‖ +
        ‖a.val‖ ^ 2) / 2)]
    have hle : ‖a.val‖ ≤ c := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _)
        (eLpNormEssSup_le_of_ae_bound hae)
    linarith
  smul c a := ⟨c • a.val⟩
  algebraMap :=
    { toFun := fun c => ⟨c • linftyOne μ⟩
      map_one' := congrArg LinftyAlg.mk (one_smul ℂ _)
      map_zero' := congrArg LinftyAlg.mk (zero_smul ℂ _)
      map_add' := fun c d => congrArg LinftyAlg.mk (add_smul c d _)
      map_mul' := fun c d => congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
        filter_upwards [Lp.coeFn_smul (c * d) (linftyOne μ),
          linftyMul_ae μ (c • linftyOne μ) (d • linftyOne μ),
          Lp.coeFn_smul c (linftyOne μ), Lp.coeFn_smul d (linftyOne μ),
          linftyOne_ae μ] with s h1 h2 h3 h4 h5
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)) }
  commutes' _ _ := mul_comm _ _
  smul_def' c a := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [Lp.coeFn_smul c a.val, linftyMul_ae μ (c • linftyOne μ) a.val,
      Lp.coeFn_smul c (linftyOne μ),
      linftyOne_ae μ] with s h1 h2 h3 h4
    change (c • a.val : Lp ℂ ∞ μ) s = ((c • linftyOne μ) • a.val : Lp ℂ ∞ μ) s
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, mul_one]))
  norm_smul_le c a := (norm_smul c a.val).le
  star_smul c a := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
    filter_upwards [linftyStar_ae μ (c • a.val),
      Lp.coeFn_smul c a.val, Lp.coeFn_smul (star c) (linftyStar μ a.val),
      linftyStar_ae μ a.val] with s h1 h2 h3 h4
    change (linftyStar μ (c • a.val)) s = (star c • linftyStar μ a.val : Lp ℂ ∞ μ) s
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul,
      star_mul, mul_comm]))
  complete := (Metric.complete_of_cauchySeq_tendsto (α := LinftyAlg μ) fun u hu =>
    let ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.mpr fun ε hε => Metric.cauchySeq_iff.mp hu ε hε :
        CauchySeq fun n => (u n).val)
    ⟨⟨g⟩, Metric.tendsto_atTop.mpr fun ε hε => Metric.tendsto_atTop.mp hg ε hε⟩).complete

private instance {S : Type u} [MeasurableSpace S] (μ : Measure S) [NeZero μ] :
    NormOneClass (LinftyAlg μ) where
  norm_one := by
    change ‖linftyOne μ‖ = 1
    rw [Lp.norm_def, eLpNorm_congr_ae (linftyOne_ae μ)]
    change (eLpNormEssSup (fun _ : S => (1 : ℂ)) μ).toReal = 1
    rw [eLpNormEssSup_const (1 : ℂ) (NeZero.ne μ)]
    simp

private noncomputable def onePointRestrBCF {S : Type u} [TopologicalSpace S]
    (F : C(OnePoint S, ℂ)) : S →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨fun s => F s, F.continuous.comp OnePoint.continuous_coe⟩
    (2 * ‖F‖) fun s t => (dist_le_norm_add_norm (F s) (F t)).trans
      (by linarith [F.norm_coe_le_norm (s : OnePoint S), F.norm_coe_le_norm (t : OnePoint S)])

private noncomputable def onePointToLinfty {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) [NeZero μ] :
    C(OnePoint S, ℂ) →⋆ₐ[ℂ] LinftyAlg μ :=
  let lift (F : C(OnePoint S, ℂ)) : Lp ℂ ∞ μ :=
    (BoundedContinuousFunction.memLp_top (μ := μ) (onePointRestrBCF F)).toLp (onePointRestrBCF F)
  have hcoe : ∀ F : C(OnePoint S, ℂ), (lift F : S → ℂ) =ᵐ[μ] fun s => F s := fun F =>
    (BoundedContinuousFunction.memLp_top (μ := μ) (onePointRestrBCF F)).coeFn_toLp
  { toFun := fun F => ⟨lift F⟩
    map_one' := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
      filter_upwards [hcoe 1, linftyOne_ae μ] with s h1 h2
      rw [h1, h2]; rfl))
    map_zero' := congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
      filter_upwards [hcoe 0, Lp.coeFn_zero ℂ ∞ μ] with s h1 h2
      rw [h1, h2]; rfl))
    map_add' := fun F G => congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
      filter_upwards [hcoe (F + G), Lp.coeFn_add (lift F) (lift G), hcoe F, hcoe G]
        with s h1 h2 h3 h4
      change (lift (F + G)) s = (lift F + lift G : Lp ℂ ∞ μ) s
      rw [h1, h2, Pi.add_apply, h3, h4]; rfl))
    map_mul' := fun F G => congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
      filter_upwards [hcoe (F * G), linftyMul_ae μ (lift F) (lift G), hcoe F, hcoe G]
        with s h1 h2 h3 h4
      change (lift (F * G)) s = (lift F • lift G : Lp ℂ ∞ μ) s
      rw [h1, h2, h3, h4]; rfl))
    commutes' := fun c => congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
      filter_upwards [hcoe (algebraMap ℂ C(OnePoint S, ℂ) c),
        Lp.coeFn_smul c (linftyOne μ),
        linftyOne_ae μ] with s h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]; rfl))
    map_star' := fun F => congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
      filter_upwards [hcoe (star F), linftyStar_ae μ _, hcoe F] with s h1 h2 h3
      rw [h1, h2, h3]; rfl)) }

private lemma onePointToLinfty_ae {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) [NeZero μ] (F : C(OnePoint S, ℂ)) :
    ((onePointToLinfty μ F).val : S → ℂ) =ᵐ[μ] fun s => F s :=
  (BoundedContinuousFunction.memLp_top (μ := μ) (onePointRestrBCF F)).coeFn_toLp

private noncomputable def gelfandProj {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S] (μ : Measure S)
    [NeZero μ] : C(WeakDual.characterSpace ℂ (LinftyAlg μ), OnePoint S) :=
  (↑(WeakDual.CharacterSpace.homeoEval (OnePoint S) ℂ).symm : C(_, OnePoint S)).comp
    (WeakDual.CharacterSpace.compContinuousMap (onePointToLinfty μ))

private lemma gelfandProj_spec {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S] (μ : Measure S)
    [NeZero μ] (ω : WeakDual.characterSpace ℂ (LinftyAlg μ)) (F : C(OnePoint S, ℂ)) :
    ω (onePointToLinfty μ F) = F (gelfandProj μ ω) := by
  let χ : WeakDual.characterSpace ℂ C(OnePoint S, ℂ) :=
    WeakDual.CharacterSpace.compContinuousMap (onePointToLinfty μ) ω
  have hp : WeakDual.CharacterSpace.homeoEval (OnePoint S) ℂ (gelfandProj μ ω) = χ :=
    (WeakDual.CharacterSpace.homeoEval (OnePoint S) ℂ).apply_symm_apply χ
  have h1 : χ F = ω (onePointToLinfty μ F) := rfl
  rw [← h1, ← hp]; rfl

private noncomputable def linftyGelfandIso {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [NeZero μ] :
    Lp ℂ ∞ μ ≃ₗᵢ[ℂ] C(WeakDual.characterSpace ℂ (LinftyAlg μ), ℂ) :=
  let gst := gelfandStarTransform (LinftyAlg μ)
  { toFun := fun g => gst ⟨g⟩
    invFun := fun h => (gst.symm h).val
    left_inv := fun g => congrArg LinftyAlg.val (gst.symm_apply_apply ⟨g⟩)
    right_inv := fun h => gst.apply_symm_apply h
    map_add' := fun g₁ g₂ => gst.map_add' (⟨g₁⟩ : LinftyAlg μ) ⟨g₂⟩
    map_smul' := fun c g => by
      change gst (c • (⟨g⟩ : LinftyAlg μ)) = c • gst ⟨g⟩; exact map_smul gst c ⟨g⟩
    norm_map' := fun g => (gelfandTransform_isometry (LinftyAlg μ)).norm_map_of_map_zero
      (map_zero _) ⟨g⟩ }

private lemma linftyGelfandIso_intertwines {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [NeZero μ]
    (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ) :
    linftyGelfandIso μ (c0LinftyAction μ f g) =
      c0PullbackAction (gelfandProj μ) f (linftyGelfandIso μ g) := by
  have heq : (⟨c0LinftyAction μ f g⟩ : LinftyAlg μ) =
      onePointToLinfty μ (c0ExtendOnePoint f) * ⟨g⟩ :=
    congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
      filter_upwards [Lp.coeFn_lpSMul (r := ∞)
        ((BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp
          f.toBCF) g,
        (BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).coeFn_toLp,
        linftyMul_ae μ (onePointToLinfty μ (c0ExtendOnePoint f)).val g,
        onePointToLinfty_ae μ (c0ExtendOnePoint f)] with s h1 h2 h3 h4
      change ((BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp f.toBCF • g :
        Lp ℂ ∞ μ) s = ((onePointToLinfty μ (c0ExtendOnePoint f)).val • g : Lp ℂ ∞ μ) s
      rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul]
      change f s * g s = c0ExtendOnePoint f s * g s
      rw [c0ExtendOnePoint_apply]; rfl))
  ext ω
  change gelfandStarTransform (LinftyAlg μ) ⟨c0LinftyAction μ f g⟩ ω = _
  rw [heq, map_mul, ContinuousMap.mul_apply]
  change ω (onePointToLinfty μ (c0ExtendOnePoint f)) * ω ⟨g⟩ =
    c0ExtendOnePoint f (gelfandProj μ ω) * ω ⟨g⟩
  rw [gelfandProj_spec]

private lemma gelfandFiber_encard_eq {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [NeZero μ]
    (p : OnePoint S) :
    (gelfandProj μ ⁻¹' {p}).encard = (linftyGelfandFiber μ p).encard := by
  let toDual (ω : WeakDual.characterSpace ℂ (LinftyAlg μ)) : StrongDual ℂ (Lp ℂ ∞ μ) :=
    let clm : StrongDual ℂ (LinftyAlg μ) := ω.1
    { toFun := fun g => clm ⟨g⟩
      map_add' := fun g₁ g₂ => map_add clm (⟨g₁⟩ : LinftyAlg μ) ⟨g₂⟩
      map_smul' := fun c g => by
        change clm (c • (⟨g⟩ : LinftyAlg μ)) = c • clm ⟨g⟩; exact map_smul clm c ⟨g⟩
      cont := clm.continuous.comp
        ((isometry_iff_dist_eq (f := LinftyAlg.mk)).mpr fun _ _ => rfl).continuous }
  have hmem : ∀ ω : WeakDual.characterSpace ℂ (LinftyAlg μ),
      gelfandProj μ ω = p → toDual ω ∈ linftyGelfandFiber μ p := fun ω hω => by
    refine ⟨⟨fun h0 => ?_, fun g₁ g₂ => map_mul ω ⟨g₁⟩ ⟨g₂⟩⟩, fun f g => ?_⟩
    · have h1 : toDual ω (linftyOne μ) = 0 := DFunLike.congr_fun h0 (linftyOne μ)
      have h2 : toDual ω (linftyOne μ) = 1 := map_one ω
      exact one_ne_zero (h2.symm.trans h1)
    · have heq : (⟨c0LinftyAction μ f g⟩ : LinftyAlg μ) =
          onePointToLinfty μ (c0ExtendOnePoint f) * ⟨g⟩ := by
        apply (gelfandStarTransform (LinftyAlg μ)).injective
        rw [map_mul]; ext ω'
        have h1 := DFunLike.congr_fun (linftyGelfandIso_intertwines μ f g) ω'
        have h2 : c0ExtendOnePoint f (gelfandProj μ ω') * ω' ⟨g⟩ =
            ω' (onePointToLinfty μ (c0ExtendOnePoint f)) * ω' ⟨g⟩ := by
          rw [gelfandProj_spec]
        exact h1.trans h2
      change ω ⟨c0LinftyAction μ f g⟩ = onePointEval f p * ω ⟨g⟩
      rw [heq, map_mul, gelfandProj_spec, hω, c0ExtendOnePoint_apply]
  have hinj : Function.Injective toDual := fun ω₁ ω₂ h =>
    Subtype.ext (ContinuousLinearMap.ext fun ⟨g⟩ => DFunLike.congr_fun h g)
  have hsurj : ∀ φ ∈ linftyGelfandFiber μ p, ∃ ω : WeakDual.characterSpace ℂ (LinftyAlg μ),
      gelfandProj μ ω = p ∧ toDual ω = φ := fun φ ⟨⟨hφ0, hφmul⟩, hφact⟩ => by
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Lp ℂ ∞ μ, φ g₀ ≠ 0 := by
      by_contra hall
      exact hφ0 (ContinuousLinearMap.ext fun g => not_ne_iff.mp fun h => hall ⟨g, h⟩)
    have hφ1 : φ (linftyOne μ) = 1 := by
      have hid : linftyOne μ • g₀ = g₀ :=
        congrArg LinftyAlg.val (one_mul (⟨g₀⟩ : LinftyAlg μ))
      have hm := hφmul (linftyOne μ) g₀
      rw [hid] at hm
      exact mul_right_cancel₀ hg₀ (by rwa [one_mul, eq_comm])
    let clm : StrongDual ℂ (LinftyAlg μ) :=
      { toFun := fun a => φ a.val
        map_add' := fun a b => φ.map_add a.val b.val
        map_smul' := fun c a => φ.map_smul c a.val
        cont := φ.continuous.comp
          ((isometry_iff_dist_eq (f := LinftyAlg.val)).mpr fun _ _ => rfl).continuous }
    have hchar : clm ∈ WeakDual.characterSpace ℂ (LinftyAlg μ) :=
      ⟨fun h0 => one_ne_zero (hφ1.symm.trans (DFunLike.congr_fun h0 ⟨linftyOne μ⟩)),
       fun a b => hφmul a.val b.val⟩
    let ω : WeakDual.characterSpace ℂ (LinftyAlg μ) := ⟨clm, hchar⟩
    refine ⟨ω, ?_, ContinuousLinearMap.ext fun _ => rfl⟩
    have heval : ∀ F : C(OnePoint S, ℂ), F (gelfandProj μ ω) = F p := fun F => by
      rw [← gelfandProj_spec]
      have hFsplit : F = c0ExtendOnePoint (onePointSubInfty F) +
          F OnePoint.infty • (1 : C(OnePoint S, ℂ)) := by
        ext q; change F q = c0ExtendOnePoint (onePointSubInfty F) q + F OnePoint.infty * 1
        rw [c0ExtendOnePoint_apply, mul_one]
        cases q with
        | infty => simp [onePointEval]
        | coe s => change F s = (F s - F OnePoint.infty) + F OnePoint.infty; ring
      have hact_f : ∀ f : C₀(S, ℂ), ω (onePointToLinfty μ (c0ExtendOnePoint f)) =
          onePointEval f p := fun f => by
        have h1 := hφact f (linftyOne μ)
        rw [hφ1, mul_one] at h1
        have heq : c0LinftyAction μ f (linftyOne μ) =
            (onePointToLinfty μ (c0ExtendOnePoint f)).val := by
          have := congrArg LinftyAlg.val
            (mul_one (onePointToLinfty μ (c0ExtendOnePoint f)))
          rw [← this]
          exact Lp.ext_iff.mpr (by
            filter_upwards [Lp.coeFn_lpSMul (r := ∞)
                ((BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp f.toBCF)
                (linftyOne μ),
              (BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).coeFn_toLp,
              linftyMul_ae μ (onePointToLinfty μ (c0ExtendOnePoint f)).val (linftyOne μ),
              onePointToLinfty_ae μ (c0ExtendOnePoint f)] with s a₁ a₂ a₃ a₄
            change ((BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp f.toBCF •
              linftyOne μ : Lp ℂ ∞ μ) s =
              ((onePointToLinfty μ (c0ExtendOnePoint f)).val • linftyOne μ : Lp ℂ ∞ μ) s
            rw [a₁, Pi.smul_apply', a₂, a₃, a₄, smul_eq_mul]
            change f s * _ = c0ExtendOnePoint f s * _
            rw [c0ExtendOnePoint_apply]; rfl)
        change φ (onePointToLinfty μ (c0ExtendOnePoint f)).val = onePointEval f p
        rwa [← heq]
      conv_lhs => rw [hFsplit]
      rw [map_add, map_smul, map_add, map_smul, map_one, map_one, hact_f, smul_eq_mul, mul_one]
      cases p <;> simp [onePointEval, onePointSubInfty]
    by_contra hne
    obtain ⟨g, hgp, hgq, _⟩ := exists_continuous_zero_one_of_isCompact
      (isCompact_singleton (x := gelfandProj μ ω)) (isClosed_singleton (x := p))
      (Set.disjoint_singleton.mpr hne)
    let F : C(OnePoint S, ℂ) := ⟨fun q => (g q : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have h01 := heval F
    have h0 : F (gelfandProj μ ω) = 0 := by simp [F, hgp rfl]
    have h1 : F p = 1 := by simp [F, hgq rfl]
    exact zero_ne_one (h0.symm.trans (h01.trans h1))
  have himg : toDual '' (gelfandProj μ ⁻¹' {p}) = linftyGelfandFiber μ p := by
    ext φ; constructor
    · rintro ⟨ω, hω, rfl⟩; exact hmem ω hω
    · intro hφ; obtain ⟨ω, hω, rfl⟩ := hsurj φ hφ; exact ⟨ω, hω, rfl⟩
  rw [← himg, hinj.encard_image _]

private lemma linftyInd_memLp {S : Type u} [MeasurableSpace S] (μ : Measure S)
    (E : Set S) (hE : MeasurableSet E) : MemLp (E.indicator fun _ => (1 : ℂ)) ∞ μ :=
  memLp_top_of_bound ((aestronglyMeasurable_const (μ := μ) (b := (1 : ℂ))).indicator hE) 1
    (Eventually.of_forall fun s => by by_cases hs : s ∈ E <;> simp [Set.indicator, hs])

private noncomputable def linftyInd {S : Type u} [MeasurableSpace S] (μ : Measure S)
    (E : Set S) (hE : MeasurableSet E) : Lp ℂ ∞ μ :=
  (linftyInd_memLp μ E hE).toLp (E.indicator fun _ => (1 : ℂ))

private lemma linftyInd_ae {S : Type u} [MeasurableSpace S] (μ : Measure S)
    (E : Set S) (hE : MeasurableSet E) :
    (linftyInd μ E hE : S → ℂ) =ᵐ[μ] E.indicator fun _ => (1 : ℂ) :=
  (linftyInd_memLp μ E hE).coeFn_toLp

private lemma linftyInd_univ {S : Type u} [MeasurableSpace S] (μ : Measure S) :
    linftyInd μ Set.univ MeasurableSet.univ = linftyOne μ :=
  Lp.ext_iff.mpr (by
    filter_upwards [linftyInd_ae μ Set.univ MeasurableSet.univ,
      linftyOne_ae μ] with s h1 h2
    rw [h1, h2, Set.indicator_univ])

private lemma linftyInd_eq_zero_iff {S : Type u} [MeasurableSpace S] (μ : Measure S)
    (E : Set S) (hE : MeasurableSet E) :
    linftyInd μ E hE = 0 ↔ μ E = 0 := by
  constructor
  · intro h0
    have hae : ∀ᵐ s ∂μ, s ∉ E := by
      filter_upwards [linftyInd_ae μ E hE, h0 ▸ Lp.coeFn_zero ℂ ∞ μ] with s h1 h2 hs
      rw [h1, Set.indicator_of_mem hs] at h2
      exact one_ne_zero h2
    exact measure_mono_null (fun s hs => not_not.mpr hs) (ae_iff.mp hae)
  · intro h0
    refine Lp.ext_iff.mpr ?_
    have hae : ∀ᵐ s ∂μ, s ∉ E := ae_iff.mpr (by simpa using h0)
    filter_upwards [linftyInd_ae μ E hE, Lp.coeFn_zero ℂ ∞ μ, hae] with s h1 h2 hs
    rw [h1, Set.indicator_of_notMem hs, h2]; rfl

private lemma linftyInd_inter {S : Type u} [MeasurableSpace S] (μ : Measure S)
    {E₁ E₂ : Set S} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    linftyInd μ (E₁ ∩ E₂) (hE₁.inter hE₂) = linftyInd μ E₁ hE₁ • linftyInd μ E₂ hE₂ :=
  Lp.ext_iff.mpr (by
    filter_upwards [linftyInd_ae μ (E₁ ∩ E₂) (hE₁.inter hE₂),
      linftyMul_ae μ (linftyInd μ E₁ hE₁) (linftyInd μ E₂ hE₂),
      linftyInd_ae μ E₁ hE₁, linftyInd_ae μ E₂ hE₂] with s h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    by_cases hs₁ : s ∈ E₁ <;> by_cases hs₂ : s ∈ E₂ <;> simp [Set.indicator, hs₁, hs₂])

private lemma linftyInd_compl {S : Type u} [MeasurableSpace S] (μ : Measure S)
    {E : Set S} (hE : MeasurableSet E) :
    linftyInd μ Eᶜ hE.compl = linftyOne μ - linftyInd μ E hE :=
  Lp.ext_iff.mpr (by
    filter_upwards [linftyInd_ae μ Eᶜ hE.compl,
      Lp.coeFn_sub (linftyOne μ) (linftyInd μ E hE),
      linftyOne_ae μ,
      linftyInd_ae μ E hE] with s h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
    by_cases hs : s ∈ E <;> simp [Set.indicator, hs])

private def hasOnePointMultAtLeast {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (p : OnePoint S) (n : ℕ) : Prop :=
  ∃ E : Fin n → Set S,
    (∀ j, MeasurableSet (E j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    ∀ j (W : Set (OnePoint S)), IsOpen W → p ∈ W → 0 < μ (E j ∩ ((↑) : S → OnePoint S) ⁻¹' W)

private lemma hasOnePointMultAtLeast_coe {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (s : S) (n : ℕ) :
    hasOnePointMultAtLeast μ (s : OnePoint S) n ↔ HasMultiplicityAtLeast μ s n := by
  refine ⟨fun ⟨E, hm, hd, hpos⟩ => ⟨E, hm, hd, fun j U hU hs => ?_⟩,
    fun ⟨E, hm, hd, hpos⟩ => ⟨E, hm, hd, fun j W hW hs =>
      hpos j _ (hW.preimage OnePoint.continuous_coe) hs⟩⟩
  have hpre : ((↑) : S → OnePoint S) ⁻¹' (((↑) : S → OnePoint S) '' U) = U :=
    Set.preimage_image_eq U OnePoint.coe_injective
  rw [← hpre]
  exact hpos j _ (OnePoint.isOpenEmbedding_coe.isOpenMap U hU) ⟨s, hs, rfl⟩

private lemma hasOnePointMultAtLeast_infty {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] (μ : Measure S) (n : ℕ) :
    hasOnePointMultAtLeast μ OnePoint.infty n ↔ HasInftyMultiplicityAtLeast μ n := by
  refine ⟨fun ⟨E, hm, hd, hpos⟩ => ⟨E, hm, hd, fun j L hL => ?_⟩,
    fun ⟨E, hm, hd, hpos⟩ => ⟨E, hm, hd, fun j W hW hinf => ?_⟩⟩
  · let W : Set (OnePoint S) := (((↑) : S → OnePoint S) '' L)ᶜ
    have hWo : IsOpen W := (hL.image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hinf : OnePoint.infty ∈ W := by rintro ⟨x, _, hx⟩; exact nomatch hx
    have hpre : ((↑) : S → OnePoint S) ⁻¹' W = Lᶜ := by
      ext x; simp [W]
    change 0 < μ (E j ∩ Lᶜ)
    rw [← hpre]; exact hpos j W hWo hinf
  · have hL : IsCompact (((↑) : S → OnePoint S) ⁻¹' Wᶜ) :=
      ((OnePoint.isOpen_iff_of_mem hinf).mp hW).2
    have hset : E j ∩ ((↑) : S → OnePoint S) ⁻¹' W = E j \ ((↑) : S → OnePoint S) ⁻¹' Wᶜ := by
      ext x; simp
    rw [hset]; exact hpos j _ hL

private noncomputable def onePointMult {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) : OnePoint S → ℕ∞
  | OnePoint.infty => essentialMultiplicityAtInfty μ
  | (s : S) => essentialMultiplicity μ s

private lemma onePointMult_eq_sSup {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] (μ : Measure S) (p : OnePoint S) :
    onePointMult μ p = sSup {m : ℕ∞ | ∃ n : ℕ, m = n ∧ hasOnePointMultAtLeast μ p n} := by
  cases p with
  | infty =>
    change essentialMultiplicityAtInfty μ = _
    unfold essentialMultiplicityAtInfty
    simp_rw [hasOnePointMultAtLeast_infty]
  | coe s =>
    change essentialMultiplicity μ s = _
    unfold essentialMultiplicity
    simp_rw [hasOnePointMultAtLeast_coe]

private lemma hasOnePointMultAtLeast_mono {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (p : OnePoint S) {m n : ℕ} (hmn : m ≤ n)
    (hn : hasOnePointMultAtLeast μ p n) : hasOnePointMultAtLeast μ p m := by
  obtain ⟨E, hm, hd, hpos⟩ := hn
  let ι : Fin m → Fin n := Fin.castLE hmn
  exact ⟨fun i => E (ι i), fun i => hm (ι i),
    fun i j hij => hd fun h => hij (Fin.ext (by simpa [ι] using congrArg Fin.val h)),
    fun i W hW hp => hpos (ι i) W hW hp⟩

private lemma le_onePointMult_iff {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] (μ : Measure S) (p : OnePoint S) (n : ℕ) :
    (n : ℕ∞) ≤ onePointMult μ p ↔ hasOnePointMultAtLeast μ p n := by
  rw [onePointMult_eq_sSup]
  refine ⟨fun hle => ?_, fun hn => le_sSup ⟨n, rfl, hn⟩⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  · by_contra hnot
    have hlt : sSup {m : ℕ∞ | ∃ k : ℕ, m = k ∧ hasOnePointMultAtLeast μ p k} ≤
        ((n - 1 : ℕ) : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨k, rfl, hk⟩
      have hkn : k < n := by
        by_contra hge
        exact hnot (hasOnePointMultAtLeast_mono μ p (not_lt.mp hge) hk)
      exact_mod_cast Nat.le_pred_of_lt hkn
    have : n ≤ n - 1 := by exact_mod_cast hle.trans hlt
    omega

private lemma support_compl_measure_zero {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) [μ.Regular] : μ (μ.support)ᶜ = 0 := by
  have hopen : IsOpen (μ.support)ᶜ := Measure.isClosed_support.isOpen_compl
  by_contra hne
  obtain ⟨K, hKsub, hKc, hKpos⟩ :=
    Measure.Regular.innerRegular hopen 0 (pos_iff_ne_zero.mpr hne)
  have hcov : ∀ x ∈ K, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ μ U = 0 := fun x hx => by
    have hnx : x ∉ μ.support := hKsub hx
    rw [Measure.mem_support_iff_forall] at hnx
    by_contra hall
    exact hnx fun V hV => by
      obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.mp hV
      exact (pos_iff_ne_zero.mpr fun h0 => hall ⟨U, hUo, hxU, h0⟩).trans_le (measure_mono hUV)
  choose U hUo hxU hU0 using fun x : K => hcov x.1 x.2
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun x : K => U x) (fun x => hUo x)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩)
  have hKle : μ K ≤ ∑ x ∈ t, μ (U x) :=
    (measure_mono ht).trans (measure_biUnion_finset_le t U)
  have hsum0 : ∑ x ∈ t, μ (U x) = 0 := Finset.sum_eq_zero fun x _ => hU0 x
  rw [hsum0] at hKle
  exact (not_lt_of_ge hKle) hKpos

/-- **Theorem 7 (Exact identification of essential multiplicities with Gelfand fiber sizes).**
For every finite regular Borel measure `μ` on a locally compact Hausdorff space `S`, `m_μ(s)` equals
the cardinality of the Gelfand fiber `linftyGelfandFiber μ s` over every `s ∈ S`, `m_μ(∞)` equals
the cardinality of `linftyGelfandFiber μ OnePoint.infty`, `m_μ(s) = 0 ↔ s ∉ supp(μ)`, and
`m_μ(∞) = 0 ↔ supp(μ)` is compact. -/
theorem essentialMultiplicity_eq_gelfandFiber_encard {S : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] :
    (∀ s : S, essentialMultiplicity μ s = (linftyGelfandFiber μ s).encard) ∧
    (essentialMultiplicityAtInfty μ = (linftyGelfandFiber μ OnePoint.infty).encard) ∧
    (∀ s : S, essentialMultiplicity μ s = 0 ↔ s ∉ μ.support) ∧
    (essentialMultiplicityAtInfty μ = 0 ↔ IsCompact μ.support) := by
  have hmain : ∀ p : OnePoint S, onePointMult μ p = (linftyGelfandFiber μ p).encard := by
    intro p
    rcases eq_or_ne μ 0 with rfl | hμ
    · have hm0 : onePointMult (0 : Measure S) p = 0 := by
        refine le_antisymm ?_ bot_le
        rw [onePointMult_eq_sSup]
        refine sSup_le ?_
        rintro _ ⟨n, rfl, E, _, _, hpos⟩
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hp := hpos ⟨0, Nat.pos_of_ne_zero hn⟩ Set.univ isOpen_univ (Set.mem_univ p)
          simp at hp
      have hf0 : linftyGelfandFiber (0 : Measure S) p = ∅ := by
        ext φ; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hφ0, _⟩, _⟩
        exact hφ0 (ContinuousLinearMap.ext fun g => by
          have hg : g = 0 := Lp.ext_iff.mpr (by rw [Filter.EventuallyEq, ae_iff]; simp)
          simp [hg])
      rw [hm0, hf0, Set.encard_empty]
    · have _ : NeZero μ := ⟨hμ⟩
      rw [← gelfandFiber_encard_eq μ p]
      have hle_fib : ∀ n : ℕ, hasOnePointMultAtLeast μ p n →
          (n : ℕ∞) ≤ (gelfandProj μ ⁻¹' {p}).encard := by
        intro n ⟨E, hEm, hEd, hEpos⟩
        let Z (j : Fin n) : Ideal (LinftyAlg μ) :=
          { carrier := {a | ∃ W : Set (OnePoint S), IsOpen W ∧ p ∈ W ∧
              ∀ᵐ s ∂μ, s ∈ E j ∩ ((↑) : S → OnePoint S) ⁻¹' W → a.val s = 0}
            add_mem' := fun {a b} ⟨W₁, hW₁, hp₁, ha⟩ ⟨W₂, hW₂, hp₂, hb⟩ =>
              ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hp₁, hp₂⟩, by
                filter_upwards [Lp.coeFn_add a.val b.val, ha, hb] with s hs ha' hb' hmem
                change (a.val + b.val : Lp ℂ ∞ μ) s = 0
                rw [hs, Pi.add_apply, ha' ⟨hmem.1, hmem.2.1⟩,
                  hb' ⟨hmem.1, hmem.2.2⟩, add_zero]⟩
            zero_mem' := ⟨Set.univ, isOpen_univ, Set.mem_univ p, by
              filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with s hs _
              exact hs⟩
            smul_mem' := fun c {a} ⟨W, hW, hpW, ha⟩ => ⟨W, hW, hpW, by
              filter_upwards [linftyMul_ae μ c.val a.val, ha] with s hs ha' hmem
              change (c.val • a.val : Lp ℂ ∞ μ) s = 0
              rw [hs, ha' hmem, mul_zero]⟩ }
        have hproper : ∀ j : Fin n, Z j ≠ ⊤ := fun j htop => by
          obtain ⟨W, hW, hpW, hae⟩ : (1 : LinftyAlg μ) ∈ Z j := htop ▸ Submodule.mem_top
          have hnot : ∀ᵐ s ∂μ, s ∉ E j ∩ ((↑) : S → OnePoint S) ⁻¹' W := by
            filter_upwards [linftyOne_ae μ, hae] with s h1 h0 hm
            exact one_ne_zero (h1.symm.trans (h0 hm))
          have h0 : μ (E j ∩ ((↑) : S → OnePoint S) ⁻¹' W) = 0 :=
            measure_mono_null (fun s hs => not_not.mpr hs) (ae_iff.mp hnot)
          exact (hEpos j W hW hpW).ne' h0
        have hexM : ∀ j : Fin n, ∃ (M : Ideal (LinftyAlg μ)), M.IsMaximal ∧ Z j ≤ M :=
          fun j => (Z j).exists_le_maximal (hproper j)
        choose M hMmax hZM using hexM
        let ω : Fin n → WeakDual.characterSpace ℂ (LinftyAlg μ) := fun j =>
          have _ : (M j).IsMaximal := hMmax j
          (M j).toCharacterSpace
        have hω_zero : ∀ j {a : LinftyAlg μ}, a ∈ Z j → ω j a = 0 := fun j {_} ha => by
          have _ : (M j).IsMaximal := hMmax j
          exact (M j).toCharacterSpace_apply_eq_zero_of_mem (hZM j ha)
        have hω_ind : ∀ j : Fin n, ω j ⟨linftyInd μ (E j) (hEm j)⟩ = 1 := fun j => by
          have hcmem : (⟨linftyInd μ (E j)ᶜ (hEm j).compl⟩ : LinftyAlg μ) ∈ Z j :=
            ⟨Set.univ, isOpen_univ, Set.mem_univ p, by
              filter_upwards [linftyInd_ae μ (E j)ᶜ (hEm j).compl] with s hs hmem
              rw [hs, Set.indicator_of_notMem (fun (hc : s ∉ E j) => hc hmem.1)]⟩
          have h0 := hω_zero j hcmem
          have heq : (⟨linftyInd μ (E j)ᶜ (hEm j).compl⟩ : LinftyAlg μ) =
              1 - ⟨linftyInd μ (E j) (hEm j)⟩ :=
            congrArg LinftyAlg.mk (linftyInd_compl μ (hEm j))
          rw [heq, map_sub, map_one] at h0
          exact (sub_eq_zero.mp h0).symm
        have hinj : Function.Injective ω := fun i j hij => by
          by_contra hne
          have hprod : (⟨linftyInd μ (E i) (hEm i)⟩ : LinftyAlg μ) *
              ⟨linftyInd μ (E j) (hEm j)⟩ = 0 := by
            refine congrArg LinftyAlg.mk ?_
            rw [← linftyInd_inter μ (hEm i) (hEm j), (linftyInd_eq_zero_iff μ _ _).mpr]
            rw [(hEd hne).inter_eq, measure_empty]
          have hm : ω j ⟨linftyInd μ (E i) (hEm i)⟩ * ω j ⟨linftyInd μ (E j) (hEm j)⟩ = 0 := by
            rw [← map_mul, hprod, map_zero]
          have hi1 : ω j ⟨linftyInd μ (E i) (hEm i)⟩ = 1 := hij ▸ hω_ind i
          rw [hi1, hω_ind j, mul_one] at hm
          exact one_ne_zero hm
        have hproj : ∀ j : Fin n, gelfandProj μ (ω j) = p := fun j => by
          by_contra hne
          obtain ⟨V₁, V₂, hV₁, hV₂, hpV₁, hqV₂, hdisj⟩ := t2_separation (Ne.symm hne)
          obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isCompact
            (isClosed_compl_iff.mpr hV₂).isCompact (isClosed_singleton (x := gelfandProj μ (ω j)))
            (Set.disjoint_singleton_right.mpr fun hc => hc hqV₂)
          let F : C(OnePoint S, ℂ) :=
            ⟨fun q => (g q : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
          have hmem : onePointToLinfty μ F ∈ Z j := ⟨V₁, hV₁, hpV₁, by
            filter_upwards [onePointToLinfty_ae μ _]
              with s hs ⟨_, hsV₁⟩
            rw [hs]
            have hnc : (s : OnePoint S) ∈ V₂ᶜ := Set.disjoint_left.mp hdisj hsV₁
            have hg0s : (g (s : OnePoint S) : ℝ) = 0 := hg0 hnc
            change ((g (s : OnePoint S) : ℝ) : ℂ) = 0
            rw [hg0s, Complex.ofReal_zero]⟩
          have h0 := hω_zero j hmem
          rw [gelfandProj_spec] at h0
          have hg1q : (g (gelfandProj μ (ω j)) : ℝ) = 1 := hg1 rfl
          change ((g (gelfandProj μ (ω j)) : ℝ) : ℂ) = 0 at h0
          rw [hg1q, Complex.ofReal_one] at h0
          exact one_ne_zero h0
        have hsub : Set.range ω ⊆ gelfandProj μ ⁻¹' {p} := by rintro _ ⟨j, rfl⟩; exact hproj j
        calc (n : ℕ∞) = (Set.range ω).encard := by
              rw [← Set.image_univ, hinj.encard_image Set.univ]; simp
          _ ≤ (gelfandProj μ ⁻¹' {p}).encard := Set.encard_le_encard hsub
      have hge_fib : ∀ n : ℕ, (n : ℕ∞) ≤ (gelfandProj μ ⁻¹' {p}).encard →
          hasOnePointMultAtLeast μ p n := by
        intro n hle
        obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq hle
        have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
        let _ : Fintype T := hTfin.fintype
        have hcard : Fintype.card T = n := by
          have := hTfin.encard_eq_coe_toFinset_card
          rw [hTcard] at this
          have hc : hTfin.toFinset.card = n := Nat.cast_injective this.symm
          simpa [Set.Finite.card_toFinset] using hc
        let eqv : Fin n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
        let ω : Fin n → WeakDual.characterSpace ℂ (LinftyAlg μ) := fun i => (eqv i).1
        have hω_inj : Function.Injective ω := fun i j h => eqv.injective (Subtype.ext h)
        have hω_p : ∀ i : Fin n, gelfandProj μ (ω i) = p := fun i => hTsub (eqv i).2
        have hsep : ∀ i j : Fin n, i ≠ j →
            ∃ a : LinftyAlg μ, ω i a = 1 ∧ ω j a = 0 := fun i j hij => by
          have hne : ω i ≠ ω j := fun h => hij (hω_inj h)
          obtain ⟨b, hb⟩ : ∃ b : LinftyAlg μ, ω i b ≠ ω j b := by
            by_contra hall
            exact hne (Subtype.ext (ContinuousLinearMap.ext fun b =>
              not_ne_iff.mp fun h => hall ⟨b, h⟩))
          let d : ℂ := ω i b - ω j b
          have hd : d ≠ 0 := sub_ne_zero.mpr hb
          refine ⟨d⁻¹ • (b - algebraMap ℂ (LinftyAlg μ) (ω j b)), ?_, ?_⟩
          · rw [map_smul, map_sub, AlgHomClass.commutes, smul_eq_mul]
            exact inv_mul_cancel₀ hd
          · have halg : algebraMap ℂ ℂ (ω j b) = ω j b := Algebra.algebraMap_self_apply (ω j b)
            rw [map_smul, map_sub, AlgHomClass.commutes, halg, sub_self, smul_eq_mul, mul_zero]
        let aSep (i j : Fin n) : LinftyAlg μ :=
          if h : i ≠ j then (hsep i j h).choose else 0
        let fSep (i j : Fin n) : S → ℂ := (Lp.aestronglyMeasurable (aSep i j).val).mk (aSep i j).val
        have hf_meas : ∀ i j, Measurable (fSep i j) := fun i j =>
          (Lp.aestronglyMeasurable (aSep i j).val).measurable_mk
        have hf_ae : ∀ i j, (aSep i j).val =ᵐ[μ] fSep i j := fun i j =>
          (Lp.aestronglyMeasurable (aSep i j).val).ae_eq_mk
        let A (i j : Fin n) : Set S := {s : S | ‖fSep i j s - 1‖ < (1 : ℝ) / 2}
        have hAm : ∀ i j, MeasurableSet (A i j) := fun i j =>
          measurableSet_lt ((hf_meas i j).sub measurable_const).norm measurable_const
        have hωA1 : ∀ i j (h : i ≠ j), ω i ⟨linftyInd μ (A i j) (hAm i j)⟩ = 1 := fun i j h => by
          have ha1 : ω i (aSep i j) = 1 := by
            simpa only [aSep, dif_pos h] using (hsep i j h).choose_spec.1
          let invf : S → ℂ := (A i j)ᶜ.indicator fun s => (fSep i j s - 1)⁻¹
          have hinv_m : MemLp invf ∞ μ := memLp_top_of_bound
            ((((hf_meas i j).sub measurable_const).inv).indicator (hAm i j).compl
              |>.aestronglyMeasurable) 2
            (Eventually.of_forall fun s => by
              by_cases hs : s ∈ (A i j)ᶜ
              · dsimp only [invf]; rw [Set.indicator_of_mem hs, norm_inv]
                have hge : (1 : ℝ) / 2 ≤ ‖fSep i j s - 1‖ := not_lt.mp hs
                have hpos : (0 : ℝ) < ‖fSep i j s - 1‖ := by linarith
                rw [inv_le_iff_one_le_mul₀ hpos]; linarith
              · simp [invf, Set.indicator_of_notMem hs])
          have hprod : (⟨hinv_m.toLp invf⟩ : LinftyAlg μ) *
              (⟨linftyInd μ (A i j)ᶜ (hAm i j).compl⟩ * (aSep i j - 1)) =
              ⟨linftyInd μ (A i j)ᶜ (hAm i j).compl⟩ :=
            congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
              filter_upwards [linftyMul_ae μ (hinv_m.toLp invf) _,
                hinv_m.coeFn_toLp,
                linftyMul_ae μ (linftyInd μ (A i j)ᶜ (hAm i j).compl) (aSep i j - 1).val,
                linftyInd_ae μ (A i j)ᶜ (hAm i j).compl,
                Lp.coeFn_sub (aSep i j).val (linftyOne μ),
                hf_ae i j, linftyOne_ae μ]
                with s e₁ e₂ e₃ e₄ e₅ e₆ e₇
              change (hinv_m.toLp invf • (linftyInd μ (A i j)ᶜ (hAm i j).compl •
                (aSep i j - 1).val) : Lp ℂ ∞ μ) s = (linftyInd μ (A i j)ᶜ (hAm i j).compl) s
              have hsubv : (aSep i j - 1).val = (aSep i j).val - linftyOne μ := rfl
              rw [e₁, e₂, e₃, e₄, hsubv, e₅, Pi.sub_apply, e₆, e₇]
              by_cases hs : s ∈ (A i j)ᶜ
              · simp only [invf, Set.indicator_of_mem hs, one_mul]
                have hge : (1 : ℝ) / 2 ≤ ‖fSep i j s - 1‖ := not_lt.mp hs
                have hne : fSep i j s - 1 ≠ 0 := fun h0 => by simp [h0] at hge; linarith
                exact inv_mul_cancel₀ hne
              · simp [invf, Set.indicator_of_notMem hs]))
          have h0 : ω i ⟨linftyInd μ (A i j)ᶜ (hAm i j).compl⟩ = 0 := by
            rw [← hprod, map_mul, map_mul, map_sub, map_one, ha1, sub_self, mul_zero, mul_zero]
          have hce : (⟨linftyInd μ (A i j)ᶜ (hAm i j).compl⟩ : LinftyAlg μ) =
              1 - ⟨linftyInd μ (A i j) (hAm i j)⟩ :=
            congrArg LinftyAlg.mk (linftyInd_compl μ (hAm i j))
          rw [hce, map_sub, map_one] at h0
          exact (sub_eq_zero.mp h0).symm
        have hωA0 : ∀ i j (h : i ≠ j), ω j ⟨linftyInd μ (A i j) (hAm i j)⟩ = 0 := fun i j h => by
          have ha0 : ω j (aSep i j) = 0 := by
            simpa only [aSep, dif_pos h] using (hsep i j h).choose_spec.2
          let invf : S → ℂ := (A i j).indicator fun s => (fSep i j s)⁻¹
          have hge_half : ∀ s ∈ A i j, (1 : ℝ) / 2 ≤ ‖fSep i j s‖ := fun s hs => by
            have hlt : ‖fSep i j s - 1‖ < (1 : ℝ) / 2 := hs
            have htri : (1 : ℝ) ≤ ‖fSep i j s - 1‖ + ‖fSep i j s‖ := by
              calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
                _ = ‖fSep i j s - (fSep i j s - 1)‖ := by congr 1; ring
                _ ≤ ‖fSep i j s‖ + ‖fSep i j s - 1‖ := norm_sub_le _ _
                _ = ‖fSep i j s - 1‖ + ‖fSep i j s‖ := add_comm _ _
            linarith
          have hinv_m : MemLp invf ∞ μ := memLp_top_of_bound
            (((hf_meas i j).inv).indicator (hAm i j) |>.aestronglyMeasurable) 2
            (Eventually.of_forall fun s => by
              by_cases hs : s ∈ A i j
              · dsimp only [invf]; rw [Set.indicator_of_mem hs, norm_inv]
                have hge := hge_half s hs
                have hpos : (0 : ℝ) < ‖fSep i j s‖ := by linarith
                rw [inv_le_iff_one_le_mul₀ hpos]; linarith
              · simp [invf, Set.indicator_of_notMem hs])
          have hprod : (⟨hinv_m.toLp invf⟩ : LinftyAlg μ) *
              (⟨linftyInd μ (A i j) (hAm i j)⟩ * aSep i j) =
              ⟨linftyInd μ (A i j) (hAm i j)⟩ :=
            congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
              filter_upwards [linftyMul_ae μ (hinv_m.toLp invf)
                  (linftyInd μ (A i j) (hAm i j) • (aSep i j).val),
                hinv_m.coeFn_toLp,
                linftyMul_ae μ (linftyInd μ (A i j) (hAm i j)) (aSep i j).val,
                linftyInd_ae μ (A i j) (hAm i j), hf_ae i j] with s e₁ e₂ e₃ e₄ e₅
              change (hinv_m.toLp invf • (linftyInd μ (A i j) (hAm i j) • (aSep i j).val) :
                Lp ℂ ∞ μ) s = (linftyInd μ (A i j) (hAm i j)) s
              rw [e₁, e₂, e₃, e₄, e₅]
              by_cases hs : s ∈ A i j
              · simp only [invf, Set.indicator_of_mem hs, one_mul]
                have hge := hge_half s hs
                have hne : fSep i j s ≠ 0 := fun h0 => by simp [h0] at hge; linarith
                exact inv_mul_cancel₀ hne
              · simp [invf, Set.indicator_of_notMem hs]))
          rw [← hprod, map_mul, map_mul, ha0, mul_zero, mul_zero]
        let P (i j : Fin n) : Set S :=
          if i = j then Set.univ else if i < j then A i j else (A j i)ᶜ
        have hPm : ∀ i j, MeasurableSet (P i j) := fun i j => by
          dsimp only [P]; split_ifs
          · exact MeasurableSet.univ
          · exact hAm i j
          · exact (hAm j i).compl
        have hωP : ∀ i j, ω i ⟨linftyInd μ (P i j) (hPm i j)⟩ = 1 := fun i j => by
          dsimp only [P]
          split_ifs with heq hlt
          · have : (⟨linftyInd μ Set.univ MeasurableSet.univ⟩ : LinftyAlg μ) = 1 :=
              congrArg LinftyAlg.mk (linftyInd_univ μ)
            rw [this, map_one]
          · exact hωA1 i j heq
          · have hji : j ≠ i := Ne.symm heq
            have hce : (⟨linftyInd μ (A j i)ᶜ (hAm j i).compl⟩ : LinftyAlg μ) =
                1 - ⟨linftyInd μ (A j i) (hAm j i)⟩ :=
              congrArg LinftyAlg.mk (linftyInd_compl μ (hAm j i))
            rw [hce, map_sub, map_one, hωA0 j i hji, sub_zero]
        let E (i : Fin n) : Set S := ⋂ j : Fin n, P i j
        have hEm : ∀ i, MeasurableSet (E i) := fun i => MeasurableSet.iInter fun j => hPm i j
        have hEd : Pairwise (fun i j => Disjoint (E i) (E j)) := fun i j hij => by
          refine Set.disjoint_left.mpr fun s hsi hsj => ?_
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have h1 : s ∈ A i j := by
              have := Set.mem_iInter.mp hsi j
              simpa only [P, if_neg hij, if_pos hlt] using this
            have h2 : s ∈ (A i j)ᶜ := by
              have := Set.mem_iInter.mp hsj i
              simpa only [P, if_neg (Ne.symm hij), if_neg (lt_asymm hlt)] using this
            exact h2 h1
          · have h1 : s ∈ A j i := by
              have := Set.mem_iInter.mp hsj i
              simpa only [P, if_neg (Ne.symm hij), if_pos hgt] using this
            have h2 : s ∈ (A j i)ᶜ := by
              have := Set.mem_iInter.mp hsi j
              simpa only [P, if_neg hij, if_neg (lt_asymm hgt)] using this
            exact h2 h1
        have hωE : ∀ i : Fin n, ω i ⟨linftyInd μ (E i) (hEm i)⟩ = 1 := fun i => by
          have hfin : ∀ t : Finset (Fin n),
              ω i ⟨linftyInd μ (⋂ j ∈ t, P i j)
                (t.measurableSet_biInter fun j _ => hPm i j)⟩ = 1 := fun t => by
            refine Finset.induction_on t ?_ ?_
            · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
              have : (⟨linftyInd μ Set.univ MeasurableSet.univ⟩ : LinftyAlg μ) = 1 :=
                congrArg LinftyAlg.mk (linftyInd_univ μ)
              rw [this, map_one]
            · intro k s hks ih
              have hset : (⋂ j ∈ insert k s, P i j) = P i k ∩ (⋂ j ∈ s, P i j) :=
                Finset.set_biInter_insert k s (P i)
              have hind : (⟨linftyInd μ (⋂ j ∈ insert k s, P i j)
                  ((insert k s).measurableSet_biInter fun j _ => hPm i j)⟩ : LinftyAlg μ) =
                  ⟨linftyInd μ (P i k) (hPm i k)⟩ *
                  ⟨linftyInd μ (⋂ j ∈ s, P i j) (s.measurableSet_biInter fun j _ => hPm i j)⟩ := by
                refine congrArg LinftyAlg.mk ?_
                rw [← linftyInd_inter μ (hPm i k) (s.measurableSet_biInter fun j _ => hPm i j)]
                exact Lp.ext_iff.mpr (by
                  filter_upwards [linftyInd_ae μ _ _, linftyInd_ae μ _ _] with x hx₁ hx₂
                  rw [hx₁, hx₂, hset])
              rw [hind, map_mul, hωP i k, ih, one_mul]
          have hEq : E i = ⋂ j ∈ (Finset.univ : Finset (Fin n)), P i j := by simp [E]
          have hind : (⟨linftyInd μ (E i) (hEm i)⟩ : LinftyAlg μ) =
              ⟨linftyInd μ (⋂ j ∈ (Finset.univ : Finset (Fin n)), P i j)
                (Finset.univ.measurableSet_biInter fun j _ => hPm i j)⟩ :=
            congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
              filter_upwards [linftyInd_ae μ _ _, linftyInd_ae μ _ _] with x hx₁ hx₂
              rw [hx₁, hx₂, hEq]))
          rw [hind, hfin Finset.univ]
        refine ⟨E, hEm, hEd, fun i W hW hpW => pos_iff_ne_zero.mpr fun h0 => ?_⟩
        obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isCompact
          (isClosed_compl_iff.mpr hW).isCompact (isClosed_singleton (x := p))
          (Set.disjoint_singleton_right.mpr fun hc => hc hpW)
        let F : C(OnePoint S, ℂ) :=
          ⟨fun q => (g q : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
        have hprod0 : (⟨linftyInd μ (E i) (hEm i)⟩ : LinftyAlg μ) * onePointToLinfty μ F = 0 :=
          congrArg LinftyAlg.mk (Lp.ext_iff.mpr (by
            have hae : ∀ᵐ s ∂μ, s ∉ E i ∩ ((↑) : S → OnePoint S) ⁻¹' W :=
              ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) h0)
            filter_upwards [linftyMul_ae μ (linftyInd μ (E i) (hEm i)) (onePointToLinfty μ F).val,
              linftyInd_ae μ (E i) (hEm i),
              onePointToLinfty_ae μ _,
              Lp.coeFn_zero ℂ ∞ μ, hae] with s e₁ e₂ e₃ e₄ hnm
            rw [e₁, e₂, e₃, e₄, Pi.zero_apply]
            by_cases hsE : s ∈ E i
            · have hsW : (s : OnePoint S) ∈ Wᶜ := fun hw => hnm ⟨hsE, hw⟩
              have hg0s : (g (s : OnePoint S) : ℝ) = 0 := hg0 hsW
              change _ * ((g (s : OnePoint S) : ℝ) : ℂ) = 0
              rw [hg0s, Complex.ofReal_zero, mul_zero]
            · rw [Set.indicator_of_notMem hsE, zero_mul]))
        have hval : ω i (⟨linftyInd μ (E i) (hEm i)⟩ * onePointToLinfty μ F) = 1 := by
          rw [map_mul, hωE i, one_mul, gelfandProj_spec, hω_p i]
          have hg1p : (g p : ℝ) = 1 := hg1 rfl
          change ((g p : ℝ) : ℂ) = 1
          rw [hg1p, Complex.ofReal_one]
        rw [hprod0, map_zero] at hval
        exact zero_ne_one hval
      refine le_antisymm ?_ ?_
      · rw [onePointMult_eq_sSup]
        refine sSup_le ?_
        rintro _ ⟨n, rfl, hn⟩
        exact hle_fib n hn
      · cases hc : (gelfandProj μ ⁻¹' {p}).encard with
        | coe n => exact (le_onePointMult_iff μ p n).mpr (hge_fib n (by rw [hc]))
        | top =>
          by_contra hlt
          cases hm : onePointMult μ p with
          | top => exact hlt (hm ▸ le_rfl)
          | coe m =>
            have hge := (le_onePointMult_iff μ p (m + 1)).mpr
              (hge_fib (m + 1) (by rw [hc]; exact le_top))
            rw [hm] at hge
            exact (Nat.not_succ_le_self m) (by exact_mod_cast hge)
  refine ⟨fun s => hmain s, hmain OnePoint.infty, ?_, ?_⟩
  · intro s
    have h1iff : ((1 : ℕ) : ℕ∞) ≤ essentialMultiplicity μ s ↔ s ∈ μ.support := by
      change ((1 : ℕ) : ℕ∞) ≤ onePointMult μ (s : OnePoint S) ↔ s ∈ μ.support
      rw [le_onePointMult_iff, hasOnePointMultAtLeast_coe, Measure.mem_support_iff_forall]
      refine ⟨fun ⟨E, _, _, hpos⟩ V hV => ?_, fun hsupp =>
        ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ,
          fun i j h => absurd (Subsingleton.elim i j) h,
          fun _ U hU hs => by simpa using hsupp U (hU.mem_nhds hs)⟩⟩
      obtain ⟨U, hUV, hUo, hsU⟩ := mem_nhds_iff.mp hV
      exact (hpos 0 U hUo hsU).trans_le (measure_mono (Set.inter_subset_right.trans hUV))
    rw [← h1iff]
    cases hc : essentialMultiplicity μ s with
    | top => simp
    | coe n =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        exact ⟨fun h => absurd (Nat.cast_injective h) hn,
          fun h => absurd (by exact_mod_cast h1 : ((1 : ℕ) : ℕ∞) ≤ (n : ℕ∞)) h⟩
  · have h1iff : ((1 : ℕ) : ℕ∞) ≤ essentialMultiplicityAtInfty μ ↔ ¬ IsCompact μ.support := by
      change ((1 : ℕ) : ℕ∞) ≤ onePointMult μ OnePoint.infty ↔ ¬ IsCompact μ.support
      rw [le_onePointMult_iff, hasOnePointMultAtLeast_infty]
      refine ⟨fun ⟨E, _, _, hpos⟩ hK => ?_, fun hnK =>
        ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ,
          fun i j h => absurd (Subsingleton.elim i j) h,
          fun _ L hL => pos_iff_ne_zero.mpr fun h0 => hnK ?_⟩⟩
      · have hsub : E 0 \ μ.support ⊆ (μ.support)ᶜ := fun _ hx => hx.2
        exact (hpos 0 μ.support hK).ne'
          (measure_mono_null hsub (support_compl_measure_zero μ))
      · have h0' : μ Lᶜ = 0 := by simpa [Set.sdiff_eq] using h0
        have hsub : μ.support ⊆ L := fun x hx => by
          by_contra hxL
          have hpos := (Measure.mem_support_iff_forall x).mp hx Lᶜ
            (hL.isClosed.isOpen_compl.mem_nhds hxL)
          exact hpos.ne' h0'
        exact hL.of_isClosed_subset Measure.isClosed_support hsub
    constructor
    · intro h0; by_contra hnK
      have := h1iff.mpr hnK; rw [h0] at this; exact absurd this (by norm_num)
    · intro hK
      have hnot := mt h1iff.mp (not_not.mpr hK)
      cases hc : essentialMultiplicityAtInfty μ with
      | top => rw [hc] at hnot; exact absurd le_top hnot
      | coe n =>
        rw [hc] at hnot
        have hn0 : n = 0 := by
          by_contra hn; exact hnot (by exact_mod_cast Nat.pos_of_ne_zero hn)
        simp [hn0]

/-- **Theorem 8 (Automatic uniform boundedness and sequential criterion for essential
multiplicity).** For any Borel measure `μ` on a locally compact Hausdorff space `S`, pointwise
finiteness of `m_μ` on `S ∪ {∞}` automatically implies uniform boundedness on `S ∪ {∞}`, and both
are equivalent to the absence of an infinite pairwise disjoint sequence of measurable subsets of `S`
all accumulating in `μ`-measure at a single point `s ∈ S` or all escaping every compact `L ⊆ S`. -/
theorem essentialMultiplicity_automatic_uniform_bound {S : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) :
    [(∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤,
     ∃ N : ℕ, (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
       essentialMultiplicityAtInfty μ ≤ (N : ℕ∞),
     ¬ ∃ D : ℕ → Set S, (∀ k, MeasurableSet (D k)) ∧
       Pairwise (fun i j => Disjoint (D i) (D j)) ∧
       ((∃ s : S, ∀ k (U : Set S), IsOpen U → s ∈ U → 0 < μ (D k ∩ U)) ∨
        (∀ k (L : Set S), IsCompact L → 0 < μ (D k \ L)))].TFAE := by
  have hfin_iff : ((∀ s : S, essentialMultiplicity μ s < ⊤) ∧
      essentialMultiplicityAtInfty μ < ⊤) ↔ ∀ p : OnePoint S, onePointMult μ p < ⊤ :=
    ⟨fun ⟨h1, h2⟩ p => by cases p with | infty => exact h2 | coe s => exact h1 s,
     fun h => ⟨fun s => h s, h OnePoint.infty⟩⟩
  have hbdd_iff : (∃ N : ℕ, (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
      essentialMultiplicityAtInfty μ ≤ (N : ℕ∞)) ↔
      ∃ N : ℕ, ∀ p : OnePoint S, onePointMult μ p ≤ (N : ℕ∞) :=
    ⟨fun ⟨N, h1, h2⟩ => ⟨N, fun p => by cases p with | infty => exact h2 | coe s => exact h1 s⟩,
     fun ⟨N, h⟩ => ⟨N, fun s => h s, h OnePoint.infty⟩⟩
  have hsubadd : ∀ (p : OnePoint S) {B A : Set S}, MeasurableSet B → MeasurableSet A → A ⊆ B →
      ∀ m₀ m₁ : ℕ, onePointMult (μ.restrict A) p ≤ (m₀ : ℕ∞) →
        onePointMult (μ.restrict (B \ A)) p ≤ (m₁ : ℕ∞) →
        onePointMult (μ.restrict B) p ≤ ((m₀ + m₁ : ℕ) : ℕ∞) := by
    intro p B A hBm hAm hAB m₀ m₁ hm₀ hm₁
    by_contra hgt
    have hge : ((m₀ + m₁ + 1 : ℕ) : ℕ∞) ≤ onePointMult (μ.restrict B) p := by
      cases hc : onePointMult (μ.restrict B) p with
      | top => exact le_top
      | coe k =>
        rw [hc] at hgt
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
    obtain ⟨F, hFm, hFd, hFpos⟩ := (le_onePointMult_iff (μ.restrict B) p _).mp hge
    let acc (C : Set S) (j : Fin (m₀ + m₁ + 1)) : Prop :=
      ∀ W : Set (OnePoint S), IsOpen W → p ∈ W →
        0 < μ.restrict C (F j ∩ ((↑) : S → OnePoint S) ⁻¹' W)
    classical
    let J₀ : Finset (Fin (m₀ + m₁ + 1)) := Finset.univ.filter (acc A)
    let J₁ : Finset (Fin (m₀ + m₁ + 1)) := Finset.univ.filter (acc (B \ A))
    have hcard_le : ∀ (C : Set S) (m : ℕ), onePointMult (μ.restrict C) p ≤ (m : ℕ∞) →
        (Finset.univ.filter (acc C)).card ≤ m := fun C m hm => by
      set J := Finset.univ.filter (acc C)
      let eqv : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
      have hmult : hasOnePointMultAtLeast (μ.restrict C) p J.card :=
        ⟨fun i => F (eqv i).1, fun i => hFm (eqv i).1,
          fun i j hij => hFd fun h => hij (eqv.injective (Subtype.ext h)),
          fun i W hW hp => (Finset.mem_filter.mp (eqv i).2).2 W hW hp⟩
      exact_mod_cast ((le_onePointMult_iff (μ.restrict C) p J.card).mpr hmult).trans hm
    have hlt_card : (J₀ ∪ J₁).card < Fintype.card (Fin (m₀ + m₁ + 1)) := by
      have h0 : J₀.card ≤ m₀ := hcard_le A m₀ hm₀
      have h1 : J₁.card ≤ m₁ := hcard_le (B \ A) m₁ hm₁
      have hu := Finset.card_union_le J₀ J₁
      rw [Fintype.card_fin]; omega
    obtain ⟨j, hj⟩ : ∃ j : Fin (m₀ + m₁ + 1), j ∉ J₀ ∪ J₁ := by
      by_contra hall
      have hsub : (Finset.univ : Finset (Fin (m₀ + m₁ + 1))) ⊆ J₀ ∪ J₁ :=
        fun j _ => not_not.mp fun h => hall ⟨j, h⟩
      exact (not_le_of_gt hlt_card) (by simpa using Finset.card_le_card hsub)
    have hj₀ : ¬ acc A j :=
      fun h => hj (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    have hj₁ : ¬ acc (B \ A) j :=
      fun h => hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    obtain ⟨W₀, hW₀, hp₀, hz₀⟩ : ∃ W₀, IsOpen W₀ ∧ p ∈ W₀ ∧
        μ.restrict A (F j ∩ ((↑) : S → OnePoint S) ⁻¹' W₀) = 0 := by
      by_contra hall
      exact hj₀ fun W hW hp => pos_iff_ne_zero.mpr fun h0 => hall ⟨W, hW, hp, h0⟩
    obtain ⟨W₁, hW₁, hp₁, hz₁⟩ : ∃ W₁, IsOpen W₁ ∧ p ∈ W₁ ∧
        μ.restrict (B \ A) (F j ∩ ((↑) : S → OnePoint S) ⁻¹' W₁) = 0 := by
      by_contra hall
      exact hj₁ fun W hW hp => pos_iff_ne_zero.mpr fun h0 => hall ⟨W, hW, hp, h0⟩
    let W := W₀ ∩ W₁
    have hpos := hFpos j W (hW₀.inter hW₁) ⟨hp₀, hp₁⟩
    rw [Measure.restrict_apply' hBm] at hpos
    rw [Measure.restrict_apply' hAm] at hz₀
    rw [Measure.restrict_apply' (hBm.diff hAm)] at hz₁
    have hinc : (F j ∩ ((↑) : S → OnePoint S) ⁻¹' W) ∩ B ⊆
        ((F j ∩ ((↑) : S → OnePoint S) ⁻¹' W₀) ∩ A) ∪
        ((F j ∩ ((↑) : S → OnePoint S) ⁻¹' W₁) ∩ (B \ A)) := by
      intro s ⟨⟨hsF, hs₀, hs₁⟩, hsB⟩
      by_cases hsA : s ∈ A
      · exact Or.inl ⟨⟨hsF, hs₀⟩, hsA⟩
      · exact Or.inr ⟨⟨hsF, hs₁⟩, hsB, hsA⟩
    have h0 : μ ((F j ∩ ((↑) : S → OnePoint S) ⁻¹' W) ∩ B) = 0 :=
      le_antisymm ((measure_mono hinc).trans
        ((measure_union_le _ _).trans (by rw [hz₀, hz₁, add_zero]))) bot_le
    exact hpos.ne' h0
  tfae_have 2 → 3 := by
    rintro ⟨N, hNs, hNi⟩ ⟨D, hDm, hDd, hcase⟩
    rcases hcase with ⟨s, hs⟩ | hi
    · have hm : HasMultiplicityAtLeast μ s (N + 1) :=
        ⟨fun j => D j.1, fun j => hDm j.1, fun i j h => hDd (Fin.val_ne_of_ne h),
          fun j U hU hsU => hs j.1 U hU hsU⟩
      have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) :=
        (((le_onePointMult_iff μ (s : OnePoint S) (N + 1)).mpr
          ((hasOnePointMultAtLeast_coe μ s (N + 1)).mpr hm)).trans (hNs s))
      exact (not_le_of_gt (Nat.lt_succ_self N)) (by exact_mod_cast hle)
    · have hm : HasInftyMultiplicityAtLeast μ (N + 1) :=
        ⟨fun j => D j.1, fun j => hDm j.1, fun i j h => hDd (Fin.val_ne_of_ne h),
          fun j L hL => hi j.1 L hL⟩
      have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) :=
        (((le_onePointMult_iff μ OnePoint.infty (N + 1)).mpr
          ((hasOnePointMultAtLeast_infty μ (N + 1)).mpr hm)).trans hNi)
      exact (not_le_of_gt (Nat.lt_succ_self N)) (by exact_mod_cast hle)
  tfae_have 3 → 1 := by
    intro hno
    rw [hfin_iff]
    intro p
    by_contra htop
    have hp_top : onePointMult μ p = ⊤ := top_unique (not_lt.mp htop)
    have hsplit : ∀ B : Set S, MeasurableSet B → onePointMult (μ.restrict B) p = ⊤ →
        ∃ D : Set S, MeasurableSet D ∧ D ⊆ B ∧
          (∀ W : Set (OnePoint S), IsOpen W → p ∈ W → 0 < μ (D ∩ ((↑) : S → OnePoint S) ⁻¹' W)) ∧
          onePointMult (μ.restrict (B \ D)) p = ⊤ := fun B hBm hBtop => by
      obtain ⟨E, hEm, hEd, hEpos⟩ :=
        (le_onePointMult_iff (μ.restrict B) p 2).mp (by rw [hBtop]; exact le_top)
      let A₀ : Set S := B ∩ E 0
      have hA₀m : MeasurableSet A₀ := hBm.inter (hEm 0)
      have hA₀_pos : ∀ W, IsOpen W → p ∈ W → 0 < μ (A₀ ∩ ((↑) : S → OnePoint S) ⁻¹' W) :=
        fun W hW hp => by
          have h := hEpos 0 W hW hp
          rw [Measure.restrict_apply' hBm] at h
          have heq : (E 0 ∩ ((↑) : S → OnePoint S) ⁻¹' W) ∩ B =
              A₀ ∩ ((↑) : S → OnePoint S) ⁻¹' W := by ext s; simp [A₀]; tauto
          rwa [heq] at h
      have hA₁_pos : ∀ W, IsOpen W → p ∈ W → 0 < μ ((B \ A₀) ∩ ((↑) : S → OnePoint S) ⁻¹' W) :=
        fun W hW hp => by
          have h := hEpos 1 W hW hp
          rw [Measure.restrict_apply' hBm] at h
          refine h.trans_le (measure_mono fun s ⟨⟨hs₁, hsW⟩, hsB⟩ =>
            ⟨⟨hsB, fun ⟨_, hs₀⟩ => Set.disjoint_left.mp (hEd Fin.zero_ne_one) hs₀ hs₁⟩, hsW⟩)
      by_cases h1 : onePointMult (μ.restrict (B \ A₀)) p = ⊤
      · exact ⟨A₀, hA₀m, Set.inter_subset_left, hA₀_pos, h1⟩
      · have h0 : onePointMult (μ.restrict A₀) p = ⊤ := by
          by_contra h0
          cases hc₀ : onePointMult (μ.restrict A₀) p with
          | top => exact h0 hc₀
          | coe m₀ =>
            cases hc₁ : onePointMult (μ.restrict (B \ A₀)) p with
            | top => exact h1 hc₁
            | coe m₁ =>
              have hle := hsubadd p hBm hA₀m Set.inter_subset_left m₀ m₁
                (by rw [hc₀]) (by rw [hc₁])
              rw [hBtop] at hle
              exact ENat.natCast_ne_top _ (top_unique hle)
        have hdiff : B \ (B \ A₀) = A₀ := Set.sdiff_sdiff_cancel_left Set.inter_subset_left
        exact ⟨B \ A₀, hBm.diff hA₀m, Set.sdiff_subset, hA₁_pos, by rwa [hdiff]⟩
    let step : ℕ → {B : Set S // MeasurableSet B ∧ onePointMult (μ.restrict B) p = ⊤} :=
      Nat.rec ⟨Set.univ, MeasurableSet.univ, by simpa using hp_top⟩ fun _ prev =>
        let ch := hsplit prev.1 prev.2.1 prev.2.2
        ⟨prev.1 \ ch.choose, prev.2.1.diff ch.choose_spec.1, ch.choose_spec.2.2.2⟩
    let D (k : ℕ) : Set S := (hsplit (step k).1 (step k).2.1 (step k).2.2).choose
    have hDm : ∀ k, MeasurableSet (D k) := fun k =>
      (hsplit (step k).1 (step k).2.1 (step k).2.2).choose_spec.1
    have hDsub : ∀ k, D k ⊆ (step k).1 := fun k =>
      (hsplit (step k).1 (step k).2.1 (step k).2.2).choose_spec.2.1
    have hDpos : ∀ k W, IsOpen W → p ∈ W → 0 < μ (D k ∩ ((↑) : S → OnePoint S) ⁻¹' W) :=
      fun k => (hsplit (step k).1 (step k).2.1 (step k).2.2).choose_spec.2.2.1
    have hstep_mono : ∀ {i j : ℕ}, i ≤ j → (step j).1 ⊆ (step i).1 := by
      intro i j hij; induction hij with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact Set.sdiff_subset.trans ih
    have hDd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
      have hlt : ∀ {i j : ℕ}, i < j → Disjoint (D i) (D j) := fun {i j} hij =>
        Set.disjoint_left.mpr fun s hsi hsj =>
          ((hstep_mono (Nat.succ_le_of_lt hij) (hDsub j hsj)).2) hsi
      exact fun i j hij => (lt_or_gt_of_ne hij).elim hlt fun h => (hlt h).symm
    refine hno ⟨D, hDm, hDd, ?_⟩
    cases p with
    | coe s =>
      refine Or.inl ⟨s, fun k U hU hsU => ?_⟩
      have hpre : ((↑) : S → OnePoint S) ⁻¹' (((↑) : S → OnePoint S) '' U) = U :=
        Set.preimage_image_eq U OnePoint.coe_injective
      rw [← hpre]
      exact hDpos k _ (OnePoint.isOpenEmbedding_coe.isOpenMap U hU) ⟨s, hsU, rfl⟩
    | infty =>
      refine Or.inr fun k L hL => ?_
      let W : Set (OnePoint S) := (((↑) : S → OnePoint S) '' L)ᶜ
      have hpre : ((↑) : S → OnePoint S) ⁻¹' W = Lᶜ := by
        ext x; simp [W]
      change 0 < μ (D k ∩ Lᶜ); rw [← hpre]
      exact hDpos k W (hL.image OnePoint.continuous_coe).isClosed.isOpen_compl
        (by rintro ⟨x, _, hx⟩; exact nomatch hx)
  tfae_have 1 → 2 := by
    intro hfin
    rw [hfin_iff] at hfin
    rw [hbdd_iff]
    by_contra hunbdd
    have hfor : ∀ N : ℕ, ∃ q : OnePoint S, hasOnePointMultAtLeast μ q N := fun N => by
      by_contra hno
      refine hunbdd ⟨N, fun q => ?_⟩
      by_contra hgt
      have hge : ((N + 1 : ℕ) : ℕ∞) ≤ onePointMult μ q := by
        cases hc : onePointMult μ q with
        | top => exact le_top
        | coe k =>
          rw [hc] at hgt
          exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
      exact hno ⟨q, hasOnePointMultAtLeast_mono μ q (Nat.le_succ N)
        ((le_onePointMult_iff μ q (N + 1)).mp hge)⟩
    obtain ⟨pStar, hpStar⟩ : ∃ pStar : OnePoint S,
        ∀ W : Set (OnePoint S), IsOpen W → pStar ∈ W →
          ∀ N : ℕ, ∃ q ∈ W, hasOnePointMultAtLeast μ q N := by
      by_contra hall
      have hloc : ∀ p : OnePoint S, ∃ (W : Set (OnePoint S)) (N : ℕ),
          IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, ¬ hasOnePointMultAtLeast μ q N := fun p => by
        by_contra hno
        exact hall ⟨p, fun W hW hp N => by
          by_contra hn; exact hno ⟨W, N, hW, hp, fun q hq h => hn ⟨q, hq, h⟩⟩⟩
      choose W N hWo hpW hWN using hloc
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
        fun p _ => Set.mem_iUnion.mpr ⟨p, hpW p⟩
      let M : ℕ := t.sup N
      obtain ⟨q, hqM⟩ := hfor M
      obtain ⟨p, hp, hqW⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q))
      exact hWN p q hqW (hasOnePointMultAtLeast_mono μ q (Finset.le_sup hp) hqM)
    obtain ⟨mStar, hmStar⟩ : ∃ m : ℕ, onePointMult μ pStar = (m : ℕ∞) := by
      cases hc : onePointMult μ pStar with
      | top => exact absurd (hc ▸ hfin pStar) (lt_irrefl ⊤)
      | coe m => exact ⟨m, rfl⟩
    have hstep : ∀ (r : ℕ) (W : Set (OnePoint S)), IsOpen W → pStar ∈ W →
        ∃ (q : OnePoint S) (U W' : Set (OnePoint S)),
          hasOnePointMultAtLeast μ q (r + 1) ∧ IsOpen U ∧ q ∈ U ∧ U ⊆ W ∧
          IsOpen W' ∧ pStar ∈ W' ∧ W' ⊆ W ∧ Disjoint U W' := fun r W hW hpW => by
      obtain ⟨q, hqW, hqm⟩ := hpStar W hW hpW (max (r + 1) (mStar + 1))
      have hqne : q ≠ pStar := fun heq => by
        subst heq
        have hle : ((mStar + 1 : ℕ) : ℕ∞) ≤ (mStar : ℕ∞) :=
          hmStar ▸ (le_onePointMult_iff μ q (mStar + 1)).mpr
            (hasOnePointMultAtLeast_mono μ q (le_max_right _ _) hqm)
        exact (not_le_of_gt (Nat.lt_succ_self mStar)) (by exact_mod_cast hle)
      obtain ⟨A, B, hAo, hBo, hqA, hpB, hdisj⟩ := t2_separation hqne
      exact ⟨q, A ∩ W, B ∩ W, hasOnePointMultAtLeast_mono μ q (le_max_left _ _) hqm,
        hAo.inter hW, ⟨hqA, hqW⟩, Set.inter_subset_right,
        hBo.inter hW, ⟨hpB, hpW⟩, Set.inter_subset_right,
        hdisj.mono Set.inter_subset_left Set.inter_subset_left⟩
    let Wseq : ℕ → {W : Set (OnePoint S) // IsOpen W ∧ pStar ∈ W} :=
      Nat.rec ⟨Set.univ, isOpen_univ, Set.mem_univ pStar⟩ fun r prev =>
        let ch := hstep r prev.1 prev.2.1 prev.2.2
        let W' := ch.choose_spec.choose_spec.choose
        have hs := ch.choose_spec.choose_spec.choose_spec
        ⟨W', hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
    let pSeq (r : ℕ) : OnePoint S := (hstep r (Wseq r).1 (Wseq r).2.1 (Wseq r).2.2).choose
    let Useq (r : ℕ) : Set (OnePoint S) :=
      (hstep r (Wseq r).1 (Wseq r).2.1 (Wseq r).2.2).choose_spec.choose
    have hspec : ∀ r : ℕ, hasOnePointMultAtLeast μ (pSeq r) (r + 1) ∧
        IsOpen (Useq r) ∧ pSeq r ∈ Useq r ∧ Useq r ⊆ (Wseq r).1 ∧
        (Wseq (r + 1)).1 ⊆ (Wseq r).1 ∧ Disjoint (Useq r) (Wseq (r + 1)).1 := fun r => by
      have hs := (hstep r (Wseq r).1 (Wseq r).2.1 (Wseq r).2.2).choose_spec.choose_spec.choose_spec
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
    have hWmono : ∀ {a b : ℕ}, a ≤ b → (Wseq b).1 ⊆ (Wseq a).1 := by
      intro a b hab; induction hab with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact (hspec _).2.2.2.2.1.trans ih
    have hUdisj : Pairwise (fun a b => Disjoint (Useq a) (Useq b)) := by
      have hlt : ∀ {a b : ℕ}, a < b → Disjoint (Useq a) (Useq b) := fun {a b} hab =>
        (hspec a).2.2.2.2.2.mono_right ((hspec b).2.2.2.1.trans (hWmono (Nat.succ_le_of_lt hab)))
      exact fun a b hab => (lt_or_gt_of_ne hab).elim hlt fun h => (hlt h).symm
    choose F hFm hFd hFpos using fun r => (hspec r).1
    let E (r : ℕ) (j : Fin (r + 1)) : Set S := F r j ∩ ((↑) : S → OnePoint S) ⁻¹' Useq r
    let D (k : ℕ) : Set S := ⋃ (r : ℕ) (h : k < r + 1), E r ⟨k, h⟩
    have hDm : ∀ k, MeasurableSet (D k) := fun k =>
      MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun h =>
        (hFm r ⟨k, h⟩).inter (((hspec r).2.1.preimage OnePoint.continuous_coe).measurableSet)
    have hDd : Pairwise (fun i j => Disjoint (D i) (D j)) := fun i j hij =>
      Set.disjoint_left.mpr fun s hsi hsj => by
        obtain ⟨r₁, hr₁'⟩ := Set.mem_iUnion.mp hsi
        obtain ⟨hr₁, h₁, hu₁⟩ := Set.mem_iUnion.mp hr₁'
        obtain ⟨r₂, hr₂'⟩ := Set.mem_iUnion.mp hsj
        obtain ⟨hr₂, h₂, hu₂⟩ := Set.mem_iUnion.mp hr₂'
        have hreq : r₁ = r₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hUdisj hne) hu₁ hu₂
        subst hreq
        exact Set.disjoint_left.mp
          (@hFd r₁ ⟨i, hr₁⟩ ⟨j, hr₂⟩ (fun h => hij (congrArg Fin.val h))) h₁ h₂
    obtain ⟨pLim, hpLim⟩ := @exists_clusterPt_of_compactSpace (OnePoint S) _ _
      (map pSeq atTop) Filter.map_neBot
    have hDacc : ∀ (k : ℕ) (W : Set (OnePoint S)), IsOpen W → pLim ∈ W →
        0 < μ (D k ∩ ((↑) : S → OnePoint S) ⁻¹' W) := fun k W hW hpW => by
      have hfreq : ∃ᶠ r in atTop, pSeq r ∈ W := by
        rw [Filter.Frequently]
        intro hev
        have hmem : Wᶜ ∈ map pSeq atTop := hev
        exact hpLim.ne (Filter.empty_mem_iff_bot.mp
          (Set.inter_compl_self W ▸ Filter.inter_mem_inf (hW.mem_nhds hpW) hmem))
      obtain ⟨r, hrW, hrk⟩ := (hfreq.and_eventually (eventually_ge_atTop k)).exists
      have hlt : k < r + 1 := Nat.lt_succ_of_le hrk
      have hpos := hFpos r ⟨k, hlt⟩ (Useq r ∩ W) ((hspec r).2.1.inter hW) ⟨(hspec r).2.2.1, hrW⟩
      refine hpos.trans_le (measure_mono fun s ⟨hsF, hsU, hsW⟩ =>
        ⟨Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hlt, hsF, hsU⟩⟩, hsW⟩)
    cases hc : onePointMult μ pLim with
    | top => exact absurd (hc ▸ hfin pLim) (lt_irrefl ⊤)
    | coe m =>
      have hmult : hasOnePointMultAtLeast μ pLim (m + 1) :=
        ⟨fun j => D j.1, fun j => hDm j.1, fun i j h => hDd (Fin.val_ne_of_ne h),
          fun j W hW hp => hDacc j.1 W hW hp⟩
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) :=
        hc ▸ (le_onePointMult_iff μ pLim (m + 1)).mpr hmult
      exact (not_le_of_gt (Nat.lt_succ_self m)) (by exact_mod_cast hle)
  tfae_finish

/-- **Theorem 9 (Complete characterization of strict flatness of `L_∞(S, μ)` over `C_0(S)` —
resolution of MathOverflow Question 461210 and the topological flatness classification in
`arXiv:2203.09765v1`, Section 3.3, Table 2).** For any locally compact Hausdorff space `S` and any
finite regular Borel measure `μ` on `S`, the following seven conditions are equivalent:
1. `L_∞(S, μ)` is strictly flat over `C_0(S)` (against contractive right Banach `C_0(S)`-modules);
2. `L_∞(S, μ)` is strictly flat over `C_0(S)` (against all bounded right Banach `C_0(S)`-modules);
3. the dual right Banach `C_0(S)`-module `L_∞(S, μ)*` is strictly injective;
4. `m_μ(s) < ∞` for every `s ∈ S` and `m_μ(∞) < ∞`;
5. there exists `N ∈ ℕ` with `m_μ(s) ≤ N` for every `s ∈ S` and `m_μ(∞) ≤ N`;
6. every fiber of the canonical map `linftySpectrum μ → S⁺` is finite;
7. the fiber cardinalities of `linftySpectrum μ → S⁺` are uniformly bounded by some `N ∈ ℕ`. -/
theorem mathoverflow_461210 {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] :
    [IsStrictlyFlat (c0LinftyAction μ),
     IsStrictlyFlatBounded (c0LinftyAction μ),
     IsStrictlyInjectiveDual (c0LinftyAction μ),
     (∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤,
     ∃ N : ℕ, (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
       essentialMultiplicityAtInfty μ ≤ (N : ℕ∞),
     ∀ p : OnePoint S, (linftyGelfandFiber μ p).Finite,
     ∃ N : ℕ, ∀ p : OnePoint S, (linftyGelfandFiber μ p).encard ≤ (N : ℕ∞)].TFAE := by
  obtain ⟨hms, hmi, _, _⟩ := essentialMultiplicity_eq_gelfandFiber_encard μ
  have hfib_eq : ∀ p : OnePoint S, (linftyGelfandFiber μ p).encard = onePointMult μ p := fun p => by
    cases p with
    | infty => exact hmi.symm
    | coe s => exact (hms s).symm
  have h46 : ((∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤) ↔
      ∀ p : OnePoint S, (linftyGelfandFiber μ p).Finite := by
    simp_rw [← Set.encard_lt_top_iff, hfib_eq]
    exact ⟨fun ⟨h1, h2⟩ p => by cases p with | infty => exact h2 | coe s => exact h1 s,
      fun h => ⟨fun s => h s, h OnePoint.infty⟩⟩
  have h57 : (∃ N : ℕ, (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
      essentialMultiplicityAtInfty μ ≤ (N : ℕ∞)) ↔
      ∃ N : ℕ, ∀ p : OnePoint S, (linftyGelfandFiber μ p).encard ≤ (N : ℕ∞) := by
    simp_rw [hfib_eq]
    exact ⟨fun ⟨N, h1, h2⟩ =>
        ⟨N, fun p => by cases p with | infty => exact h2 | coe s => exact h1 s⟩,
      fun ⟨N, h⟩ => ⟨N, fun s => h s, h OnePoint.infty⟩⟩
  have h45 : ((∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤) ↔
      ∃ N : ℕ, (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
        essentialMultiplicityAtInfty μ ≤ (N : ℕ∞) :=
    (essentialMultiplicity_automatic_uniform_bound μ).out 0 1
  rcases eq_or_ne μ 0 with rfl | hμ
  · have hzero : ∀ g : Lp ℂ ∞ (0 : Measure S), g = 0 := fun g =>
      Lp.ext_iff.mpr (by rw [Filter.EventuallyEq, ae_iff]; simp)
    have hnorm0 : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
        (actX : X → C₀(S, ℂ) → X) (t : TensorProduct ℂ X (Lp ℂ ∞ (0 : Measure S))),
        modProjTensorNorm actX (c0LinftyAction 0) t = 0 := fun actX t => by
      have ht0 : t = 0 := TensorProduct.induction_on t rfl
        (fun x g => by rw [hzero g, TensorProduct.tmul_zero])
        (fun _ _ e₁ e₂ => by rw [e₁, e₂, add_zero])
      rw [ht0]
      refine le_antisymm ?_ (modProjTensorNorm_nonneg _ _ _)
      exact (csInf_le (modProjSet_bddBelow _ _ _) ⟨0, Submodule.zero_mem _, rfl⟩).trans
        ((csInf_le (projRepSet_bddBelow _ _ _)
          ⟨0, Fin.elim0, Fin.elim0, by simp, rfl⟩).trans_eq (by simp))
    have hsfb : IsStrictlyFlatBounded (c0LinftyAction (0 : Measure S)) := by
      intro X _ _ _ actX _ Y _ _ _ actY _ ξ hξ _ TX _ _ ιX hTX TY _ _ ιY hTY
      obtain ⟨op, hopt, _⟩ :=
        lift_op_on_tensors (actF := c0LinftyAction (0 : Measure S)) hξ hTX hTY
      have htmul : ∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) =
          ιY (TensorProduct.tmul ℂ (ξ x) z) := fun x z => hopt _
      refine ⟨op, 1, htmul, zero_lt_one, fun u => hTX.2.1.induction_on u
        (isClosed_le (continuous_const.mul continuous_norm)
          (continuous_norm.comp op.continuous)) fun t => ?_⟩
      rw [hTX.2.2, hnorm0, mul_zero]; exact norm_nonneg _
    have hsf : IsStrictlyFlat (c0LinftyAction (0 : Measure S)) :=
      fun X _ _ _ actX hX Y _ _ _ actY hY =>
        hsfb X actX ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, 1, zero_le_one,
          fun x a => by simpa only [one_mul] using hX.2.2.2.2.2 x a⟩
          Y actY ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2.1, 1, zero_le_one,
            fun y a => by simpa only [one_mul] using hY.2.2.2.2.2 y a⟩
    have hsid : IsStrictlyInjectiveDual (c0LinftyAction (0 : Measure S)) :=
      (strictlyFlat_iff_dual_strictlyInjective (c0Linfty_isLeftBanachModule 0)).1.mp hsf
    have h7 : ∃ N : ℕ, ∀ p : OnePoint S,
        (linftyGelfandFiber (0 : Measure S) p).encard ≤ (N : ℕ∞) := by
      refine ⟨0, fun p => ?_⟩
      have hf0 : linftyGelfandFiber (0 : Measure S) p = ∅ := by
        ext φ; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hφ0, _⟩, _⟩
        exact hφ0 (ContinuousLinearMap.ext fun g => by rw [hzero g, map_zero]; rfl)
      simp [hf0]
    have h5 := h57.mpr h7
    have h4 := h45.mpr h5
    have h6 := h46.mp h4
    tfae_have 1 ↔ 2 := ⟨fun _ => hsfb, fun _ => hsf⟩
    tfae_have 1 ↔ 3 := ⟨fun _ => hsid, fun _ => hsf⟩
    tfae_have 1 ↔ 4 := ⟨fun _ => h4, fun _ => hsf⟩
    tfae_have 4 ↔ 5 := h45
    tfae_have 4 ↔ 6 := h46
    tfae_have 5 ↔ 7 := h57
    tfae_finish
  · have _ : NeZero μ := ⟨hμ⟩
    have htr := leftModule_isometry_transfer (c0Linfty_isLeftBanachModule μ)
      (c0Pullback_isLeftBanachModule (gelfandProj μ)) (linftyGelfandIso μ)
      (linftyGelfandIso_intertwines μ)
    have hcm := (continuousMap_strictlyFlat_iff_boundedFibers (gelfandProj μ)).1
    have h7' : (∃ N : ℕ, ∀ p : OnePoint S, (gelfandProj μ ⁻¹' {p}).encard ≤ (N : ℕ∞)) ↔
        ∃ N : ℕ, ∀ p : OnePoint S, (linftyGelfandFiber μ p).encard ≤ (N : ℕ∞) := by
      simp_rw [gelfandFiber_encard_eq μ]
    tfae_have 1 ↔ 2 := htr.1.trans ((hcm.out 0 1).trans htr.2.1.symm)
    tfae_have 1 ↔ 3 := htr.1.trans ((hcm.out 0 2).trans htr.2.2.2.1.symm)
    tfae_have 1 ↔ 7 := htr.1.trans ((hcm.out 0 3).trans h7')
    tfae_have 5 ↔ 7 := h57
    tfae_have 4 ↔ 5 := h45
    tfae_have 4 ↔ 6 := h46
    tfae_finish

/-- **Theorem 10 (Intrinsic criterion for strict flatness of `L_∞(S, μ)` over `C_0(S)`).**
For any locally compact Hausdorff space `S` and any finite regular Borel measure `μ` on `S`, the
left Banach `C_0(S)`-module `L_∞(S, μ)` is strictly flat if and only if `m_μ(s) < ∞` for every
`s ∈ S` and `m_μ(∞) < ∞`. -/
theorem linfty_strictlyFlat_iff {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] :
    IsStrictlyFlat (c0LinftyAction μ) ↔
      (∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤ :=
  (mathoverflow_461210 μ).out 0 3

/-- **Theorem 11 (Sharp quantitative strict-injectivity constant bounds for `L_∞(S, μ)*`).**
If `N = max(sup_{s ∈ S} m_μ(s), m_μ(∞))` satisfies `1 ≤ N < ∞`, then
`√(N² / (2N - 1)) ≤ γ_ℂ(N) ≤ inj_{C_0(S)}(L_∞(S, μ)*) ≤ 3 N`, improved to `≤ N` when `supp(μ)` is
compact and bounded below by `max(2, γ_ℂ(N))` when `supp(μ)` is non-compact. -/
theorem linfty_strictInjectivityConst_bounds {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] {N : ℕ} (hN : 1 ≤ N)
    (hupper : (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
      essentialMultiplicityAtInfty μ ≤ (N : ℕ∞))
    (hattain : (∃ s : S, (N : ℕ∞) ≤ essentialMultiplicity μ s) ∨
      (N : ℕ∞) ≤ essentialMultiplicityAtInfty μ) :
    Real.sqrt ((N : ℝ) ^ 2 / (2 * (N : ℝ) - 1)) ≤ rutovitzConst N ∧
    rutovitzConst N ≤ dualStrictInjectivityConst (c0LinftyAction μ) ∧
    dualStrictInjectivityConst (c0LinftyAction μ) ≤ 3 * (N : ℝ) ∧
    (IsCompact μ.support → dualStrictInjectivityConst (c0LinftyAction μ) ≤ (N : ℝ)) ∧
    (¬ IsCompact μ.support →
      max 2 (rutovitzConst N) ≤ dualStrictInjectivityConst (c0LinftyAction μ)) := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h1 : ((1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := by exact_mod_cast hN
    rcases hattain with ⟨s, hs⟩ | hi
    · obtain ⟨E, _, _, hpos⟩ :=
        (hasOnePointMultAtLeast_coe 0 s 1).mp
          ((le_onePointMult_iff 0 (s : OnePoint S) 1).mp (h1.trans hs))
      simpa using hpos 0 Set.univ isOpen_univ (Set.mem_univ s)
    · obtain ⟨E, _, _, hpos⟩ := (hasOnePointMultAtLeast_infty 0 1).mp
        ((le_onePointMult_iff 0 (OnePoint.infty : OnePoint S) 1).mp (h1.trans hi))
      simpa using hpos 0 ∅ isCompact_empty
  have _ : NeZero μ := ⟨hμ⟩
  have hneS : Nonempty S := by
    by_contra hemp
    have _ : IsEmpty S := not_nonempty_iff.mp hemp
    exact hμ (Measure.ext fun E _ => by
      rw [Set.eq_empty_of_isEmpty E, measure_empty, Measure.coe_zero, Pi.zero_apply])
  obtain ⟨hms, hmi, _, hinf0⟩ := essentialMultiplicity_eq_gelfandFiber_encard μ
  have htr := leftModule_isometry_transfer (c0Linfty_isLeftBanachModule μ)
    (c0Pullback_isLeftBanachModule (gelfandProj μ)) (linftyGelfandIso μ)
    (linftyGelfandIso_intertwines μ)
  have hcm := continuousMap_strictlyFlat_iff_boundedFibers (gelfandProj μ)
  have hfib : ∀ p : OnePoint S, (gelfandProj μ ⁻¹' {p}).encard ≤ (N : ℕ∞) := fun p => by
    rw [gelfandFiber_encard_eq μ p]
    cases p with
    | infty => rw [← hmi]; exact hupper.2
    | coe s => rw [← hms s]; exact hupper.1 s
  have hflat : IsStrictlyFlat (c0PullbackAction (gelfandProj μ)) :=
    (hcm.1.out 0 3).mpr (by exact ⟨N, hfib⟩)
  have hexp : ∃ p : OnePoint S, (N : ℕ∞) ≤ (gelfandProj μ ⁻¹' {p}).encard := by
    rcases hattain with ⟨s, hs⟩ | hi
    · exact ⟨s, by rwa [gelfandFiber_encard_eq μ s, ← hms s]⟩
    · exact ⟨OnePoint.infty, by rwa [gelfandFiber_encard_eq μ OnePoint.infty, ← hmi]⟩
  have hrut := hcm.2.2.1 N hexp hflat
  have hup := hcm.2.1 N hfib
  rw [htr.2.2.2.2.2]
  refine ⟨(rutovitzConst_values_and_bounds.2.2.2.2 N hN).1, hrut, hup.1, fun hK => hup.2 ?_,
    fun hnK => max_le (hcm.2.2.2 hneS ?_ hflat) hrut⟩
  · rintro ⟨ω, hω⟩
    have h0 : (gelfandProj μ ⁻¹' {OnePoint.infty}).encard = 0 := by
      rw [gelfandFiber_encard_eq μ, ← hmi]; exact hinf0.mpr hK
    have hne : (gelfandProj μ ⁻¹' {OnePoint.infty}).Nonempty := ⟨ω, hω⟩
    exact hne.ne_empty (Set.encard_eq_zero.mp h0)
  · have hne0 : (gelfandProj μ ⁻¹' {OnePoint.infty}).encard ≠ 0 := by
      rw [gelfandFiber_encard_eq μ, ← hmi]; exact mt hinf0.mp hnK
    obtain ⟨ω, hω⟩ := Set.nonempty_iff_ne_empty.mpr fun he => hne0 (Set.encard_eq_zero.mpr he)
    exact ⟨ω, hω⟩

/-- **Theorem 12 (Complete characterization of metric flatness of `L_∞(S, μ)` over `C_0(S)` —
resolution of the open metric flatness classification in `arXiv:2203.09765v1`, Section 3.3,
Table 1).** For any locally compact Hausdorff space `S` and any nonzero finite regular Borel measure
`μ` on `S`, the following four conditions are equivalent:
1. `L_∞(S, μ)` is metrically flat over `C_0(S)`;
2. the dual right Banach `C_0(S)`-module `L_∞(S, μ)*` is metrically injective;
3. `supp(μ)` is compact and `m_μ(s) ≤ 1` for every `s ∈ S`;
4. `supp(μ)` is compact and every `g ∈ L_∞(S, μ)` agrees `μ`-almost everywhere with a function
   `f ∈ C_0(S)` satisfying `‖f‖ = ‖g‖` (equivalently, restriction yields a surjective isometric
   identification `C(supp(μ)) ≅ L_∞(S, μ)`). -/
theorem linfty_metricallyFlat_iff {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] (hμ : μ ≠ 0) :
    [IsMetricallyFlat (c0LinftyAction μ),
     IsMetricallyInjectiveDual (c0LinftyAction μ),
     IsCompact μ.support ∧ ∀ s : S, essentialMultiplicity μ s ≤ 1,
     IsCompact μ.support ∧ ∀ g : Lp ℂ ∞ μ, ∃ f : C₀(S, ℂ),
       ‖f‖ = ‖g‖ ∧ (f : S → ℂ) =ᵐ[μ] g].TFAE := by
  have _ : NeZero μ := ⟨hμ⟩
  have hF := c0Linfty_isLeftBanachModule μ
  have hneS : Nonempty S := by
    by_contra hemp
    have _ : IsEmpty S := not_nonempty_iff.mp hemp
    exact hμ (Measure.ext fun E _ => by
      rw [Set.eq_empty_of_isEmpty E, measure_empty, Measure.coe_zero, Pi.zero_apply])
  obtain ⟨hms, hmi, hms0, hinf0⟩ := essentialMultiplicity_eq_gelfandFiber_encard μ
  have htr := leftModule_isometry_transfer hF
    (c0Pullback_isLeftBanachModule (gelfandProj μ)) (linftyGelfandIso μ)
    (linftyGelfandIso_intertwines μ)
  have hcm := continuousMap_strictlyFlat_iff_boundedFibers (gelfandProj μ)
  tfae_have 1 ↔ 2 := (metricallyFlat_iff_dual_metricallyInjective hF).1
  tfae_have 2 → 3 := by
    rintro ⟨actR, hdual, hR, hminj⟩
    rw [← dualAct_unique (dualAct_isDual hF) hdual] at hminj
    have hcle1 : dualStrictInjectivityConst (c0LinftyAction μ) ≤ 1 := by
      rw [dualStrictInjectivityConst_eq hF]
      exact csInf_le ⟨0, fun _ (hC : IsStrictlyInjectiveWith (dualAct hF) _) => hC.1⟩ hminj
    have hsid : IsStrictlyInjectiveDual (c0LinftyAction μ) :=
      ⟨dualAct hF, dualAct_isDual hF, dualAct_isRightBanachModule hF,
        fun X _ _ _ aX hX Y _ _ _ aY hY ξ hξ hi φ hφ =>
          let ⟨ψ, hm, hc, _⟩ := hminj.2 X aX hX Y aY hY ξ hξ hi φ hφ; ⟨ψ, hm, hc⟩⟩
    have hflatπ : IsStrictlyFlat (c0PullbackAction (gelfandProj μ)) :=
      htr.1.mp (((mathoverflow_461210 μ).out 0 2).mpr hsid)
    rw [htr.2.2.2.2.2] at hcle1
    refine ⟨?_, fun s => ?_⟩
    · by_contra hnK
      have hne0 : (gelfandProj μ ⁻¹' {OnePoint.infty}).encard ≠ 0 := by
        rw [gelfandFiber_encard_eq μ, ← hmi]; exact mt hinf0.mp hnK
      obtain ⟨ω, hω⟩ := Set.nonempty_iff_ne_empty.mpr fun he => hne0 (Set.encard_eq_zero.mpr he)
      have h2 := hcm.2.2.2 hneS ⟨ω, hω⟩ hflatπ
      linarith
    · by_contra hgt
      have hge2 : ((2 : ℕ) : ℕ∞) ≤ (gelfandProj μ ⁻¹' {(s : OnePoint S)}).encard := by
        rw [gelfandFiber_encard_eq μ, ← hms s]
        cases hc : essentialMultiplicity μ s with
        | top => exact le_top
        | coe k =>
          rw [hc] at hgt
          exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
      have hr2 := hcm.2.2.1 2 ⟨s, hge2⟩ hflatπ
      have hgt1 : 1 < rutovitzConst 2 := rutovitzConst_values_and_bounds.2.2.2.1
      linarith
  tfae_have 3 → 2 := by
    rintro ⟨hK, hle1⟩
    have hfib : ∀ p : OnePoint S, (gelfandProj μ ⁻¹' {p}).encard ≤ ((1 : ℕ) : ℕ∞) := fun p => by
      rw [gelfandFiber_encard_eq μ]
      cases p with
      | infty => rw [← hmi, hinf0.mpr hK]; exact bot_le
      | coe s => rw [← hms s]; exact hle1 s
    have hno_inf : OnePoint.infty ∉ Set.range (gelfandProj μ) := by
      rintro ⟨ω, hω⟩
      have h0 : (gelfandProj μ ⁻¹' {OnePoint.infty}).encard = 0 := by
        rw [gelfandFiber_encard_eq μ, ← hmi]; exact hinf0.mpr hK
      exact Set.Nonempty.ne_empty ⟨ω, hω⟩ (Set.encard_eq_zero.mp h0)
    have hcle1 : dualStrictInjectivityConst (c0LinftyAction μ) ≤ 1 := by
      rw [htr.2.2.2.2.2]; simpa using (hcm.2.1 1 hfib).2 hno_inf
    have hminj : IsStrictlyInjectiveWith (dualAct hF) 1 := by
      rw [isStrictlyInjectiveWith_dual_iff hF zero_le_one]
      intro X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso t
      refine le_of_forall_pos_le_add fun ε hε => ?_
      by_cases h0 : modProjTensorNorm actY (c0LinftyAction μ)
          (LinearMap.rTensor (Lp ℂ ∞ μ) ξ.toLinearMap t) = 0
      · have hne_set : {C : ℝ | IsStrictlyInjectiveWith (dualAct hF) C}.Nonempty := by
          have hflat : IsStrictlyFlat (c0LinftyAction μ) :=
            ((mathoverflow_461210 μ).out 0 4).mpr
              (by exact ⟨1, hle1, by rw [hinf0.mpr hK]; exact bot_le⟩)
          obtain ⟨actR, hd, _, hC⟩ := (strictlyFlat_iff_dual_strictlyInjective hF).2 hflat
          rw [← dualAct_unique (dualAct_isDual hF) hd] at hC
          exact ⟨_, hC⟩
        obtain ⟨C, hC⟩ := hne_set
        have h := (isStrictlyInjectiveWith_dual_iff hF hC.1).mp hC X actX hX Y actY hY ξ hξ hiso t
        rw [h0, mul_zero] at h
        linarith
      · have hrpos : 0 < modProjTensorNorm actY (c0LinftyAction μ)
            (LinearMap.rTensor (Lp ℂ ∞ μ) ξ.toLinearMap t) :=
          lt_of_le_of_ne (modProjTensorNorm_nonneg _ _ _) (Ne.symm h0)
        set δ := ε / modProjTensorNorm actY (c0LinftyAction μ)
          (LinearMap.rTensor (Lp ℂ ∞ μ) ξ.toLinearMap t)
        have hδ : 0 < δ := div_pos hε hrpos
        have hne_set : {C : ℝ | IsStrictlyInjectiveWith (dualAct hF) C}.Nonempty := by
          have hflat : IsStrictlyFlat (c0LinftyAction μ) :=
            ((mathoverflow_461210 μ).out 0 4).mpr
              (by exact ⟨1, hle1, by rw [hinf0.mpr hK]; exact bot_le⟩)
          obtain ⟨actR, hd, _, hC⟩ := (strictlyFlat_iff_dual_strictlyInjective hF).2 hflat
          rw [← dualAct_unique (dualAct_isDual hF) hd] at hC
          exact ⟨_, hC⟩
        rw [dualStrictInjectivityConst_eq hF] at hcle1
        obtain ⟨C, hC, hClt⟩ := exists_lt_of_csInf_lt hne_set
          (lt_of_le_of_lt hcle1 (lt_add_of_pos_right 1 hδ))
        have h := (isStrictlyInjectiveWith_dual_iff hF hC.1).mp hC X actX hX Y actY hY ξ hξ hiso t
        have h2 : C * modProjTensorNorm actY (c0LinftyAction μ)
            (LinearMap.rTensor (Lp ℂ ∞ μ) ξ.toLinearMap t) ≤
            (1 + δ) * modProjTensorNorm actY (c0LinftyAction μ)
              (LinearMap.rTensor (Lp ℂ ∞ μ) ξ.toLinearMap t) :=
          mul_le_mul_of_nonneg_right hClt.le hrpos.le
        have h3 : δ * modProjTensorNorm actY (c0LinftyAction μ)
            (LinearMap.rTensor (Lp ℂ ∞ μ) ξ.toLinearMap t) = ε := div_mul_cancel₀ ε hrpos.ne'
        linarith
    exact ⟨dualAct hF, dualAct_isDual hF, dualAct_isRightBanachModule hF, hminj⟩
  tfae_have 3 → 4 := by
    rintro ⟨hK, hle1⟩
    refine ⟨hK, fun g => ?_⟩
    let Kimg : Set (OnePoint S) := ((↑) : S → OnePoint S) '' μ.support
    have hKimg_c : IsClosed Kimg := (hK.image OnePoint.continuous_coe).isClosed
    have hmap_mem : ∀ ω : WeakDual.characterSpace ℂ (LinftyAlg μ), gelfandProj μ ω ∈ Kimg := by
      intro ω
      cases hp : gelfandProj μ ω with
      | infty =>
        have h0 : (gelfandProj μ ⁻¹' {OnePoint.infty}).encard = 0 := by
          rw [gelfandFiber_encard_eq μ, ← hmi]; exact hinf0.mpr hK
        exact False.elim (Set.Nonempty.ne_empty ⟨ω, hp⟩ (Set.encard_eq_zero.mp h0))
      | coe s =>
        refine ⟨s, ?_, rfl⟩
        by_contra hns
        have h0 : (gelfandProj μ ⁻¹' {(s : OnePoint S)}).encard = 0 := by
          rw [gelfandFiber_encard_eq μ, ← hms s]; exact hms0 s |>.mpr hns
        exact Set.Nonempty.ne_empty ⟨ω, hp⟩ (Set.encard_eq_zero.mp h0)
    let πK : WeakDual.characterSpace ℂ (LinftyAlg μ) → Kimg := fun ω =>
      ⟨gelfandProj μ ω, hmap_mem ω⟩
    have hπK_cont : Continuous πK := (gelfandProj μ).continuous.subtype_mk hmap_mem
    have hπK_bij : Function.Bijective πK := by
      refine ⟨fun ω₁ ω₂ h => ?_, fun ⟨_, s, hs, rfl⟩ => ?_⟩
      · have hp : gelfandProj μ ω₂ ∈ ({gelfandProj μ ω₁} : Set (OnePoint S)) :=
          (congrArg Subtype.val h).symm
        cases hq : gelfandProj μ ω₁ with
        | infty =>
          exact False.elim (by obtain ⟨s, _, hs⟩ := hmap_mem ω₁; rw [hq] at hs; exact nomatch hs)
        | coe s =>
          have hle : (gelfandProj μ ⁻¹' {(s : OnePoint S)}).encard ≤ 1 := by
            rw [gelfandFiber_encard_eq μ, ← hms s]; exact hle1 s
          by_contra hne
          have hsub : ({ω₁, ω₂} : Set _) ⊆ gelfandProj μ ⁻¹' {(s : OnePoint S)} := by
            rintro ω (rfl | rfl); exacts [hq, hq ▸ hp]
          have h2 : ((2 : ℕ) : ℕ∞) ≤ 1 := by
            calc ((2 : ℕ) : ℕ∞) = ({ω₁, ω₂} : Set _).encard := (Set.encard_pair hne).symm
              _ ≤ _ := Set.encard_le_encard hsub
              _ ≤ 1 := hle
          exact absurd h2 (by norm_num)
      · have hne0 : (gelfandProj μ ⁻¹' {(s : OnePoint S)}).encard ≠ 0 := by
          rw [gelfandFiber_encard_eq μ, ← hms s]; exact mt (hms0 s).mp (not_not.mpr hs)
        obtain ⟨ω, hω⟩ :=
          Set.nonempty_iff_ne_empty.mpr fun he => hne0 (Set.encard_eq_zero.mpr he)
        exact ⟨ω, Subtype.ext hω⟩
    let homeoK : WeakDual.characterSpace ℂ (LinftyAlg μ) ≃ₜ Kimg :=
      hπK_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective πK hπK_bij)
    let h : C(WeakDual.characterSpace ℂ (LinftyAlg μ), ℂ) := linftyGelfandIso μ g
    have hh_norm : ‖h‖ = ‖g‖ := (linftyGelfandIso μ).norm_map g
    rcases eq_or_ne g 0 with rfl | hg0
    · exact ⟨0, by simp, by
        filter_upwards [Lp.coeFn_zero ℂ ∞ μ] with s hs; exact hs.symm⟩
    have hR : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let Z : Set (OnePoint S) := insert OnePoint.infty Kimg
    have hZc : IsClosed Z := isClosed_singleton.union hKimg_c
    have hinf_not : OnePoint.infty ∉ Kimg := by rintro ⟨s, _, hs⟩; exact nomatch hs
    classical
    let fZfun (z : Z) : ℂ :=
      if hz : z.1 ∈ Kimg then h (homeoK.symm ⟨z.1, hz⟩) else 0
    have hfZ_cont : Continuous fZfun := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      by_cases hz : z.1 ∈ Kimg
      · have hopen : IsOpen {w : Z | w.1 ≠ OnePoint.infty} :=
          isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
        have hmem : z ∈ {w : Z | w.1 ≠ OnePoint.infty} := fun he => hinf_not (he ▸ hz)
        have hfn : Continuous (fun w : {w : Z | w.1 ≠ OnePoint.infty} =>
            h (homeoK.symm ⟨w.1.1, (w.1.2).resolve_left w.2⟩)) :=
          h.continuous.comp (homeoK.symm.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
        have h1 : Tendsto (fun w : {w : Z | w.1 ≠ OnePoint.infty} =>
            h (homeoK.symm ⟨w.1.1, (w.1.2).resolve_left w.2⟩)) (𝓝 ⟨z, hmem⟩) (𝓝 (fZfun z)) := by
          have hzeq : fZfun z = h (homeoK.symm ⟨z.1, hz⟩) := dif_pos hz
          rw [hzeq]; exact hfn.continuousAt (x := ⟨z, hmem⟩)
        have h2 : Tendsto (fZfun ∘ Subtype.val) (𝓝 (⟨z, hmem⟩ : {w : Z | w.1 ≠ OnePoint.infty}))
            (𝓝 (fZfun z)) := h1.congr' (Eventually.of_forall fun w => by
              change _ = if hk : w.1.1 ∈ Kimg then h (homeoK.symm ⟨w.1.1, hk⟩) else 0
              rw [dif_pos ((w.1.2).resolve_left w.2)])
        rw [ContinuousAt, ← hopen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, hmem⟩,
          Filter.tendsto_map'_iff]
        exact h2
      · have hopen : IsOpen {w : Z | w.1 ∉ Kimg} :=
          hKimg_c.isOpen_compl.preimage continuous_subtype_val
        have hev : fZfun =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
          Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw => dif_neg hw
        exact continuousAt_const.congr hev.symm
    let fZre : C(Z, ℝ) := ⟨fun z => (fZfun z).re, Complex.continuous_re.comp hfZ_cont⟩
    let fZim : C(Z, ℝ) := ⟨fun z => (fZfun z).im, Complex.continuous_im.comp hfZ_cont⟩
    obtain ⟨Fre, hFre⟩ := ContinuousMap.exists_restrict_eq hZc fZre
    obtain ⟨Fim, hFim⟩ := ContinuousMap.exists_restrict_eq hZc fZim
    let F₀ : C(OnePoint S, ℂ) :=
      ⟨fun q => ⟨Fre q, Fim q⟩,
        continuous_iff_continuousAt.mpr fun q => by
          have : (fun x : OnePoint S => (⟨Fre x, Fim x⟩ : ℂ)) =
              fun x => (Fre x : ℂ) + (Fim x : ℂ) * Complex.I := by
            ext x; apply Complex.ext <;> simp
          rw [this]
          exact ((Complex.continuous_ofReal.comp Fre.continuous).add
            ((Complex.continuous_ofReal.comp Fim.continuous).mul continuous_const)).continuousAt⟩
    have hF₀_Z : ∀ z : Z, F₀ z.1 = fZfun z := fun z => by
      apply Complex.ext
      · exact DFunLike.congr_fun hFre z
      · exact DFunLike.congr_fun hFim z
    let clamp (w : ℂ) : ℂ := ((min 1 (‖g‖ / ‖w‖) : ℝ) : ℂ) * w
    have hclamp_cont : Continuous clamp := by
      refine continuous_iff_continuousAt.mpr fun w => ?_
      by_cases hw : w = 0
      · subst hw
        rw [ContinuousAt, show clamp 0 = 0 by simp [clamp]]
        refine Metric.tendsto_nhds.mpr fun ε hε =>
          Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun v hv => ?_⟩
        rw [dist_zero_right] at hv ⊢
        have hmn : 0 ≤ min 1 (‖g‖ / ‖v‖) := le_min zero_le_one (by positivity)
        rw [show ‖clamp v‖ = min 1 (‖g‖ / ‖v‖) * ‖v‖ by
          simp [clamp, Complex.norm_real, Real.norm_of_nonneg hmn]]
        exact (mul_le_of_le_one_left (norm_nonneg v) (min_le_left _ _)).trans_lt hv
      · exact (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.min
            (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw)))).mul
          continuousAt_id
    have hclamp_eq : ∀ w : ℂ, ‖w‖ ≤ ‖g‖ → clamp w = w := fun w hw => by
      rcases eq_or_ne w 0 with rfl | hne
      · simp [clamp]
      · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
        have h1 : 1 ≤ ‖g‖ / ‖w‖ := (one_le_div hpos).mpr hw
        simp [clamp, min_eq_left h1]
    have hclamp_le : ∀ w : ℂ, ‖clamp w‖ ≤ ‖g‖ := fun w => by
      rcases eq_or_ne w 0 with rfl | hne
      · simp [clamp, hR.le]
      · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
        have hmn : 0 ≤ min 1 (‖g‖ / ‖w‖) := le_min zero_le_one (by positivity)
        simp only [clamp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmn]
        exact (mul_le_mul_of_nonneg_right (min_le_right 1 _) hpos.le).trans_eq
          (div_mul_cancel₀ ‖g‖ hpos.ne')
    let F : C(OnePoint S, ℂ) := ⟨fun q => clamp (F₀ q), hclamp_cont.comp F₀.continuous⟩
    have hF_inf : F OnePoint.infty = 0 := by
      change clamp (F₀ OnePoint.infty) = 0
      rw [hF₀_Z ⟨OnePoint.infty, Or.inl rfl⟩]
      simp [fZfun, hinf_not, clamp]
    let f : C₀(S, ℂ) := onePointSubInfty F
    have hf_eq : ∀ s : S, f s = F s := fun s => by
      change F s - F OnePoint.infty = F s; rw [hF_inf, sub_zero]
    have halg : onePointToLinfty μ F = ⟨g⟩ := by
      apply (gelfandStarTransform (LinftyAlg μ)).injective
      ext ω
      change ω (onePointToLinfty μ F) = h ω
      rw [gelfandProj_spec]
      have hmem : gelfandProj μ ω ∈ Kimg := hmap_mem ω
      change clamp (F₀ (gelfandProj μ ω)) = h ω
      rw [hF₀_Z ⟨gelfandProj μ ω, Or.inr hmem⟩]
      have hfval : fZfun ⟨gelfandProj μ ω, Or.inr hmem⟩ = h ω := by
        simp only [fZfun, dif_pos hmem]
        have hsym : homeoK.symm ⟨gelfandProj μ ω, hmem⟩ = ω := homeoK.symm_apply_apply ω
        rw [hsym]
      rw [hfval]
      exact hclamp_eq (h ω) (hh_norm ▸ h.norm_coe_le_norm ω)
    have hae : (f : S → ℂ) =ᵐ[μ] g := by
      have hval : (onePointToLinfty μ F).val = g := congrArg LinftyAlg.val halg
      filter_upwards [onePointToLinfty_ae μ _] with s hs
      rw [hf_eq s, ← hval, hs]
    have hfnorm_le : ‖f‖ ≤ ‖g‖ :=
      (BoundedContinuousFunction.norm_le hR.le).mpr fun s => by
        change ‖f s‖ ≤ ‖g‖; rw [hf_eq s]; exact hclamp_le (F₀ s)
    have hgnorm_le : ‖g‖ ≤ ‖f‖ := by
      rw [Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) ?_
      rw [← eLpNorm_congr_ae hae]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun s => f.toBCF.norm_coe_le_norm s)
    exact ⟨f, le_antisymm hfnorm_le hgnorm_le, hae⟩
  tfae_have 4 → 3 := by
    rintro ⟨hK, hsurj⟩
    refine ⟨hK, fun s => ?_⟩
    by_contra hgt
    have hge2 : ((2 : ℕ) : ℕ∞) ≤ onePointMult μ (s : OnePoint S) := by
      change ((2 : ℕ) : ℕ∞) ≤ essentialMultiplicity μ s
      cases hc : essentialMultiplicity μ s with
      | top => exact le_top
      | coe k =>
        rw [hc] at hgt
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
    obtain ⟨E, hEm, hEd, hEpos⟩ :=
      (hasOnePointMultAtLeast_coe μ s 2).mp ((le_onePointMult_iff μ (s : OnePoint S) 2).mp hge2)
    obtain ⟨f, _, hae⟩ := hsurj (linftyInd μ (E 0) (hEm 0))
    have hfeq : (f : S → ℂ) =ᵐ[μ] (E 0).indicator fun _ => (1 : ℂ) :=
      hae.trans (linftyInd_ae μ (E 0) (hEm 0))
    have hfs1 : f s = 1 := by
      by_contra hne
      let U : Set S := {x : S | 0 < ‖f x - 1‖}
      have hUo : IsOpen U := isOpen_lt continuous_const (f.continuous.sub continuous_const).norm
      have hsU : s ∈ U := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hnot : ∀ᵐ x ∂μ, x ∉ E 0 ∩ U := by
        filter_upwards [hfeq] with x hx ⟨hxE, hxU⟩
        rw [Set.indicator_of_mem hxE] at hx
        simp [U, hx] at hxU
      exact (hEpos 0 U hUo hsU).ne'
        (measure_mono_null (fun x hx => not_not.mpr hx) (ae_iff.mp hnot))
    have hfs0 : f s = 0 := by
      by_contra hne
      let U : Set S := {x : S | 0 < ‖f x‖}
      have hUo : IsOpen U := isOpen_lt continuous_const f.continuous.norm
      have hsU : s ∈ U := norm_pos_iff.mpr hne
      have hnot : ∀ᵐ x ∂μ, x ∉ E 1 ∩ U := by
        filter_upwards [hfeq] with x hx ⟨hxE, hxU⟩
        have hnx0 : x ∉ E 0 := fun h0 => Set.disjoint_left.mp (hEd Fin.zero_ne_one) h0 hxE
        rw [Set.indicator_of_notMem hnx0] at hx
        simp [U, hx] at hxU
      exact (hEpos 1 U hUo hsU).ne'
        (measure_mono_null (fun x hx => not_not.mpr hx) (ae_iff.mp hnot))
    exact one_ne_zero (hfs1.symm.trans hfs0)
  tfae_finish

/-! ### Section 5: Non-compact support counterexamples, `σ`-compactness, and corollaries -/

private noncomputable def atomicProb {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (x : ℕ → X) : Measure X :=
  Measure.sum fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac (x n)

private lemma atomicProb_apply {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (x : ℕ → X) {E : Set X} (hE : MeasurableSet E) :
    atomicProb x E = ∑' n : ℕ, E.indicator (fun _ => ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) (x n) := by
  rw [atomicProb, Measure.sum_apply _ hE]
  refine tsum_congr fun n => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hE, smul_eq_mul]
  by_cases h : x n ∈ E <;> simp [Set.indicator, h]

private lemma atomicProb_pos_iff {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (x : ℕ → X) {E : Set X} (hE : MeasurableSet E) :
    0 < atomicProb x E ↔ ∃ n : ℕ, x n ∈ E := by
  rw [atomicProb_apply x hE, pos_iff_ne_zero, Ne, ENNReal.tsum_eq_zero]
  have hne : ∀ n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) ≠ 0 :=
    fun n => pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2))
  constructor
  · intro h
    by_contra hall
    exact h fun n => Set.indicator_of_notMem (fun hx => hall ⟨n, hx⟩) _
  · rintro ⟨n, hn⟩ hall
    exact hne n (by simpa [Set.indicator_of_mem hn] using hall n)

private lemma atomicProb_isProb {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (x : ℕ → X) : IsProbabilityMeasure (atomicProb x) := by
  refine ⟨?_⟩
  rw [atomicProb_apply x MeasurableSet.univ]
  simp only [Set.indicator_univ, pow_succ, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric (2⁻¹ : ℝ≥0∞)]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := ENNReal.sub_eq_of_eq_add
    (ENNReal.inv_ne_top.mpr two_ne_zero) (by simpa [one_div] using (ENNReal.add_halves 1).symm)
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by exact_mod_cast ENNReal.natCast_ne_top 2
  rw [hsub, ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr h2ne)
    (ENNReal.inv_ne_top.mpr two_ne_zero)]

private lemma atomicProb_regular {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (x : ℕ → X) : (atomicProb x).Regular := by
  have _ : IsProbabilityMeasure (atomicProb x) := atomicProb_isProb x
  have _ : Measure.InnerRegularCompactLTTop (atomicProb x) := ⟨by
    rintro E ⟨hE, _⟩ r hr
    rw [atomicProb_apply x hE] at hr
    have htend := ENNReal.tendsto_nat_tsum
      (fun n : ℕ => E.indicator (fun _ => ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) (x n))
    obtain ⟨M, hM⟩ := (htend.eventually (eventually_gt_nhds hr)).exists
    classical
    let K : Set X := ↑(((Finset.range M).filter fun n => x n ∈ E).image x)
    have hKc : IsCompact K := (Finset.finite_toSet _).isCompact
    have hKsub : K ⊆ E := fun y hy => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact (Finset.mem_filter.mp hn).2
    refine ⟨K, hKsub, hKc, lt_of_lt_of_le hM ?_⟩
    rw [atomicProb_apply x hKc.isClosed.measurableSet]
    refine (Finset.sum_le_sum fun n hn => ?_).trans (ENNReal.sum_le_tsum (Finset.range M))
    by_cases hxE : x n ∈ E
    · have hxK : x n ∈ K := Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hxE⟩, rfl⟩)
      rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxE]; exact bot_le⟩
  exact inferInstance

private lemma atomicProb_support_univ {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {x : ℕ → X} (hd : DenseRange x) :
    (atomicProb x).support = Set.univ := by
  refine Set.eq_univ_of_forall fun y => (Measure.mem_support_iff_forall y).mpr fun V hV => ?_
  obtain ⟨U, hUV, hUo, hyU⟩ := mem_nhds_iff.mp hV
  obtain ⟨n, hn⟩ := hd.exists_mem_open hUo ⟨y, hyU⟩
  exact ((atomicProb_pos_iff x hUo.measurableSet).mpr ⟨n, hn⟩).trans_le (measure_mono hUV)

private def modClass (r : ℕ) (k : Fin r) : Set ℕ :=
  {n : ℕ | n % r = k.1}

private lemma modClass_disjoint {r : ℕ} : Pairwise (fun i j : Fin r => Disjoint (modClass r i)
    (modClass r j)) := fun _ _ hij =>
  Set.disjoint_left.mpr fun _ hi hj => hij (Fin.ext (hi.symm.trans hj))

private lemma exists_modClass_freeUltrafilters {r : ℕ} (hr : 1 ≤ r) :
    ∃ ω : Fin r → Ultrafilter ℕ,
      Function.Injective ω ∧
      (∀ k : Fin r, modClass r k ∈ ω k) ∧
      (∀ (k : Fin r) (n : ℕ), ω k ≠ pure n) := by
  have hnb : ∀ k : Fin r, (Filter.cofinite ⊓ 𝓟 (modClass r k)).NeBot := fun k => by
    have hinf : (modClass r k).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun m : ℕ => k.1 + r * m)
        (fun a b hab => Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hab))
        fun m => by
          change (k.1 + r * m) % r = k.1
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    refine Filter.inf_principal_neBot_iff.mpr fun S hS => ?_
    obtain ⟨m, hm1, hm2⟩ := (hinf.sdiff (Filter.mem_cofinite.mp hS)).nonempty
    exact ⟨m, not_not.mp hm2, hm1⟩
  let ω (k : Fin r) : Ultrafilter ℕ := @Ultrafilter.of ℕ _ (hnb k)
  have hle : ∀ k : Fin r, (ω k : Filter ℕ) ≤ Filter.cofinite ⊓ 𝓟 (modClass r k) :=
    fun k => @Ultrafilter.of_le ℕ _ (hnb k)
  have hmem : ∀ k : Fin r, modClass r k ∈ ω k := fun k =>
    (hle k) (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have hnot_pure : ∀ (k : Fin r) (n : ℕ), ω k ≠ pure n := fun k n heq => by
    have hc : ({n} : Set ℕ)ᶜ ∈ (ω k : Filter ℕ) :=
      (hle k) (Filter.mem_inf_of_left
        (Filter.mem_cofinite.mpr (by simp)))
    rw [heq] at hc
    exact hc rfl
  have hinj : Function.Injective ω := fun i j hij => by
    by_contra hne
    have hi : modClass r i ∈ ω i := hmem i
    have hj : modClass r j ∈ ω i := hij.symm ▸ hmem j
    have hemp : (∅ : Set ℕ) ∈ ω i := by
      rw [← (modClass_disjoint hne).inter_eq]
      exact Filter.inter_mem hi hj
    exact (ω i).neBot.1 (Filter.empty_mem_iff_bot.mp hemp)
  exact ⟨ω, hinj, hmem, hnot_pure⟩

/-- **Theorem 13 (Punctured Stone-Čech counterexamples with non-compact support).**
For every integer `r ≥ 1`, removing `r` distinct free ultrafilters from `βℕ` yields a locally
compact Hausdorff space `S` and a regular Borel probability measure `μ` of full non-compact support
with `m_μ(s) = 1` for all `s ∈ S` and `m_μ(∞) = r`, so `L_∞(S, μ)` is strictly flat (yet not
metrically flat) over `C_0(S)` with `max(2, γ_ℂ(r)) ≤ inj_{C_0(S)}(L_∞(S, μ)*) ≤ 3 r`. This refutes
compact-support necessity for strict flatness of `L_∞(S, μ)` over `C_0(S)`. -/
theorem punctured_stoneCech_strictlyFlat_noncompact_support (r : ℕ) (hr : 1 ≤ r) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : LocallyCompactSpace S)
      (_ : MeasurableSpace S) (_ : BorelSpace S) (μ : Measure S),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ μ.support = Set.univ ∧ ¬ IsCompact μ.support ∧
      (∀ s : S, essentialMultiplicity μ s = 1) ∧
      essentialMultiplicityAtInfty μ = (r : ℕ∞) ∧
      IsStrictlyFlat (c0LinftyAction μ) ∧
      ¬ IsMetricallyFlat (c0LinftyAction μ) ∧
      max 2 (rutovitzConst r) ≤ dualStrictInjectivityConst (c0LinftyAction μ) ∧
      dualStrictInjectivityConst (c0LinftyAction μ) ≤ 3 * (r : ℝ) := by
  obtain ⟨ω, _, hω_mod, hω_np⟩ := exists_modClass_freeUltrafilters hr
  let F : Set (Ultrafilter ℕ) := Set.range ω
  have hFc : IsClosed F := (Set.finite_range ω).isClosed
  have hFo : IsOpen Fᶜ := hFc.isOpen_compl
  let S : Type := ↑(Fᶜ : Set (Ultrafilter ℕ))
  have _ : LocallyCompactSpace S := hFo.locallyCompactSpace
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  let x (n : ℕ) : S := ⟨pure n, by rintro ⟨k, hk⟩; exact hω_np k n hk⟩
  have hx_dense : DenseRange x := by
    rw [denseRange_iff_closure_range]
    refine Set.eq_univ_of_forall fun s => mem_closure_iff.mpr fun U hUo hsU => ?_
    obtain ⟨n, hn⟩ := (denseRange_pure (α := ℕ)).exists_mem_open
      (hFo.isOpenEmbedding_subtypeVal.isOpenMap U hUo) ⟨s.1, ⟨s, hsU, rfl⟩⟩
    obtain ⟨u, huU, hup⟩ := hn
    have hux : u = x n := Subtype.ext hup
    exact ⟨x n, hux ▸ huU, ⟨n, rfl⟩⟩
  let μ : Measure S := atomicProb x
  have _ : IsProbabilityMeasure μ := atomicProb_isProb x
  have _ : μ.Regular := atomicProb_regular x
  have hsupp : μ.support = Set.univ := atomicProb_support_univ hx_dense
  have hncomp : ¬ IsCompact μ.support := by
    rw [hsupp]
    intro hK
    have hKc : IsClosed (Fᶜ : Set (Ultrafilter ℕ)) := by
      have himg : (Subtype.val : S → Ultrafilter ℕ) '' Set.univ = Fᶜ := by
        rw [Set.image_univ]; exact Subtype.range_coe
      rw [← himg]
      exact (hK.image continuous_subtype_val).isClosed
    have hsub : Set.range (pure : ℕ → Ultrafilter ℕ) ⊆ Fᶜ := by
      rintro _ ⟨n, rfl⟩ ⟨k, hk⟩; exact hω_np k n hk
    have huniv : (Fᶜ : Set (Ultrafilter ℕ)) = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _)
        ((denseRange_pure (α := ℕ)).closure_eq ▸ closure_minimal hsub hKc)
    have hmem : ω ⟨0, hr⟩ ∈ Fᶜ := huniv.symm ▸ Set.mem_univ _
    exact hmem ⟨⟨0, hr⟩, rfl⟩
  obtain ⟨_, _, hms0, _⟩ := essentialMultiplicity_eq_gelfandFiber_encard μ
  have hms1 : ∀ s : S, essentialMultiplicity μ s = 1 := fun s => by
    have hge1 : (1 : ℕ∞) ≤ essentialMultiplicity μ s := by
      have hne0 : essentialMultiplicity μ s ≠ 0 :=
        mt (hms0 s).mp (by simp [hsupp])
      cases hc : essentialMultiplicity μ s with
      | top => exact le_top
      | coe m => exact_mod_cast Nat.pos_of_ne_zero fun h => hne0 (by simp [hc, h])
    refine le_antisymm ?_ hge1
    by_contra hgt
    have hge2 : ((2 : ℕ) : ℕ∞) ≤ onePointMult μ (s : OnePoint S) := by
      change ((2 : ℕ) : ℕ∞) ≤ essentialMultiplicity μ s
      cases hc : essentialMultiplicity μ s with
      | top => exact le_top
      | coe m =>
        rw [hc] at hgt
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
    obtain ⟨E, hEm, hEd, hEpos⟩ :=
      (hasOnePointMultAtLeast_coe μ s 2).mp ((le_onePointMult_iff μ (s : OnePoint S) 2).mp hge2)
    let A : Set ℕ := x ⁻¹' E 0
    by_cases hAs : A ∈ s.1
    · let U : Set S := {u : S | A ∈ u.1}
      have hUo : IsOpen U := (ultrafilter_isOpen_basic A).preimage continuous_subtype_val
      obtain ⟨n, hnE1, hnU⟩ :=
        (atomicProb_pos_iff x ((hEm 1).inter hUo.measurableSet)).mp (hEpos 1 U hUo hAs)
      have hnE0 : x n ∈ E 0 := hnU
      exact Set.disjoint_left.mp (hEd Fin.zero_ne_one) hnE0 hnE1
    · have hAcs : Aᶜ ∈ s.1 := Ultrafilter.compl_mem_iff_notMem.mpr hAs
      let U : Set S := {u : S | Aᶜ ∈ u.1}
      have hUo : IsOpen U := (ultrafilter_isOpen_basic Aᶜ).preimage continuous_subtype_val
      obtain ⟨n, hnE0, hnU⟩ :=
        (atomicProb_pos_iff x ((hEm 0).inter hUo.measurableSet)).mp (hEpos 0 U hUo hAcs)
      exact hnU hnE0
  have hminf : essentialMultiplicityAtInfty μ = (r : ℕ∞) := by
    have hger : (r : ℕ∞) ≤ essentialMultiplicityAtInfty μ := by
      change (r : ℕ∞) ≤ onePointMult μ OnePoint.infty
      rw [le_onePointMult_iff, hasOnePointMultAtLeast_infty]
      let E (k : Fin r) : Set S := {u : S | modClass r k ∈ u.1}
      have hEo : ∀ k, IsOpen (E k) := fun k =>
        (ultrafilter_isOpen_basic (modClass r k)).preimage continuous_subtype_val
      refine ⟨E, fun k => (hEo k).measurableSet, fun i j hij =>
        Set.disjoint_left.mpr fun u hi hj => u.1.neBot.1 (Filter.empty_mem_iff_bot.mp
          ((modClass_disjoint hij).inter_eq ▸ Filter.inter_mem hi hj)),
        fun k L hL => ?_⟩
      rw [atomicProb_pos_iff x ((hEo k).measurableSet.diff hL.isClosed.measurableSet)]
      let V : Set (Ultrafilter ℕ) :=
        ((Subtype.val : S → Ultrafilter ℕ) '' L)ᶜ ∩ {u | modClass r k ∈ u}
      have hVo : IsOpen V := (hL.image continuous_subtype_val).isClosed.isOpen_compl.inter
        (ultrafilter_isOpen_basic (modClass r k))
      have hωV : ω k ∈ V := ⟨by rintro ⟨u, _, hu⟩; exact u.2 ⟨k, hu.symm⟩, hω_mod k⟩
      obtain ⟨n, hnL, hnm⟩ := (denseRange_pure (α := ℕ)).exists_mem_open hVo ⟨ω k, hωV⟩
      exact ⟨n, hnm, fun hxL => hnL ⟨x n, hxL, rfl⟩⟩
    refine le_antisymm ?_ hger
    by_contra hgt
    have hge : ((r + 1 : ℕ) : ℕ∞) ≤ onePointMult μ OnePoint.infty := by
      change ((r + 1 : ℕ) : ℕ∞) ≤ essentialMultiplicityAtInfty μ
      cases hc : essentialMultiplicityAtInfty μ with
      | top => exact le_top
      | coe m =>
        rw [hc] at hgt
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
    obtain ⟨E, hEm, hEd, hEpos⟩ :=
      (hasOnePointMultAtLeast_infty μ (r + 1)).mp ((le_onePointMult_iff μ OnePoint.infty _).mp hge)
    let A (j : Fin (r + 1)) : Set ℕ := x ⁻¹' E j
    classical
    let hit : Finset (Fin (r + 1)) := Finset.univ.filter fun j => ∃ k : Fin r, A j ∈ ω k
    have hhit_le : hit.card ≤ r := by
      have hsub : hit ⊆ Finset.univ.biUnion fun k : Fin r =>
          Finset.univ.filter fun j : Fin (r + 1) => A j ∈ ω k := fun j hj => by
        obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hk⟩⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      have h1 : ∀ k : Fin r, (Finset.univ.filter fun j : Fin (r + 1) => A j ∈ ω k).card ≤ 1 :=
        fun k => Finset.card_le_one.mpr fun i hi j hj => by
          by_contra hne
          have hdisj : Disjoint (A i) (A j) :=
            Set.disjoint_left.mpr fun n h1 h2 => Set.disjoint_left.mp (hEd hne) h1 h2
          exact (ω k).neBot.1 (Filter.empty_mem_iff_bot.mp (hdisj.inter_eq ▸
            Filter.inter_mem (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))
      exact (Finset.sum_le_sum fun k _ => h1 k).trans (by simp)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (r + 1), ∀ k : Fin r, A j₀ ∉ ω k := by
      by_contra hall
      have hsub : (Finset.univ : Finset (Fin (r + 1))) ⊆ hit := fun j _ =>
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by_contra fun hn => hall ⟨j, fun k hk => hn ⟨k, hk⟩⟩⟩
      have := (by simpa using Finset.card_le_card hsub : r + 1 ≤ hit.card)
      omega
    let C : Set (Ultrafilter ℕ) := {u | A j₀ ∈ u}
    have hCc : IsCompact C := (ultrafilter_isClosed_basic (A j₀)).isCompact
    have hCF : ∀ u ∈ C, u ∈ Fᶜ := by
      rintro u hu ⟨k, rfl⟩; exact hj₀ k hu
    let L : Set S := (fun u : C => (⟨u.1, hCF u.1 u.2⟩ : S)) '' Set.univ
    have hLc : IsCompact L :=
      (isCompact_iff_isCompact_univ.mp hCc).image (continuous_subtype_val.subtype_mk _)
    obtain ⟨n, hnE, hnL⟩ :=
      (atomicProb_pos_iff x ((hEm j₀).diff hLc.isClosed.measurableSet)).mp (hEpos j₀ L hLc)
    exact hnL ⟨⟨pure n, hnE⟩, trivial, rfl⟩
  have hflat : IsStrictlyFlat (c0LinftyAction μ) :=
    (linfty_strictlyFlat_iff μ).mpr
      ⟨fun s => by rw [hms1 s]; exact ENat.one_lt_top,
       by rw [hminf]; exact ENat.natCast_lt_top r⟩
  have hμne : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hnot_mf : ¬ IsMetricallyFlat (c0LinftyAction μ) := fun hmf => by
    have hm := ((linfty_metricallyFlat_iff μ hμne).out 0 2).mp hmf
    exact hncomp hm.1
  have hbds := linfty_strictInjectivityConst_bounds μ hr
    ⟨fun s => by rw [hms1 s]; exact_mod_cast hr, le_of_eq hminf⟩
    (Or.inr (le_of_eq hminf.symm))
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    inferInstance, inferInstance, hsupp, hncomp, hms1, hminf, hflat, hnot_mf,
    hbds.2.2.2.2 hncomp, hbds.2.2.1⟩

/-- **Theorem 14 (Restoration of compact support under `σ`-compactness).**
For any locally compact Hausdorff space `S` and any finite regular Borel measure `μ` on `S` whose
support `supp(μ)` is `σ`-compact (in particular, whenever `S` is `σ`-compact), strict flatness of
`L_∞(S, μ)` over `C_0(S)` implies that `supp(μ)` is compact. -/
theorem compact_support_of_strictlyFlat_sigmaCompact {S : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular]
    (hσ : IsSigmaCompact μ.support) (hflat : IsStrictlyFlat (c0LinftyAction μ)) :
    IsCompact μ.support := by
  obtain ⟨K₀, hK₀c, hK₀u⟩ := hσ
  have hex_sup : ∀ C : Set S, IsCompact C → ∃ C' : Set S, IsCompact C' ∧ C ⊆ interior C' :=
    fun C hC => by
      exact exists_compact_superset hC
  let Kseq : ℕ → {C : Set S // IsCompact C} :=
    Nat.rec ⟨(hex_sup (K₀ 0) (hK₀c 0)).choose, (hex_sup (K₀ 0) (hK₀c 0)).choose_spec.1⟩
      fun m prev =>
        let U := prev.1 ∪ K₀ (m + 1)
        have hUc : IsCompact U := prev.2.union (hK₀c (m + 1))
        ⟨(hex_sup U hUc).choose, (hex_sup U hUc).choose_spec.1⟩
  let K (m : ℕ) : Set S := (Kseq m).1
  have hKc : ∀ m, IsCompact (K m) := fun m => (Kseq m).2
  have hKstep : ∀ m, K m ⊆ interior (K (m + 1)) := fun m =>
    Set.subset_union_left.trans
      (hex_sup ((Kseq m).1 ∪ K₀ (m + 1)) ((Kseq m).2.union (hK₀c (m + 1)))).choose_spec.2
  have hK₀sub : ∀ m, K₀ m ⊆ interior (K m) := fun m => by
    cases m with
    | zero => exact (hex_sup (K₀ 0) (hK₀c 0)).choose_spec.2
    | succ m =>
      exact Set.subset_union_right.trans
        (hex_sup ((Kseq m).1 ∪ K₀ (m + 1)) ((Kseq m).2.union (hK₀c (m + 1)))).choose_spec.2
  have hKmono : Monotone K := monotone_nat_of_le_succ fun m => (hKstep m).trans interior_subset
  have hcov : μ.support ⊆ ⋃ m : ℕ, interior (K m) := by
    rw [← hK₀u]
    exact Set.iUnion_mono hK₀sub
  by_contra hncomp
  have hnext : ∀ m : ℕ, ∃ t : ℕ, m < t ∧ 0 < μ ((K t \ K m) ∩ μ.support) := fun m => by
    have hpos : 0 < μ (μ.support \ K m) := pos_iff_ne_zero.mpr fun h0 => hncomp (by
      have hc0 : μ (K m)ᶜ = 0 := by
        have hsub : (K m)ᶜ ⊆ (μ.support \ K m) ∪ (μ.support)ᶜ := fun s hs => by
          by_cases h : s ∈ μ.support
          · exact Or.inl ⟨h, hs⟩
          · exact Or.inr h
        exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
          (by rw [h0, support_compl_measure_zero μ, add_zero]))) bot_le
      refine (hKc m).of_isClosed_subset Measure.isClosed_support fun s hs => ?_
      by_contra hns
      exact ((Measure.mem_support_iff_forall s).mp hs (K m)ᶜ
        ((hKc m).isClosed.isOpen_compl.mem_nhds hns)).ne' hc0)
    have hunion : (⋃ t : ℕ, (K (m + 1 + t) \ K m) ∩ μ.support) = μ.support \ K m := by
      ext s; constructor
      · rintro ⟨_, ⟨t, rfl⟩, ⟨_, hnm⟩, hs⟩; exact ⟨hs, hnm⟩
      · rintro ⟨hs, hnm⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hs)
        have his : s ∈ K i := interior_subset hi
        have hlt : m < i := by
          by_contra hle; exact hnm (hKmono (not_lt.mp hle) his)
        exact Set.mem_iUnion.mpr ⟨i - (m + 1),
          ⟨by rwa [show m + 1 + (i - (m + 1)) = i by omega], hnm⟩, hs⟩
    have hmono_u : Monotone (fun t : ℕ => (K (m + 1 + t) \ K m) ∩ μ.support) :=
      fun a b hab s ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨hKmono (by omega) h1, h2⟩, h3⟩
    have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono_u
    rw [hunion] at htend
    obtain ⟨t, ht⟩ := (htend.eventually (eventually_gt_nhds hpos)).exists
    exact ⟨m + 1 + t, by omega, ht⟩
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev => (hnext prev).choose
  have hidx_lt : ∀ q, idx q < idx (q + 1) := fun q => (hnext (idx q)).choose_spec.1
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ hidx_lt
  have hidx_ge : ∀ q, q ≤ idx q := hidx_mono.id_le
  let R (q : ℕ) : Set S := (K (idx (q + 1)) \ K (idx q)) ∩ μ.support
  have hRm : ∀ q, MeasurableSet (R q) := fun q =>
    ((hKc _).isClosed.measurableSet.diff (hKc _).isClosed.measurableSet).inter
      Measure.isClosed_support.measurableSet
  have hRpos : ∀ q, 0 < μ (R q) := fun q => (hnext (idx q)).choose_spec.2
  have hRdisj : Pairwise (fun a b => Disjoint (R a) (R b)) := by
    have hlt : ∀ {a b : ℕ}, a < b → Disjoint (R a) (R b) := fun {a b} hab =>
      Set.disjoint_left.mpr fun s hsa hsb =>
        hsb.1.2 (hKmono (hidx_mono.monotone (Nat.succ_le_of_lt hab)) hsa.1.1)
    exact fun a b hab => (lt_or_gt_of_ne hab).elim hlt fun h => (hlt h).symm
  let D (j : ℕ) : Set S := ⋃ n : ℕ, R (Nat.pair j n)
  have hDm : ∀ j, MeasurableSet (D j) := fun j =>
    MeasurableSet.iUnion fun n => hRm (Nat.pair j n)
  have hDd : Pairwise (fun i j => Disjoint (D i) (D j)) := fun i j hij =>
    Set.disjoint_left.mpr fun s hsi hsj => by
      obtain ⟨n₁, h₁⟩ := Set.mem_iUnion.mp hsi
      obtain ⟨n₂, h₂⟩ := Set.mem_iUnion.mp hsj
      exact Set.disjoint_left.mp (hRdisj fun heq =>
        hij (by simpa [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) heq)) h₁ h₂
  have hesc : ∀ (j : ℕ) (L : Set S), IsCompact L → 0 < μ (D j \ L) := fun j L hL => by
    have hLs : IsCompact (L ∩ μ.support) := hL.inter_right Measure.isClosed_support
    obtain ⟨u, hu⟩ := hLs.elim_finite_subcover (fun m : ℕ => interior (K m))
      (fun _ => isOpen_interior) (Set.inter_subset_right.trans hcov)
    let M : ℕ := u.sup id
    have hLsub : L ∩ μ.support ⊆ K M := fun s hs => by
      obtain ⟨m, hm, hsm⟩ := Set.mem_iUnion₂.mp (hu hs)
      exact hKmono (Finset.le_sup (f := id) hm) (interior_subset hsm)
    let q : ℕ := Nat.pair j M
    have hMq : M ≤ idx q := (Nat.right_le_pair j M).trans (hidx_ge q)
    refine (hRpos q).trans_le (measure_mono fun s hs =>
      ⟨Set.mem_iUnion.mpr ⟨M, hs⟩, fun hsL => hs.1.2 (hKmono hMq (hLsub ⟨hsL, hs.2⟩))⟩)
  have hno := ((essentialMultiplicity_automatic_uniform_bound μ).out 0 2).mp
    ((linfty_strictlyFlat_iff μ).mp hflat)
  exact hno ⟨D, hDm, hDd, Or.inr hesc⟩

/-- **Theorem 15 (Collapsed Stone-Čech examples realizing every finite multiplicity `N ≥ 2` without
algebra isomorphism to `C_0(K)`).** For every integer `N ≥ 2`, collapsing `N` distinct free
ultrafilters in `βℕ` to a single point `s0` produces a compact Hausdorff space `K` and a regular
Borel probability measure `μ` of full support with `m_μ(s0) = N`, `m_μ(s) = 1` for all `s ≠ s0`, and
`m_μ(∞) = 0`, such that `L_∞(K, μ)` is strictly flat (and not metrically flat) over `C_0(K)` with
`γ_ℂ(N) ≤ inj_{C_0(K)}(L_∞(K, μ)*) ≤ N`, while `K` is not extremally disconnected and `L_∞(K, μ)`
admits no complex algebra isomorphism with `C_0(K)`. -/
theorem collapsed_stoneCech_strictlyFlat_not_cstarIso (N : ℕ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (μ : Measure K) (s0 : K),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ μ.support = Set.univ ∧
      essentialMultiplicity μ s0 = (N : ℕ∞) ∧
      (∀ s : K, s ≠ s0 → essentialMultiplicity μ s = 1) ∧
      essentialMultiplicityAtInfty μ = 0 ∧
      IsStrictlyFlat (c0LinftyAction μ) ∧
      ¬ IsMetricallyFlat (c0LinftyAction μ) ∧
      rutovitzConst N ≤ dualStrictInjectivityConst (c0LinftyAction μ) ∧
      dualStrictInjectivityConst (c0LinftyAction μ) ≤ (N : ℝ) ∧
      ¬ ExtremallyDisconnected K ∧
      ¬ ∃ e : C₀(K, ℂ) ≃ₗ[ℂ] Lp ℂ ∞ μ, ∀ f₁ f₂ : C₀(K, ℂ), e (f₁ * f₂) = e f₁ • e f₂ := by
  obtain ⟨ω, _, hω_mod, hω_np⟩ := exists_modClass_freeUltrafilters (by omega : 1 ≤ N)
  let F : Set (Ultrafilter ℕ) := Set.range ω
  have hFfin : F.Finite := Set.finite_range ω
  let rel (u v : Ultrafilter ℕ) : Prop := u = v ∨ (u ∈ F ∧ v ∈ F)
  let K : Type := Quot rel
  let q : Ultrafilter ℕ → K := Quot.mk rel
  have hq_cont : Continuous q := continuous_quot_mk
  have hq_surj : Function.Surjective q := Quot.exists_rep
  have hq_eq : ∀ u v : Ultrafilter ℕ, q u = q v ↔ rel u v := by
    have heqv : Equivalence rel :=
      ⟨fun _ => Or.inl rfl,
       fun h => h.elim (fun e => Or.inl e.symm) fun ⟨a, b⟩ => Or.inr ⟨b, a⟩,
       fun h₁ h₂ => by
         rcases h₁ with rfl | ⟨a, b⟩
         · exact h₂
         · rcases h₂ with rfl | ⟨_, c⟩
           · exact Or.inr ⟨a, b⟩
           · exact Or.inr ⟨a, c⟩⟩
    intro u v
    exact ⟨fun h => @Quotient.exact _ ⟨rel, heqv⟩ u v h, Quot.sound⟩
  have hsat_miss : ∀ {V : Set (Ultrafilter ℕ)}, Disjoint V F → q ⁻¹' (q '' V) = V :=
    fun {V} hdisj => Set.Subset.antisymm
      (fun u ⟨v, hvV, hvu⟩ => by
        rcases (hq_eq v u).mp hvu with rfl | ⟨hvF, _⟩
        · exact hvV
        · exact False.elim (Set.disjoint_left.mp hdisj hvV hvF))
      (Set.subset_preimage_image q V)
  have hsat_cont : ∀ {V : Set (Ultrafilter ℕ)}, F ⊆ V → q ⁻¹' (q '' V) = V :=
    fun {V} hsub => Set.Subset.antisymm
      (fun u ⟨v, hvV, hvu⟩ => by
        rcases (hq_eq v u).mp hvu with rfl | ⟨_, huF⟩
        · exact hvV
        · exact hsub huF)
      (Set.subset_preimage_image q V)
  have hclopen_miss : ∀ (u : Ultrafilter ℕ) {T : Set (Ultrafilter ℕ)}, T.Finite → u ∉ T →
      ∀ W : Set (Ultrafilter ℕ), IsOpen W → u ∈ W →
        ∃ A : Set ℕ, A ∈ u ∧ {v : Ultrafilter ℕ | A ∈ v} ⊆ W ∧
          Disjoint {v : Ultrafilter ℕ | A ∈ v} T := fun u {T} hTf huT W hW huW => by
    obtain ⟨_, ⟨A₀, rfl⟩, huA₀, hA₀W⟩ :=
      ultrafilterBasis_is_basis.mem_nhds_iff.mp (hW.mem_nhds huW)
    have hsep : ∀ y : T, ∃ B : Set ℕ, B ∈ u ∧ B ∉ y.1 := fun y => by
      have hne : u ≠ y.1 := fun h => huT (h ▸ y.2)
      by_contra hall
      have hle : ∀ B : Set ℕ, B ∈ u → B ∈ y.1 := fun B hBu =>
        by_contra fun hn => hall ⟨B, hBu, hn⟩
      exact hne (Ultrafilter.ext fun B =>
        ⟨hle B, fun h => by_contra fun hn =>
          y.1.neBot.1 (Filter.empty_mem_iff_bot.mp
            ((Set.inter_compl_self B) ▸ Filter.inter_mem h
              (hle Bᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hn))))⟩)
    choose B hBu hBy using hsep
    let _ : Fintype T := hTf.fintype
    let A : Set ℕ := A₀ ∩ ⋂ y : T, B y
    have hAu : A ∈ u := Filter.inter_mem huA₀ (Filter.iInter_mem.mpr hBu)
    refine ⟨A, hAu, fun v hv => hA₀W (Filter.mem_of_superset hv Set.inter_subset_left),
      Set.disjoint_left.mpr fun v hv hvT => hBy ⟨v, hvT⟩
        (Filter.mem_of_superset hv (Set.inter_subset_right.trans (Set.iInter_subset B ⟨v, hvT⟩)))⟩
  have hclopen_F : ∀ W : Set (Ultrafilter ℕ), IsOpen W → F ⊆ W →
      ∃ A : Set ℕ, F ⊆ {v : Ultrafilter ℕ | A ∈ v} ∧ {v : Ultrafilter ℕ | A ∈ v} ⊆ W :=
    fun W hW hFW => by
      have hfor : ∀ k : Fin N, ∃ B : Set ℕ, B ∈ ω k ∧ {v : Ultrafilter ℕ | B ∈ v} ⊆ W := fun k => by
        obtain ⟨_, ⟨B, rfl⟩, hk, hsub⟩ :=
          ultrafilterBasis_is_basis.mem_nhds_iff.mp (hW.mem_nhds (hFW ⟨k, rfl⟩))
        exact ⟨B, hk, hsub⟩
      choose B hBk hBW using hfor
      let A : Set ℕ := ⋃ k : Fin N, B k
      refine ⟨A, ?_, fun v hv => ?_⟩
      · rintro _ ⟨k, rfl⟩; exact Filter.mem_of_superset (hBk k) (Set.subset_iUnion B k)
      · have hbu : (⋃ k ∈ (Set.univ : Set (Fin N)), B k) ∈ v := by simpa [A] using hv
        have hfu : (Set.univ : Set (Fin N)).Finite := Set.finite_univ
        obtain ⟨k, _, hk⟩ := (v.finite_biUnion_mem_iff hfu).mp hbu
        exact hBW k hk
  have _ : CompactSpace K := ⟨by
    rw [← Set.image_univ_of_surjective hq_surj]
    exact isCompact_univ.image hq_cont⟩
  have _ : T2Space K := ⟨fun s₁ s₂ hne => by
    obtain ⟨u₁, rfl⟩ := hq_surj s₁
    obtain ⟨u₂, rfl⟩ := hq_surj s₂
    have hnrel : ¬ rel u₁ u₂ := mt (hq_eq u₁ u₂).mpr hne
    by_cases h₁ : u₁ ∈ F
    · have h₂ : u₂ ∉ F := fun h => hnrel (Or.inr ⟨h₁, h⟩)
      obtain ⟨A, hAu₂, _, hAF⟩ := hclopen_miss u₂ hFfin h₂ Set.univ isOpen_univ trivial
      let V₂ : Set (Ultrafilter ℕ) := {v | A ∈ v}
      let V₁ : Set (Ultrafilter ℕ) := {v | Aᶜ ∈ v}
      have hFV₁ : F ⊆ V₁ := fun v hv =>
        Ultrafilter.compl_mem_iff_notMem.mpr fun hAv => Set.disjoint_left.mp hAF hAv hv
      refine ⟨q '' V₁, q '' V₂,
        isOpen_coinduced.mpr ((hsat_cont hFV₁).symm ▸ ultrafilter_isOpen_basic Aᶜ),
        isOpen_coinduced.mpr ((hsat_miss hAF).symm ▸ ultrafilter_isOpen_basic A),
        ⟨u₁, hFV₁ h₁, rfl⟩, ⟨u₂, hAu₂, rfl⟩,
        Set.disjoint_left.mpr (by
          rintro _ ⟨v, hv₁, rfl⟩ hv₂
          have hv₂' : v ∈ V₂ := (hsat_miss hAF).subset hv₂
          exact v.neBot.1 (Filter.empty_mem_iff_bot.mp
            (Set.inter_compl_self A ▸ Filter.inter_mem hv₂' hv₁)))⟩
    · by_cases h₂ : u₂ ∈ F
      · obtain ⟨A, hAu₁, _, hAF⟩ := hclopen_miss u₁ hFfin h₁ Set.univ isOpen_univ trivial
        let V₁ : Set (Ultrafilter ℕ) := {v | A ∈ v}
        let V₂ : Set (Ultrafilter ℕ) := {v | Aᶜ ∈ v}
        have hFV₂ : F ⊆ V₂ := fun v hv =>
          Ultrafilter.compl_mem_iff_notMem.mpr fun hAv => Set.disjoint_left.mp hAF hAv hv
        refine ⟨q '' V₁, q '' V₂,
          isOpen_coinduced.mpr ((hsat_miss hAF).symm ▸ ultrafilter_isOpen_basic A),
          isOpen_coinduced.mpr ((hsat_cont hFV₂).symm ▸ ultrafilter_isOpen_basic Aᶜ),
          ⟨u₁, hAu₁, rfl⟩, ⟨u₂, hFV₂ h₂, rfl⟩,
          Set.disjoint_left.mpr (by
            rintro _ ⟨v, hv₁, rfl⟩ hv₂
            have hv₂' : v ∈ V₂ := (hsat_cont hFV₂).subset hv₂
            exact v.neBot.1 (Filter.empty_mem_iff_bot.mp
              (Set.inter_compl_self A ▸ Filter.inter_mem hv₁ hv₂')))⟩
      · obtain ⟨A, hAu₁, _, hAT⟩ := hclopen_miss u₁ (hFfin.insert u₂)
          (fun h => h.elim (fun e => hnrel (Or.inl e)) h₁) Set.univ isOpen_univ trivial
        obtain ⟨B, hBu₂, hBAc, hBF⟩ := hclopen_miss u₂ hFfin h₂ {v | Aᶜ ∈ v}
          (ultrafilter_isOpen_basic Aᶜ)
          (Ultrafilter.compl_mem_iff_notMem.mpr fun hAu₂ =>
            Set.disjoint_left.mp hAT hAu₂ (Set.mem_insert u₂ F))
        have hAF : Disjoint {v : Ultrafilter ℕ | A ∈ v} F :=
          hAT.mono_right (Set.subset_insert u₂ F)
        refine ⟨q '' {v | A ∈ v}, q '' {v | B ∈ v},
          isOpen_coinduced.mpr ((hsat_miss hAF).symm ▸ ultrafilter_isOpen_basic A),
          isOpen_coinduced.mpr ((hsat_miss hBF).symm ▸ ultrafilter_isOpen_basic B),
          ⟨u₁, hAu₁, rfl⟩, ⟨u₂, hBu₂, rfl⟩,
          Set.disjoint_left.mpr (by
            rintro _ ⟨v, hvA, rfl⟩ hvB
            have hvAc : Aᶜ ∈ v := hBAc ((hsat_miss hBF).subset hvB)
            exact v.neBot.1 (Filter.empty_mem_iff_bot.mp
              (Set.inter_compl_self A ▸ Filter.inter_mem hvA hvAc)))⟩⟩
  have hclopen_nhds : ∀ (y : K) (U : Set K), IsOpen U → y ∈ U →
      ∃ C : Set K, IsClopen C ∧ y ∈ C ∧ C ⊆ U := fun y U hU hyU => by
    obtain ⟨u, rfl⟩ := hq_surj y
    by_cases hu : u ∈ F
    · have hFU : F ⊆ q ⁻¹' U := fun v hv => by
        have heq : q v = q u := (hq_eq v u).mpr (Or.inr ⟨hv, hu⟩)
        change q v ∈ U; rwa [heq]
      obtain ⟨A, hFA, hAU⟩ := hclopen_F (q ⁻¹' U) (hU.preimage hq_cont) hFU
      have hopen : IsOpen (q '' {v | A ∈ v}) :=
        isOpen_coinduced.mpr ((hsat_cont hFA).symm ▸ ultrafilter_isOpen_basic A)
      have hclosed : IsClosed (q '' {v | A ∈ v}) :=
        ((ultrafilter_isClosed_basic A).isCompact.image hq_cont).isClosed
      exact ⟨q '' {v | A ∈ v}, ⟨hclosed, hopen⟩, ⟨u, hFA hu, rfl⟩,
        by rintro _ ⟨v, hv, rfl⟩; exact hAU hv⟩
    · obtain ⟨A, hAu, hAU, hAF⟩ :=
        hclopen_miss u hFfin hu (q ⁻¹' U) (hU.preimage hq_cont) hyU
      exact ⟨q '' {v | A ∈ v},
        ⟨((ultrafilter_isClosed_basic A).isCompact.image hq_cont).isClosed,
         isOpen_coinduced.mpr ((hsat_miss hAF).symm ▸ ultrafilter_isOpen_basic A)⟩,
        ⟨u, hAu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hAU hv⟩
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let k0 : Fin N := ⟨0, by omega⟩
  let k1 : Fin N := ⟨1, hN⟩
  let s0 : K := q (ω k0)
  let x (n : ℕ) : K := q (pure n)
  have hpure_notF : ∀ n : ℕ, pure n ∉ F := by rintro n ⟨k, hk⟩; exact hω_np k n hk
  have hx_inj : Function.Injective x := fun m n h => by
    rcases (hq_eq (pure m) (pure n)).mp h with heq | ⟨hmF, _⟩
    · exact Ultrafilter.pure_injective heq
    · exact False.elim (hpure_notF m hmF)
  have hx_dense : DenseRange x := hq_surj.denseRange.comp (denseRange_pure (α := ℕ)) hq_cont
  let μ : Measure K := atomicProb x
  have _ : IsProbabilityMeasure μ := atomicProb_isProb x
  have _ : μ.Regular := atomicProb_regular x
  have hsupp : μ.support = Set.univ := atomicProb_support_univ hx_dense
  obtain ⟨_, _, hms0, hinf0⟩ := essentialMultiplicity_eq_gelfandFiber_encard μ
  have hminf : essentialMultiplicityAtInfty μ = 0 := hinf0.mpr (by rw [hsupp]; exact isCompact_univ)
  let Ek (k : Fin N) : Set K := q '' ({v : Ultrafilter ℕ | modClass N k ∈ v} \ F)
  have hEk_open : ∀ k, IsOpen (Ek k) := fun k =>
    isOpen_coinduced.mpr ((hsat_miss Set.disjoint_sdiff_left).symm ▸
      (ultrafilter_isOpen_basic (modClass N k)).sdiff hFfin.isClosed)
  have hEk_disj : Pairwise (fun i j => Disjoint (Ek i) (Ek j)) := fun i j hij =>
    Set.disjoint_left.mpr (by
      rintro _ ⟨v, ⟨hvi, _⟩, rfl⟩ hj
      have hvj : v ∈ {u : Ultrafilter ℕ | modClass N j ∈ u} \ F :=
        (hsat_miss Set.disjoint_sdiff_left).subset hj
      exact v.neBot.1 (Filter.empty_mem_iff_bot.mp
        ((modClass_disjoint hij).inter_eq ▸ Filter.inter_mem hvi hvj.1)))
  have hEk_acc : ∀ (k : Fin N) (U : Set K), IsOpen U → s0 ∈ U → 0 < μ (Ek k ∩ U) :=
    fun k U hU hs0U => by
      rw [atomicProb_pos_iff x ((hEk_open k).measurableSet.inter hU.measurableSet)]
      have hωU : ω k ∈ q ⁻¹' U := by
        have heq : q (ω k) = s0 := (hq_eq (ω k) (ω k0)).mpr (Or.inr ⟨⟨k, rfl⟩, ⟨k0, rfl⟩⟩)
        change q (ω k) ∈ U; rwa [heq]
      obtain ⟨n, hnU, hnm⟩ := (denseRange_pure (α := ℕ)).exists_mem_open
        ((hU.preimage hq_cont).inter (ultrafilter_isOpen_basic (modClass N k)))
        ⟨ω k, hωU, hω_mod k⟩
      exact ⟨n, ⟨pure n, ⟨hnm, hpure_notF n⟩, rfl⟩, hnU⟩
  have hms0_eq : essentialMultiplicity μ s0 = (N : ℕ∞) := by
    have hgeN : (N : ℕ∞) ≤ essentialMultiplicity μ s0 :=
      (le_onePointMult_iff μ (s0 : OnePoint K) N).mpr
        ((hasOnePointMultAtLeast_coe μ s0 N).mpr
          ⟨Ek, fun k => (hEk_open k).measurableSet, hEk_disj, hEk_acc⟩)
    refine le_antisymm ?_ hgeN
    by_contra hgt
    have hge : ((N + 1 : ℕ) : ℕ∞) ≤ onePointMult μ (s0 : OnePoint K) := by
      change ((N + 1 : ℕ) : ℕ∞) ≤ essentialMultiplicity μ s0
      cases hc : essentialMultiplicity μ s0 with
      | top => exact le_top
      | coe m =>
        rw [hc] at hgt
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
    obtain ⟨E, hEm, hEd, hEpos⟩ :=
      (hasOnePointMultAtLeast_coe μ s0 (N + 1)).mp
        ((le_onePointMult_iff μ (s0 : OnePoint K) _).mp hge)
    let A (j : Fin (N + 1)) : Set ℕ := x ⁻¹' E j
    classical
    let hit : Finset (Fin (N + 1)) := Finset.univ.filter fun j => ∃ k : Fin N, A j ∈ ω k
    have hhit_le : hit.card ≤ N := by
      have hsub : hit ⊆ Finset.univ.biUnion fun k : Fin N =>
          Finset.univ.filter fun j : Fin (N + 1) => A j ∈ ω k := fun j hj => by
        obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hk⟩⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_sum fun k _ => Finset.card_le_one.mpr fun i hi j hj => ?_).trans
        (by simp)
      by_contra hne
      have hdisj : Disjoint (A i) (A j) :=
        Set.disjoint_left.mpr fun n h1 h2 => Set.disjoint_left.mp (hEd hne) h1 h2
      exact (ω k).neBot.1 (Filter.empty_mem_iff_bot.mp (hdisj.inter_eq ▸
        Filter.inter_mem (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (N + 1), ∀ k : Fin N, A j₀ ∉ ω k := by
      by_contra hall
      have hsub : (Finset.univ : Finset (Fin (N + 1))) ⊆ hit := fun j _ =>
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by_contra fun hn => hall ⟨j, fun k hk => hn ⟨k, hk⟩⟩⟩
      have := (by simpa using Finset.card_le_card hsub : N + 1 ≤ hit.card)
      omega
    have hFsub : F ⊆ {v : Ultrafilter ℕ | (A j₀)ᶜ ∈ v} := by
      rintro _ ⟨k, rfl⟩; exact Ultrafilter.compl_mem_iff_notMem.mpr (hj₀ k)
    let U : Set K := q '' {v : Ultrafilter ℕ | (A j₀)ᶜ ∈ v}
    have hUo : IsOpen U :=
      isOpen_coinduced.mpr ((hsat_cont hFsub).symm ▸ ultrafilter_isOpen_basic (A j₀)ᶜ)
    have hs0U : s0 ∈ U := ⟨ω k0, hFsub ⟨k0, rfl⟩, rfl⟩
    obtain ⟨n, hnE, hnU⟩ :=
      (atomicProb_pos_iff x ((hEm j₀).inter hUo.measurableSet)).mp (hEpos j₀ U hUo hs0U)
    have hnc : pure n ∈ {v : Ultrafilter ℕ | (A j₀)ᶜ ∈ v} := (hsat_cont hFsub).subset hnU
    exact hnc hnE
  have hms_other : ∀ s : K, s ≠ s0 → essentialMultiplicity μ s = 1 := fun s hne => by
    obtain ⟨u, rfl⟩ := hq_surj s
    have huF : u ∉ F := fun hu => hne ((hq_eq u (ω k0)).mpr (Or.inr ⟨hu, ⟨k0, rfl⟩⟩))
    have hge1 : (1 : ℕ∞) ≤ essentialMultiplicity μ (q u) := by
      have hne0 := mt (hms0 (q u)).mp (by simp [hsupp])
      cases hc : essentialMultiplicity μ (q u) with
      | top => exact le_top
      | coe m => exact_mod_cast Nat.pos_of_ne_zero fun h => hne0 (by simp [hc, h])
    refine le_antisymm ?_ hge1
    by_contra hgt
    have hge2 : ((2 : ℕ) : ℕ∞) ≤ onePointMult μ ((q u) : OnePoint K) := by
      change ((2 : ℕ) : ℕ∞) ≤ essentialMultiplicity μ (q u)
      cases hc : essentialMultiplicity μ (q u) with
      | top => exact le_top
      | coe m =>
        rw [hc] at hgt
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
    obtain ⟨E, hEm, hEd, hEpos⟩ :=
      (hasOnePointMultAtLeast_coe μ (q u) 2).mp
        ((le_onePointMult_iff μ ((q u) : OnePoint K) 2).mp hge2)
    let A : Set ℕ := x ⁻¹' E 0
    by_cases hAu : A ∈ u
    · let V : Set (Ultrafilter ℕ) := {v | A ∈ v} \ F
      have hUo : IsOpen (q '' V) := isOpen_coinduced.mpr
        ((hsat_miss Set.disjoint_sdiff_left).symm ▸
          (ultrafilter_isOpen_basic A).sdiff hFfin.isClosed)
      obtain ⟨n, hn1, hnU⟩ := (atomicProb_pos_iff x ((hEm 1).inter hUo.measurableSet)).mp
        (hEpos 1 (q '' V) hUo ⟨u, ⟨hAu, huF⟩, rfl⟩)
      have hn0 : x n ∈ E 0 := ((hsat_miss Set.disjoint_sdiff_left).subset hnU).1
      exact Set.disjoint_left.mp (hEd Fin.zero_ne_one) hn0 hn1
    · let V : Set (Ultrafilter ℕ) := {v | Aᶜ ∈ v} \ F
      have hUo : IsOpen (q '' V) := isOpen_coinduced.mpr
        ((hsat_miss Set.disjoint_sdiff_left).symm ▸
          (ultrafilter_isOpen_basic Aᶜ).sdiff hFfin.isClosed)
      obtain ⟨n, hn0, hnU⟩ := (atomicProb_pos_iff x ((hEm 0).inter hUo.measurableSet)).mp
        (hEpos 0 (q '' V) hUo ⟨u, ⟨Ultrafilter.compl_mem_iff_notMem.mpr hAu, huF⟩, rfl⟩)
      exact ((hsat_miss Set.disjoint_sdiff_left).subset hnU).1 hn0
  have hnot_ed : ¬ ExtremallyDisconnected K := fun hed => by
    have hcl_open : IsOpen (closure (Ek k0)) := hed.open_closure (Ek k0) (hEk_open k0)
    have hs0_cl : s0 ∈ closure (Ek k0) := mem_closure_iff.mpr fun U hU hs0U => by
      obtain ⟨n, hn0, hnU⟩ :=
        (atomicProb_pos_iff x ((hEk_open k0).measurableSet.inter hU.measurableSet)).mp
          (hEk_acc k0 U hU hs0U)
      exact ⟨x n, hnU, hn0⟩
    obtain ⟨n, hn1, hncl⟩ :=
      (atomicProb_pos_iff x ((hEk_open k1).measurableSet.inter hcl_open.measurableSet)).mp
        (hEk_acc k1 (closure (Ek k0)) hcl_open hs0_cl)
    obtain ⟨y, hy1, hy0⟩ := mem_closure_iff.mp hncl (Ek k1) (hEk_open k1) hn1
    exact Set.disjoint_left.mp (hEk_disj (fun h => by simp [k0, k1] at h)) hy0 hy1
  have hnot_iso :
      ¬ ∃ e : C₀(K, ℂ) ≃ₗ[ℂ] Lp ℂ ∞ μ, ∀ f₁ f₂ : C₀(K, ℂ), e (f₁ * f₂) = e f₁ • e f₂ := by
    rintro ⟨e, hmul⟩
    have hxn_pos : ∀ n : ℕ, 0 < μ {x n} := fun n =>
      (atomicProb_pos_iff x isClosed_singleton.measurableSet).mpr ⟨n, rfl⟩
    classical
    have hae_iff : ∀ h₁ h₂ : Lp ℂ ∞ μ, h₁ = h₂ ↔ ∀ n : ℕ, (h₁ : K → ℂ) (x n) = (h₂ : K → ℂ) (x n) :=
      fun h₁ h₂ => by
        refine ⟨fun heq n => by rw [heq], fun hall => Lp.ext_iff.mpr ?_⟩
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {y : K | (h₁ : K → ℂ) y ≠ (h₂ : K → ℂ) y} ⊆ (Set.range x)ᶜ := by
          rintro y hy ⟨n, rfl⟩; exact hy (hall n)
        refine measure_mono_null hsub ?_
        have hrm : MeasurableSet (Set.range x) := by
          have : Set.range x = ⋃ n : ℕ, ({x n} : Set K) := by ext y; simp [eq_comm]
          rw [this]; exact MeasurableSet.iUnion fun _ => isClosed_singleton.measurableSet
        have hcm : MeasurableSet (Set.range x)ᶜ := hrm.compl
        exact nonpos_iff_eq_zero.mp (not_lt.mp fun hp => by
          obtain ⟨n, hn⟩ := (atomicProb_pos_iff x hcm).mp hp
          exact hn ⟨n, rfl⟩)
    have hmul_pt : ∀ (h₁ h₂ : Lp ℂ ∞ μ) (n : ℕ),
        ((h₁ • h₂ : Lp ℂ ∞ μ) : K → ℂ) (x n) = (h₁ : K → ℂ) (x n) * (h₂ : K → ℂ) (x n) :=
      fun h₁ h₂ n => by
        by_contra hne
        have hae := linftyMul_ae μ h₁ h₂
        have h0 : μ {y : K | ((h₁ • h₂ : Lp ℂ ∞ μ) : K → ℂ) y ≠ h₁ y * h₂ y} = 0 := ae_iff.mp hae
        exact (hxn_pos n).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) h0)
    have hind_pt : ∀ (E : Set K) (hE : MeasurableSet E) (n : ℕ),
        (linftyInd μ E hE : K → ℂ) (x n) = if x n ∈ E then 1 else 0 := fun E hE n => by
      by_contra hne
      have h0 : μ {y : K | (linftyInd μ E hE : K → ℂ) y ≠ E.indicator (fun _ => (1 : ℂ)) y} = 0 :=
        ae_iff.mp (linftyInd_ae μ E hE)
      have hmem : x n ∈
          {y : K | (linftyInd μ E hE : K → ℂ) y ≠ E.indicator (fun _ => (1 : ℂ)) y} :=
        fun h => hne (by rw [h]; by_cases hm : x n ∈ E <;> simp [Set.indicator, hm])
      exact (hxn_pos n).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hmem) h0)
    have clopenC0 : ∀ C : Set K, IsClopen C →
        ∃ p : C₀(K, ℂ), p * p = p ∧ ∀ y : K, p y = if y ∈ C then 1 else 0 := fun C hC => by
      classical
      let fn (y : K) : ℂ := if y ∈ C then 1 else 0
      have hcont : Continuous fn := continuous_iff_continuousAt.mpr fun y => by
            by_cases hy : y ∈ C
            · exact continuousAt_const.congr
                (Filter.mem_of_superset (hC.2.mem_nhds hy) fun z hz => (if_pos hz).symm)
            · exact continuousAt_const.congr
                (Filter.mem_of_superset (hC.1.isOpen_compl.mem_nhds hy) fun z hz =>
                  (if_neg hz).symm)
      let p : C₀(K, ℂ) := ⟨⟨fn, hcont⟩, by simp [cocompact_eq_bot]⟩
      refine ⟨p, ?_, fun _ => rfl⟩
      ext y; change fn y * fn y = fn y
      by_cases hy : y ∈ C <;> simp [fn, hy]
    refine hnot_ed ⟨fun V hVo => ?_⟩
    let B : Set ℕ := {n : ℕ | ∃ p : C₀(K, ℂ), p * p = p ∧ (∀ y, y ∉ V → p y = 0) ∧
      (e p : K → ℂ) (x n) = 1}
    let E : Set K := x '' B
    have hEm : MeasurableSet E := by
      have : E = ⋃ n : ℕ, if n ∈ B then ({x n} : Set K) else ∅ := by
        ext y; simp only [E, Set.mem_image, Set.mem_iUnion]
        constructor
        · rintro ⟨n, hn, rfl⟩; exact ⟨n, by rw [if_pos hn]; rfl⟩
        · rintro ⟨n, hn⟩; by_cases h : n ∈ B
          · rw [if_pos h] at hn; exact ⟨n, h, hn.symm⟩
          · rw [if_neg h] at hn; exact hn.elim
      rw [this]
      refine MeasurableSet.iUnion fun n => ?_
      by_cases h : n ∈ B
      · rw [if_pos h]; exact isClosed_singleton.measurableSet
      · rw [if_neg h]; exact MeasurableSet.empty
    let g : Lp ℂ ∞ μ := linftyInd μ E hEm
    have hg_pt : ∀ n : ℕ, (g : K → ℂ) (x n) = if n ∈ B then 1 else 0 := fun n => by
      rw [hind_pt E hEm n]
      have : x n ∈ E ↔ n ∈ B := ⟨fun ⟨m, hm, hmn⟩ => hx_inj hmn ▸ hm, fun hn => ⟨n, hn, rfl⟩⟩
      by_cases h : n ∈ B <;> simp [this, h]
    let f : C₀(K, ℂ) := e.symm g
    have hef : e f = g := e.apply_symm_apply g
    have hf_idem : f * f = f := e.injective (by
      rw [hmul, hef, ← linftyInd_inter μ hEm hEm]
      exact Lp.ext_iff.mpr (by
        filter_upwards [linftyInd_ae μ (E ∩ E) (hEm.inter hEm), linftyInd_ae μ E hEm]
          with y h1 h2
        rw [h1, h2, Set.inter_self]))
    have hf_01 : ∀ y : K, f y = 0 ∨ f y = 1 := fun y => by
      have h : f y * (f y - 1) = 0 := by
        have := DFunLike.congr_fun hf_idem y
        change f y * f y = f y at this
        linear_combination this
      exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp
    let W : Set K := {y : K | f y = 1}
    have hWc : IsClosed W := isClosed_eq f.continuous continuous_const
    have hWo : IsOpen W := by
      have : W = {y : K | f y ≠ 0} := by
        ext y; rcases hf_01 y with h0 | h1
        · simp [W, h0]
        · simp [W, h1]
      rw [this]; exact (isClosed_eq f.continuous continuous_const).isOpen_compl
    have hVW : V ⊆ W := fun y hyV => by
      obtain ⟨C, hCc, hyC, hCV⟩ := hclopen_nhds y V hVo hyV
      obtain ⟨p, hp_idem, hp_val⟩ := clopenC0 C hCc
      have hp_out : ∀ z, z ∉ V → p z = 0 := fun z hz => by
        rw [hp_val z, if_neg (fun h => hz (hCV h))]
      have hpg : e (p * f) = e p := (hae_iff _ _).mpr fun n => by
        rw [hmul, hef, hmul_pt, hg_pt]
        have hid : (e p : K → ℂ) (x n) * ((e p : K → ℂ) (x n) - 1) = 0 := by
          have := hmul_pt (e p) (e p) n
          rw [← hmul, hp_idem] at this
          linear_combination this.symm
        rcases mul_eq_zero.mp hid with h0 | h1
        · simp [h0]
        · have he1 : (e p : K → ℂ) (x n) = 1 := sub_eq_zero.mp h1
          have hnB : n ∈ B := ⟨p, hp_idem, hp_out, he1⟩
          rw [if_pos hnB, mul_one]
      have hpf : p * f = p := e.injective hpg
      have hy := DFunLike.congr_fun hpf y
      change p y * f y = p y at hy
      rw [hp_val y, if_pos hyC, one_mul] at hy
      exact hy
    have hWcl : W ⊆ closure V := fun y hyW => by
      by_contra hny
      obtain ⟨C, hCc, hyC, hCcl⟩ :=
        hclopen_nhds y (closure V)ᶜ isClosed_closure.isOpen_compl hny
      obtain ⟨p, _, hp_val⟩ := clopenC0 C hCc
      have hpg0 : e (p * f) = 0 := (hae_iff _ _).mpr fun n => by
        rw [hmul, hef, hmul_pt, hg_pt]
        have hz0 : ((0 : Lp ℂ ∞ μ) : K → ℂ) (x n) = 0 := by
          by_contra hne
          exact (hxn_pos n).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne)
            (ae_iff.mp (Lp.coeFn_zero ℂ ∞ μ)))
        rw [hz0]
        by_cases hnB : n ∈ B
        · have ⟨r, _, hr_out, hr1⟩ := hnB
          have hpr : p * r = 0 := by
            ext z; change p z * r z = 0
            by_cases hzC : z ∈ C
            · rw [hr_out z (fun hzV => hCcl hzC (subset_closure hzV)), mul_zero]
            · rw [hp_val z, if_neg hzC, zero_mul]
          have hmul0 := hmul_pt (e p) (e r) n
          rw [← hmul, hpr, map_zero, hz0, hr1, mul_one] at hmul0
          rw [if_pos hnB, hmul0.symm, zero_mul]
        · rw [if_neg hnB, mul_zero]
      have hpf0 : p * f = 0 := e.injective (hpg0.trans (map_zero e).symm)
      have hy := DFunLike.congr_fun hpf0 y
      change p y * f y = 0 at hy
      have hfy1 : f y = 1 := hyW
      rw [hp_val y, if_pos hyC, hfy1, mul_one] at hy
      exact one_ne_zero hy
    have hcl_eq : closure V = W := Set.Subset.antisymm (closure_minimal hVW hWc) hWcl
    rwa [hcl_eq]
  have hupper : (∀ s : K, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
      essentialMultiplicityAtInfty μ ≤ (N : ℕ∞) :=
    ⟨fun s => by
      by_cases hs : s = s0
      · rw [hs, hms0_eq]
      · rw [hms_other s hs]; exact_mod_cast (by omega : 1 ≤ N),
     by rw [hminf]; exact bot_le⟩
  have hflat : IsStrictlyFlat (c0LinftyAction μ) :=
    ((mathoverflow_461210 μ).out 0 4).mpr (by exact ⟨N, hupper⟩)
  have hnot_mf : ¬ IsMetricallyFlat (c0LinftyAction μ) := fun hmf => by
    have hm := ((linfty_metricallyFlat_iff μ (IsProbabilityMeasure.ne_zero μ)).out 0 2).mp hmf
    have hle1 := hm.2 s0
    rw [hms0_eq] at hle1
    have : N ≤ 1 := by exact_mod_cast hle1
    omega
  have hbds := linfty_strictInjectivityConst_bounds μ (by omega : 1 ≤ N) hupper
    (Or.inl ⟨s0, le_of_eq hms0_eq.symm⟩)
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ, s0,
    inferInstance, inferInstance, hsupp, hms0_eq, hms_other, hminf, hflat, hnot_mf,
    hbds.2.1, hbds.2.2.2.1 (by rw [hsupp]; exact isCompact_univ), hnot_ed, hnot_iso⟩

/-- **Theorem 16 (First-countable and metrizable collapse to finite support).**
If `S` is a first-countable (in particular, metrizable) locally compact Hausdorff space and `μ` is a
finite regular Borel measure on `S`, then strict flatness of `L_∞(S, μ)` over `C_0(S)`, metric
flatness of `L_∞(S, μ)` over `C_0(S)`, and finiteness of `supp(μ)` are all equivalent. -/
theorem strictlyFlat_iff_finite_support_of_firstCountable {S : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [FirstCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] :
    [IsStrictlyFlat (c0LinftyAction μ),
     IsMetricallyFlat (c0LinftyAction μ),
     μ.support.Finite].TFAE := by
  tfae_have 2 → 1 :=
    fun hmf X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso TX _ _ ιX hTX TY _ _ ιY hTY =>
    let ⟨op, htmul, hop_iso⟩ := hmf X actX hX Y actY hY ξ hξ hiso TX ιX hTX TY ιY hTY
    ⟨op, 1, htmul, zero_lt_one, fun u => by
      rw [one_mul, hop_iso.norm_map_of_map_zero (map_zero op) u]⟩
  tfae_have 3 → 2 := fun hfin => by
    rcases eq_or_ne μ 0 with rfl | hμ
    · intro X _ _ _ actX _ Y _ _ _ actY _ ξ hξ _ TX _ _ ιX hTX TY _ _ ιY hTY
      have hzero : ∀ g : Lp ℂ ∞ (0 : Measure S), g = 0 := fun g =>
      Lp.ext_iff.mpr (by rw [Filter.EventuallyEq, ae_iff]; simp)
      have hnorm0 : ∀ {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
          (actZ : Z → C₀(S, ℂ) → Z) (t : TensorProduct ℂ Z (Lp ℂ ∞ (0 : Measure S))),
          modProjTensorNorm actZ (c0LinftyAction 0) t = 0 := fun actZ t => by
        have ht0 : t = 0 := TensorProduct.induction_on t rfl
          (fun z g => by rw [hzero g, TensorProduct.tmul_zero])
          (fun _ _ e₁ e₂ => by rw [e₁, e₂, add_zero])
        rw [ht0]
        exact le_antisymm
          ((csInf_le (modProjSet_bddBelow _ _ _) ⟨0, Submodule.zero_mem _, rfl⟩).trans
            ((csInf_le (projRepSet_bddBelow _ _ _)
              ⟨0, Fin.elim0, Fin.elim0, by simp, rfl⟩).trans_eq (by simp)))
          (modProjTensorNorm_nonneg _ _ _)
      obtain ⟨op, hopt, _⟩ :=
        lift_op_on_tensors (actF := c0LinftyAction (0 : Measure S)) hξ hTX hTY
      refine ⟨op, fun x z => hopt (TensorProduct.tmul ℂ x z),
        AddMonoidHomClass.isometry_of_norm op fun u =>
        hTX.2.1.induction_on u (isClosed_eq (continuous_norm.comp op.continuous) continuous_norm)
          fun t => ?_⟩
      rw [hopt t, hTX.2.2, hTY.2.2, hnorm0, hnorm0]
    · have hcrit : IsCompact μ.support ∧ ∀ s : S, essentialMultiplicity μ s ≤ 1 :=
        ⟨hfin.isCompact, fun s => by
      by_contra hgt
      have hge2 : ((2 : ℕ) : ℕ∞) ≤ onePointMult μ (s : OnePoint S) := by
        change ((2 : ℕ) : ℕ∞) ≤ essentialMultiplicity μ s
        cases hc : essentialMultiplicity μ s with
        | top => exact le_top
        | coe m =>
          rw [hc] at hgt
          exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (by exact_mod_cast hgt))
      obtain ⟨E, _, hEd, hEpos⟩ :=
        (hasOnePointMultAtLeast_coe μ s 2).mp ((le_onePointMult_iff μ (s : OnePoint S) 2).mp hge2)
      let U : Set S := (μ.support \ {s})ᶜ
      have hUo : IsOpen U := (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
      have hsU : s ∈ U := fun h => h.2 rfl
      have hsub0 : U \ {s} ⊆ (μ.support)ᶜ := fun y ⟨hyU, hys⟩ hysupp => hyU ⟨hysupp, hys⟩
      have hnull : μ (U \ {s}) = 0 := measure_mono_null hsub0 (support_compl_measure_zero μ)
      by_cases hs0 : s ∈ E 0
      · have hsub : E 1 ∩ U ⊆ U \ {s} := fun y ⟨hy1, hyU⟩ =>
          ⟨hyU, fun h => Set.disjoint_left.mp (hEd Fin.zero_ne_one) (h ▸ hs0) hy1⟩
        exact (hEpos 1 U hUo hsU).ne' (measure_mono_null hsub hnull)
      · have hsub : E 0 ∩ U ⊆ U \ {s} := fun y ⟨hy0, hyU⟩ => ⟨hyU, fun h => hs0 (h ▸ hy0)⟩
        exact (hEpos 0 U hUo hsU).ne' (measure_mono_null hsub hnull)⟩
      exact ((linfty_metricallyFlat_iff μ hμ).out 0 2).mpr hcrit
  tfae_have 1 → 3 := fun hflat => by
    by_contra hinf
    have hno := ((essentialMultiplicity_automatic_uniform_bound μ).out 0 2).mp
      ((linfty_strictlyFlat_iff μ).mp hflat)
    have hinf' : μ.support.Infinite := hinf
    by_cases hacc : ∃ s0 ∈ μ.support, ∀ U : Set S, IsOpen U → s0 ∈ U →
        ∃ y ∈ μ.support, y ∈ U ∧ y ≠ s0
    · obtain ⟨s0, _, hs0⟩ := hacc
      obtain ⟨B, hBbasis⟩ := (𝓝 s0).exists_antitone_basis
      let V (m : ℕ) : Set S := interior (B m)
      have hVo : ∀ m, IsOpen (V m) := fun _ => isOpen_interior
      have hs0V : ∀ m, s0 ∈ V m := fun m =>
        mem_interior_iff_mem_nhds.mpr (hBbasis.1.mem_of_mem trivial)
      have hVanti : Antitone V := fun _ _ h => interior_mono (hBbasis.2 h)
      have hVsub : ∀ U : Set S, IsOpen U → s0 ∈ U → ∃ m : ℕ, V m ⊆ U := fun U hU hsU => by
        obtain ⟨m, _, hm⟩ := hBbasis.1.mem_iff.mp (hU.mem_nhds hsU)
        exact ⟨m, interior_subset.trans hm⟩
      have hstep : ∀ k : ℕ, ∃ (R : Set S) (k' : ℕ),
          k < k' ∧ IsOpen R ∧ 0 < μ R ∧ R ⊆ V k ∧ Disjoint R (V k') := fun k => by
        obtain ⟨y, hys, hyV, hyne⟩ := hs0 (V k) (hVo k) (hs0V k)
        obtain ⟨A₁, A₂, hA₁, hA₂, hyA₁, hsA₂, hdisj⟩ := t2_separation hyne
        obtain ⟨m, hm⟩ := hVsub A₂ hA₂ hsA₂
        let k' : ℕ := max (k + 1) m
        let R : Set S := A₁ ∩ V k
        have hRo : IsOpen R := hA₁.inter (hVo k)
        have hRpos : 0 < μ R :=
          (Measure.mem_support_iff_forall y).mp hys R (hRo.mem_nhds ⟨hyA₁, hyV⟩)
        exact ⟨R, k', lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _),
          hRo, hRpos, Set.inter_subset_right,
          hdisj.mono Set.inter_subset_left ((hVanti (le_max_right _ _)).trans hm)⟩
      let kseq : ℕ → ℕ := Nat.rec 0 fun _ prev => (hstep prev).choose_spec.choose
      have hk_mono : StrictMono kseq :=
        strictMono_nat_of_lt_succ fun q => (hstep (kseq q)).choose_spec.choose_spec.1
      let R (q : ℕ) : Set S := (hstep (kseq q)).choose
      have hRspec := fun q => (hstep (kseq q)).choose_spec.choose_spec
      have hRdisj : Pairwise (fun a b => Disjoint (R a) (R b)) := by
        have hlt : ∀ {a b : ℕ}, a < b → Disjoint (R a) (R b) := fun {a b} hab =>
          (hRspec a).2.2.2.2.mono_right
            ((hRspec b).2.2.2.1.trans (hVanti (hk_mono.monotone (Nat.succ_le_of_lt hab))))
        exact fun a b hab => (lt_or_gt_of_ne hab).elim hlt fun h => (hlt h).symm
      let D (j : ℕ) : Set S := ⋃ m : ℕ, R (Nat.pair j m)
      refine hno ⟨D, fun j => MeasurableSet.iUnion fun m => (hRspec _).2.1.measurableSet,
        fun i j hij => Set.disjoint_left.mpr fun s hsi hsj => by
          obtain ⟨m₁, h₁⟩ := Set.mem_iUnion.mp hsi
          obtain ⟨m₂, h₂⟩ := Set.mem_iUnion.mp hsj
          exact Set.disjoint_left.mp (hRdisj fun heq => hij (by
            have := congrArg (fun n => (Nat.unpair n).1) heq
            simpa [Nat.unpair_pair] using this)) h₁ h₂,
        Or.inl ⟨s0, fun j U hU hsU => ?_⟩⟩
      obtain ⟨M, hMU⟩ := hVsub U hU hsU
      let q : ℕ := Nat.pair j M
      have hsub : R q ⊆ D j ∩ U := fun s hs =>
        ⟨Set.mem_iUnion.mpr ⟨M, hs⟩,
         hMU (hVanti ((Nat.right_le_pair j M).trans (hk_mono.id_le q)) ((hRspec q).2.2.2.1 hs))⟩
      exact ((hRspec q).2.2.1).trans_le (measure_mono hsub)
    · -- `μ.support` is infinite and discrete.
      have hiso : ∀ y ∈ μ.support, ∃ U : Set S, IsOpen U ∧ y ∈ U ∧ U ∩ μ.support ⊆ {y} :=
        fun y hy => by
          by_contra hall
          exact hacc ⟨y, hy, fun U hU hyU => by_contra fun hn =>
            hall ⟨U, hU, hyU, fun z ⟨hzU, hzs⟩ => by_contra fun hne => hn ⟨z, hzs, hzU, hne⟩⟩⟩
      have hatom : ∀ y ∈ μ.support, 0 < μ {y} := fun y hy => by
        obtain ⟨U, hUo, hyU, hUs⟩ := hiso y hy
        have hpos : 0 < μ U := (Measure.mem_support_iff_forall y).mp hy U (hUo.mem_nhds hyU)
        have hsubc : U \ {y} ⊆ (μ.support)ᶜ := fun z ⟨hzU, hzy⟩ hzs => hzy (hUs ⟨hzU, hzs⟩)
        have hnull : μ (U \ {y}) = 0 := measure_mono_null hsubc (support_compl_measure_zero μ)
        have hsub : U ⊆ {y} ∪ (U \ {y}) := fun z hz => by
          by_cases h : z = y
          · exact Or.inl h
          · exact Or.inr ⟨hz, h⟩
        have hle : μ U ≤ μ {y} + μ (U \ {y}) :=
          (measure_mono hsub).trans (measure_union_le {y} (U \ {y}))
        rw [hnull, add_zero] at hle
        exact lt_of_lt_of_le hpos hle
      let yemb : ℕ ↪ μ.support := hinf'.natEmbedding
      let D (j : ℕ) : Set S := ⋃ m : ℕ, {(yemb (Nat.pair j m)).1}
      have hDm : ∀ j, MeasurableSet (D j) := fun j =>
        MeasurableSet.iUnion fun _ => isClosed_singleton.measurableSet
      have hDd : Pairwise (fun i j => Disjoint (D i) (D j)) := fun i j hij =>
        Set.disjoint_left.mpr fun s hsi hsj => by
          obtain ⟨m₁, h₁⟩ := Set.mem_iUnion.mp hsi
          obtain ⟨m₂, h₂⟩ := Set.mem_iUnion.mp hsj
          have heq : Nat.pair i m₁ = Nat.pair j m₂ :=
            yemb.injective (Subtype.ext (h₁.symm.trans h₂))
          exact hij (by simpa [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) heq)
      refine hno ⟨D, hDm, hDd, Or.inr fun j L hL => ?_⟩
      have hLs_fin : (L ∩ μ.support).Finite := by
        have hLsc : IsCompact (L ∩ μ.support) := hL.inter_right Measure.isClosed_support
        choose U hUo hyU hUs using fun z : μ.support => hiso z.1 z.2
        obtain ⟨t, ht⟩ := hLsc.elim_finite_subcover (fun z : μ.support => U z)
          (fun z => hUo z) (fun s ⟨_, hss⟩ => Set.mem_iUnion.mpr ⟨⟨s, hss⟩, hyU ⟨s, hss⟩⟩)
        classical
        refine ((t.image fun z : μ.support => z.1).finite_toSet).subset fun s hs => ?_
        obtain ⟨z, hzt, hsU⟩ := Set.mem_iUnion₂.mp (ht hs)
        have hsz : s = z.1 := hUs z ⟨hsU, hs.2⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hzt, hsz.symm⟩)
      have hDinf : (D j).Infinite :=
        Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (yemb (Nat.pair j m)).1)
          (fun m₁ m₂ h => by
            have heq := yemb.injective (Subtype.ext h)
            simpa [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) heq)
          fun m => Set.mem_iUnion.mpr ⟨m, rfl⟩
      obtain ⟨s, hsD, hsL⟩ := (hDinf.sdiff hLs_fin).nonempty
      obtain ⟨m, rfl⟩ := Set.mem_iUnion.mp hsD
      have hnotL : (yemb (Nat.pair j m)).1 ∉ L :=
        fun h => hsL ⟨h, (yemb (Nat.pair j m)).2⟩
      exact (hatom _ (yemb (Nat.pair j m)).2).trans_le
        (measure_mono (Set.singleton_subset_iff.mpr ⟨hsD, hnotL⟩))
  tfae_finish

/-- **Theorem 17 (Non-flatness of classical non-atomic and countable atomic measures).**
Strict flatness of `L_∞(S, μ)` over `C_0(S)` fails for: (1) Lebesgue measure on `[0, 1]`;
(2) a regular Borel probability measure supported on `ℕ` inside its one-point compactification
`ℕ ∪ {∞}`; and (3) a full-support regular Borel probability measure on discrete `ℕ`. -/
theorem classical_measures_not_strictlyFlat :
    (∃ μI : Measure (Set.Icc (0 : ℝ) 1),
      μI = Measure.comap Subtype.val volume ∧
      IsProbabilityMeasure μI ∧ μI.Regular ∧ ¬ IsStrictlyFlat (c0LinftyAction μI)) ∧
    (∃ (_ : MeasurableSpace (OnePoint ℕ)) (_ : BorelSpace (OnePoint ℕ))
      (μ : Measure (OnePoint ℕ)),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ ¬ IsStrictlyFlat (c0LinftyAction μ)) ∧
    (∃ μ : Measure ℕ,
      IsProbabilityMeasure μ ∧ μ.Regular ∧ ¬ IsStrictlyFlat (c0LinftyAction μ)) := by
  refine ⟨?_, ?_, ?_⟩
  · let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let μI : Measure I := Measure.comap Subtype.val volume
    have hIm : MeasurableSet I := isClosed_Icc.measurableSet
    have hmap : ∀ E : Set I, MeasurableSet E → μI E = volume (Subtype.val '' E) := fun E hE =>
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun A hA => (MeasurableEmbedding.subtype_coe hIm).measurableSet_image.mpr hA) volume hE
    have hprob : IsProbabilityMeasure μI := ⟨by
      rw [hmap Set.univ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
      simp⟩
    have hinner : Measure.InnerRegularCompactLTTop μI := ⟨by
      rintro E ⟨hE, _⟩ r hr
      rw [hmap E hE] at hr
      have hEm : MeasurableSet (Subtype.val '' E) :=
        (MeasurableEmbedding.subtype_coe hIm).measurableSet_image.mpr hE
      have hfin : volume (Subtype.val '' E) ≠ ⊤ :=
        ne_of_lt ((measure_mono (Subtype.coe_image_subset I E)).trans_lt
          (by rw [Real.volume_Icc]; norm_num))
      obtain ⟨K, hKsub, hKc, hKr⟩ :=
        Measure.InnerRegularCompactLTTop.innerRegular ⟨hEm, hfin⟩ r hr
      let KI : Set I := Subtype.val ⁻¹' K
      have hKIc : IsCompact KI := by
        have himg : KI = (fun y : K => (⟨y.1, (Subtype.coe_image_subset I E) (hKsub y.2)⟩ : I)) ''
            Set.univ := by
          ext z; constructor
          · intro hz; exact ⟨⟨z.1, hz⟩, trivial, rfl⟩
          · rintro ⟨⟨y, hy⟩, _, rfl⟩; exact hy
        rw [himg]
        exact (isCompact_iff_isCompact_univ.mp hKc).image (continuous_subtype_val.subtype_mk _)
      have hKIE : KI ⊆ E := fun z hz => by
        obtain ⟨w, hwE, hwz⟩ := hKsub hz
        exact Subtype.val_injective hwz ▸ hwE
      have hKimg : Subtype.val '' KI = K := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hy; exact ⟨⟨y, Subtype.coe_image_subset I E (hKsub hy)⟩, hy, rfl⟩
      refine ⟨KI, hKIE, hKIc, ?_⟩
      rwa [hmap KI hKIc.isClosed.measurableSet, hKimg]⟩
    have hreg : μI.Regular := inferInstance
    have hsupp_inf : μI.support.Infinite := by
      have hmem : ∀ n : ℕ, (⟨((n : ℝ) + 2)⁻¹, ⟨by positivity,
          inv_le_one_of_one_le₀ (by linarith)⟩⟩ : I) ∈ μI.support := fun n => by
        set z : I := ⟨((n : ℝ) + 2)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩⟩
        refine (Measure.mem_support_iff_forall z).mpr fun V hV => ?_
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
        let a : ℝ := max 0 (z.1 - ε / 2)
        let b : ℝ := min 1 (z.1 + ε / 2)
        have hab : a < b := by
          have hz0 : 0 < z.1 := by positivity
          have hz1 : z.1 < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          exact max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
        let J : Set I := Subtype.val ⁻¹' Set.Icc a b
        have hJm : MeasurableSet J :=
          isClosed_Icc.measurableSet.preimage continuous_subtype_val.measurable
        have hJV : J ⊆ V := fun w hw => hball (by
          change |w.1 - z.1| < ε
          rw [abs_lt]
          exact ⟨by linarith [(le_max_right 0 (z.1 - ε / 2)).trans hw.1],
                 by linarith [hw.2.trans (min_le_right 1 (z.1 + ε / 2))]⟩)
        have hJimg : Subtype.val '' J = Set.Icc a b := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro hy
            exact ⟨⟨y, (le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩, hy, rfl⟩
        have hJpos : 0 < μI J := by
          rw [hmap J hJm, hJimg, Real.volume_Icc]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
        exact hJpos.trans_le (measure_mono hJV)
      exact Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => (⟨((n : ℝ) + 2)⁻¹, ⟨by positivity,
          inv_le_one_of_one_le₀ (by linarith)⟩⟩ : I))
        (fun m n h => by
          have := inv_injective (congrArg Subtype.val h)
          exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ)))
        hmem
    exact ⟨μI, rfl, hprob, hreg, fun hf =>
      hsupp_inf (((strictlyFlat_iff_finite_support_of_firstCountable μI).out 0 2).mp hf)⟩
  · let _ : MeasurableSpace (OnePoint ℕ) := borel (OnePoint ℕ)
    have _ : BorelSpace (OnePoint ℕ) := ⟨rfl⟩
    let x (n : ℕ) : OnePoint ℕ := (n : OnePoint ℕ)
    let μ : Measure (OnePoint ℕ) := atomicProb x
    have _ : IsProbabilityMeasure μ := atomicProb_isProb x
    have _ : μ.Regular := atomicProb_regular x
    refine ⟨inferInstance, inferInstance, μ, inferInstance, inferInstance, fun hf => ?_⟩
    have hno := ((essentialMultiplicity_automatic_uniform_bound μ).out 0 2).mp
      ((linfty_strictlyFlat_iff μ).mp hf)
    let D (j : ℕ) : Set (OnePoint ℕ) := ⋃ m : ℕ, {x (Nat.pair j m)}
    refine hno ⟨D, fun _ => MeasurableSet.iUnion fun _ => isClosed_singleton.measurableSet,
      fun i j hij => Set.disjoint_left.mpr fun _ hi hj => by
        obtain ⟨m₁, h₁⟩ := Set.mem_iUnion.mp hi
        obtain ⟨m₂, h₂⟩ := Set.mem_iUnion.mp hj
        have heq := OnePoint.coe_injective (h₁.symm.trans h₂)
        exact hij (by simpa [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) heq),
      Or.inl ⟨OnePoint.infty, fun j U hU hinf => ?_⟩⟩
    have hK : Set.Finite (((↑) : ℕ → OnePoint ℕ) ⁻¹' Uᶜ) :=
      ((OnePoint.isOpen_iff_of_mem hinf).mp hU).2.finite_of_discrete
    have hinf_m : (Set.range fun m : ℕ => Nat.pair j m).Infinite :=
      Set.infinite_range_of_injective fun m₁ m₂ h => by
        simpa [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) h
    obtain ⟨n, ⟨m, rfl⟩, hnU⟩ := (hinf_m.sdiff hK).nonempty
    exact (atomicProb_pos_iff x
      ((MeasurableSet.iUnion fun _ => isClosed_singleton.measurableSet).inter
        hU.measurableSet)).mpr ⟨Nat.pair j m, Set.mem_iUnion.mpr ⟨m, rfl⟩, not_not.mp hnU⟩
  · let μ : Measure ℕ := atomicProb id
    have _ : IsProbabilityMeasure μ := atomicProb_isProb id
    have _ : μ.Regular := atomicProb_regular id
    refine ⟨μ, inferInstance, inferInstance, fun hf => ?_⟩
    have hsupp : μ.support = Set.univ :=
      atomicProb_support_univ Function.surjective_id.denseRange
    have hfin := ((strictlyFlat_iff_finite_support_of_firstCountable μ).out 0 2).mp hf
    exact Set.infinite_univ (hsupp ▸ hfin)

end Mathoverflow461210

/-- Intrinsic local and at-infinity essential-multiplicity characterization of strict flatness of
the left Banach `C_0(S)`-module `L_∞(S, μ)` (MathOverflow 461210). -/
theorem OMA.solution : type_of% @OMA.S_mo_461210.main := by
  intro S _ _ _ _ _ μ _ _
  exact Mathoverflow461210.linfty_strictlyFlat_iff μ
