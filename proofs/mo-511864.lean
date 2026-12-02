import OMAStatements.S_mo_511864

/-!
# Disproof of `mo-511864`: A 10-element commutative semiring with nontrivial Picard group

We disprove `OMA.S_mo_511864.main` by exhibiting a finite (hence semi-local) commutative
semiring `R` of cardinality `10` together with an invertible `R`-module `M` of cardinality `9`
satisfying `M ⊗[R] M ≃ₗ[R] R`.

## Construction
Let `Amb` be the 16-element commutative semiring `𝒫(C₂) × Bool × Bool`, whose elements are
4-tuples `(s0, s1, b1, b2) : Bool⁴` with componentwise `||` as addition and `C₂`-convolution on
`(s0, s1)` paired with componentwise `&&` on `(b1, b2)` as multiplication.
- `R ⊆ Amb` is the 10-element subsemiring `{x | (x.b1 || x.b2) = true → x.s0 = true}`.
  Because `R` is finite, `MaximalSpectrum R` is finite.
- `M ⊆ Amb` is the 9-element `R`-submodule
  `{x | (x.b1 = true → x.s0 = true) ∧ (x.b2 = true → x.s1 = true)}`.
- Multiplication in `Amb` restricts to an `R`-bilinear pairing `φ : M × M → R`. With
  `m₁ = (true, false, true, false)` and `m₂ = (false, true, false, true)`, we have
  `φ m₁ m₁ + φ m₂ m₂ = 1` and `x = φ x m₁ • m₁ + φ x m₂ • m₂` for every `x : M`, yielding
  explicit mutually inverse `R`-linear maps between `M ⊗[R] M` and `R`.
- Hence `M` is an invertible `R`-module, while `Fintype.card M = 9 ≠ 10 = Fintype.card R`
  forbids any `R`-linear equivalence `M ≃ₗ[R] R`, so `CommRing.Pic.mk R M ≠ 1` and
  `CommRing.Pic R` is not a subsingleton.
-/

namespace MO511864

open TensorProduct

/-- The 16-element ambient commutative semiring `𝒫(C₂) × Bool × Bool`. -/
structure Amb where
  s0 : Bool
  s1 : Bool
  b1 : Bool
  b2 : Bool
deriving DecidableEq

lemma amb_ext {x y : Amb} (h0 : x.s0 = y.s0) (h1 : x.s1 = y.s1)
    (h2 : x.b1 = y.b1) (h3 : x.b2 = y.b2) : x = y := by
  cases x
  cases y
  simp_all

/-- Explicit equivalence `Amb ≃ Bool × Bool × Bool × Bool` for finite enumeration. -/
def ambEquiv : Amb ≃ Bool × Bool × Bool × Bool where
  toFun x := (x.s0, x.s1, x.b1, x.b2)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Amb :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool) ambEquiv.symm

def ambZero : Amb := ⟨false, false, false, false⟩
def ambOne : Amb := ⟨true, false, true, true⟩

def ambAdd (x y : Amb) : Amb :=
  ⟨x.s0 || y.s0, x.s1 || y.s1, x.b1 || y.b1, x.b2 || y.b2⟩

def ambMul (x y : Amb) : Amb :=
  ⟨(x.s0 && y.s0) || (x.s1 && y.s1),
   (x.s0 && y.s1) || (x.s1 && y.s0),
   x.b1 && y.b1,
   x.b2 && y.b2⟩

lemma bool_conv0_comm (a0 a1 b0 b1 : Bool) :
    ((a0 && b0) || (a1 && b1)) = ((b0 && a0) || (b1 && a1)) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

lemma bool_conv1_comm (a0 a1 b0 b1 : Bool) :
    ((a0 && b1) || (a1 && b0)) = ((b0 && a1) || (b1 && a0)) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

lemma bool_conv0_assoc (a0 a1 b0 b1 c0 c1 : Bool) :
    ((((a0 && b0) || (a1 && b1)) && c0) || (((a0 && b1) || (a1 && b0)) && c1)) =
    ((a0 && ((b0 && c0) || (b1 && c1))) || (a1 && ((b0 && c1) || (b1 && c0)))) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl

lemma bool_conv1_assoc (a0 a1 b0 b1 c0 c1 : Bool) :
    ((((a0 && b0) || (a1 && b1)) && c1) || (((a0 && b1) || (a1 && b0)) && c0)) =
    ((a0 && ((b0 && c1) || (b1 && c0))) || (a1 && ((b0 && c0) || (b1 && c1)))) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl

lemma bool_conv0_ldistrib (a0 a1 b0 b1 c0 c1 : Bool) :
    ((a0 && (b0 || c0)) || (a1 && (b1 || c1))) =
    (((a0 && b0) || (a1 && b1)) || ((a0 && c0) || (a1 && c1))) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl

lemma bool_conv1_ldistrib (a0 a1 b0 b1 c0 c1 : Bool) :
    ((a0 && (b1 || c1)) || (a1 && (b0 || c0))) =
    (((a0 && b1) || (a1 && b0)) || ((a0 && c1) || (a1 && c0))) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> rfl

instance : Zero Amb := ⟨ambZero⟩
instance : One Amb := ⟨ambOne⟩
instance : Add Amb := ⟨ambAdd⟩
instance : Mul Amb := ⟨ambMul⟩

instance : CommSemiring Amb where
  zero := ambZero
  one := ambOne
  add := ambAdd
  mul := ambMul
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc x y z := by
    change ambAdd (ambAdd x y) z = ambAdd x (ambAdd y z)
    apply amb_ext <;> simp [ambAdd, Bool.or_assoc]
  zero_add x := by
    change ambAdd ambZero x = x
    apply amb_ext <;> simp [ambAdd, ambZero]
  add_zero x := by
    change ambAdd x ambZero = x
    apply amb_ext <;> simp [ambAdd, ambZero]
  add_comm x y := by
    change ambAdd x y = ambAdd y x
    apply amb_ext <;> simp [ambAdd, Bool.or_comm]
  mul_assoc x y z := by
    change ambMul (ambMul x y) z = ambMul x (ambMul y z)
    apply amb_ext
    · exact bool_conv0_assoc x.s0 x.s1 y.s0 y.s1 z.s0 z.s1
    · exact bool_conv1_assoc x.s0 x.s1 y.s0 y.s1 z.s0 z.s1
    · exact Bool.and_assoc x.b1 y.b1 z.b1
    · exact Bool.and_assoc x.b2 y.b2 z.b2
  one_mul x := by
    change ambMul ambOne x = x
    apply amb_ext <;> simp [ambMul, ambOne]
  mul_one x := by
    change ambMul x ambOne = x
    apply amb_ext <;> simp [ambMul, ambOne]
  mul_comm x y := by
    change ambMul x y = ambMul y x
    apply amb_ext
    · exact bool_conv0_comm x.s0 x.s1 y.s0 y.s1
    · exact bool_conv1_comm x.s0 x.s1 y.s0 y.s1
    · exact Bool.and_comm x.b1 y.b1
    · exact Bool.and_comm x.b2 y.b2
  left_distrib x y z := by
    change ambMul x (ambAdd y z) = ambAdd (ambMul x y) (ambMul x z)
    apply amb_ext
    · exact bool_conv0_ldistrib x.s0 x.s1 y.s0 y.s1 z.s0 z.s1
    · exact bool_conv1_ldistrib x.s0 x.s1 y.s0 y.s1 z.s0 z.s1
    · exact Bool.and_or_distrib_left x.b1 y.b1 z.b1
    · exact Bool.and_or_distrib_left x.b2 y.b2 z.b2
  right_distrib x y z := by
    change ambMul (ambAdd x y) z = ambAdd (ambMul x z) (ambMul y z)
    apply amb_ext
    · calc
        (((x.s0 || y.s0) && z.s0) || ((x.s1 || y.s1) && z.s1))
            = ((z.s0 && (x.s0 || y.s0)) || (z.s1 && (x.s1 || y.s1))) :=
              bool_conv0_comm (x.s0 || y.s0) (x.s1 || y.s1) z.s0 z.s1
        _ = (((z.s0 && x.s0) || (z.s1 && x.s1)) || ((z.s0 && y.s0) || (z.s1 && y.s1))) :=
              bool_conv0_ldistrib z.s0 z.s1 x.s0 x.s1 y.s0 y.s1
        _ = (((x.s0 && z.s0) || (x.s1 && z.s1)) || ((y.s0 && z.s0) || (y.s1 && z.s1))) := by
              rw [bool_conv0_comm z.s0 z.s1 x.s0 x.s1, bool_conv0_comm z.s0 z.s1 y.s0 y.s1]
    · calc
        (((x.s0 || y.s0) && z.s1) || ((x.s1 || y.s1) && z.s0))
            = ((z.s0 && (x.s1 || y.s1)) || (z.s1 && (x.s0 || y.s0))) :=
              bool_conv1_comm (x.s0 || y.s0) (x.s1 || y.s1) z.s0 z.s1
        _ = (((z.s0 && x.s1) || (z.s1 && x.s0)) || ((z.s0 && y.s1) || (z.s1 && y.s0))) :=
              bool_conv1_ldistrib z.s0 z.s1 x.s0 x.s1 y.s0 y.s1
        _ = (((x.s0 && z.s1) || (x.s1 && z.s0)) || ((y.s0 && z.s1) || (y.s1 && z.s0))) := by
              rw [bool_conv1_comm z.s0 z.s1 x.s0 x.s1, bool_conv1_comm z.s0 z.s1 y.s0 y.s1]
    · exact Bool.and_or_distrib_right x.b1 y.b1 z.b1
    · exact Bool.and_or_distrib_right x.b2 y.b2 z.b2
  zero_mul x := by
    change ambMul ambZero x = ambZero
    apply amb_ext <;> simp [ambMul, ambZero]
  mul_zero x := by
    change ambMul x ambZero = ambZero
    apply amb_ext <;> simp [ambMul, ambZero]

/-- Membership predicate for the 10-element subsemiring `R`. -/
def inR (x : Amb) : Prop :=
  (x.b1 || x.b2) = true → x.s0 = true

instance (x : Amb) : Decidable (inR x) :=
  inferInstanceAs (Decidable ((x.b1 || x.b2) = true → x.s0 = true))

/-- The 10-element commutative subsemiring `R ⊆ Amb`. -/
def Rsub : Subsemiring Amb where
  carrier := {x : Amb | inR x}
  zero_mem' := by change inR ambZero; decide
  one_mem' := by change inR ambOne; decide
  add_mem' {x y} hx hy := by
    change inR (ambAdd x y)
    have hx' : inR x := hx
    have hy' : inR y := hy
    simp only [inR, ambAdd, Bool.or_eq_true] at hx' hy' ⊢
    rintro ((h | h) | (h | h))
    · exact Or.inl (hx' (Or.inl h))
    · exact Or.inr (hy' (Or.inl h))
    · exact Or.inl (hx' (Or.inr h))
    · exact Or.inr (hy' (Or.inr h))
  mul_mem' {x y} hx hy := by
    change inR (ambMul x y)
    have hx' : inR x := hx
    have hy' : inR y := hy
    simp only [inR, ambMul, Bool.or_eq_true, Bool.and_eq_true] at hx' hy' ⊢
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hx' (Or.inl h1), hy' (Or.inl h2)⟩
    · exact Or.inl ⟨hx' (Or.inr h1), hy' (Or.inr h2)⟩

instance (x : Amb) : Decidable (x ∈ Rsub) :=
  inferInstanceAs (Decidable (inR x))

abbrev R : Type := ↥Rsub

/-- Membership predicate for the 9-element invertible `R`-module `M`. -/
def inM (x : Amb) : Prop :=
  (x.b1 = true → x.s0 = true) ∧ (x.b2 = true → x.s1 = true)

instance (x : Amb) : Decidable (inM x) :=
  inferInstanceAs (Decidable ((x.b1 = true → x.s0 = true) ∧ (x.b2 = true → x.s1 = true)))

/-- The 9-element `R`-submodule `M ⊆ Amb`. -/
def Msub : Submodule R Amb where
  carrier := {x : Amb | inM x}
  zero_mem' := by change inM ambZero; decide
  add_mem' {x y} hx hy := by
    change inM (ambAdd x y)
    have hx' : inM x := hx
    have hy' : inM y := hy
    constructor
    · intro h
      simp only [ambAdd, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (hx'.1 h)
      · exact Or.inr (hy'.1 h)
    · intro h
      simp only [ambAdd, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (hx'.2 h)
      · exact Or.inr (hy'.2 h)
  smul_mem' r {x} hx := by
    change inM (ambMul r.val x)
    have hr : inR r.val := r.property
    have hx' : inM x := hx
    simp only [inR, inM, ambMul, Bool.and_eq_true, Bool.or_eq_true] at hr hx' ⊢
    constructor
    · rintro ⟨hr1, hx1⟩
      exact Or.inl ⟨hr (Or.inl hr1), hx'.1 hx1⟩
    · rintro ⟨hr2, hx2⟩
      exact Or.inl ⟨hr (Or.inr hr2), hx'.2 hx2⟩

instance (x : Amb) : Decidable (x ∈ Msub) :=
  inferInstanceAs (Decidable (inM x))

abbrev M : Type := ↥Msub

lemma mul_mem_Rsub {x y : Amb} (hx : inM x) (hy : inM y) : inR (x * y) := by
  change ((ambMul x y).b1 || (ambMul x y).b2) = true → (ambMul x y).s0 = true
  simp only [ambMul, Bool.or_eq_true, Bool.and_eq_true]
  rintro (⟨hx1, hy1⟩ | ⟨hx2, hy2⟩)
  · exact Or.inl ⟨hx.1 hx1, hy.1 hy1⟩
  · exact Or.inr ⟨hx.2 hx2, hy.2 hy2⟩

/-- Explicit `R`-bilinear pairing `M × M → R` induced by multiplication in `Amb`. -/
def pair : M →ₗ[R] M →ₗ[R] R where
  toFun x :=
    { toFun := fun y => ⟨x.val * y.val, mul_mem_Rsub x.property y.property⟩
      map_add' := fun y₁ y₂ => Subtype.ext (mul_add x.val y₁.val y₂.val)
      map_smul' := fun r y => Subtype.ext (by
        change x.val * (r.val * y.val) = r.val * (x.val * y.val)
        rw [← mul_assoc, mul_comm x.val r.val, mul_assoc]) }
  map_add' x₁ x₂ := by
    ext y
    exact add_mul x₁.val x₂.val y.val
  map_smul' r x := by
    ext y
    change (r.val * x.val) * y.val = r.val * (x.val * y.val)
    rw [mul_assoc]

def m₁ : M := ⟨⟨true, false, true, false⟩, by decide⟩
def m₂ : M := ⟨⟨false, true, false, true⟩, by decide⟩
def e₁ : R := ⟨⟨true, false, true, false⟩, by decide⟩
def e₂ : R := ⟨⟨true, false, false, true⟩, by decide⟩
def u  : R := ⟨⟨false, true, false, false⟩, by decide⟩

lemma coe_smul_M (r : R) (x : M) : ((r • x : M) : Amb) = ambMul r.val x.val := rfl
lemma coe_add_M (x y : M) : ((x + y : M) : Amb) = ambAdd x.val y.val := rfl
lemma coe_add_R (r s : R) : ((r + s : R) : Amb) = ambAdd r.val s.val := rfl
lemma coe_one_R : ((1 : R) : Amb) = ambOne := rfl
lemma coe_pair (x y : M) : ((pair x y : R) : Amb) = ambMul x.val y.val := rfl

lemma pair_m₁_m₁ : pair m₁ m₁ = e₁ := Subtype.ext (by rw [coe_pair]; rfl)
lemma pair_m₂_m₂ : pair m₂ m₂ = e₂ := Subtype.ext (by rw [coe_pair]; rfl)
lemma pair_m₁_m₂ : pair m₁ m₂ = u := Subtype.ext (by rw [coe_pair]; rfl)
lemma pair_m₂_m₁ : pair m₂ m₁ = u := Subtype.ext (by rw [coe_pair]; rfl)
lemma e₁_add_e₂ : e₁ + e₂ = 1 := Subtype.ext (by rw [coe_add_R, coe_one_R]; rfl)
lemma e₁_smul_m₁ : e₁ • m₁ = m₁ := Subtype.ext (by rw [coe_smul_M]; rfl)
lemma e₂_smul_m₂ : e₂ • m₂ = m₂ := Subtype.ext (by rw [coe_smul_M]; rfl)
lemma e₁_smul_m₂ : e₁ • m₂ = u • m₁ := Subtype.ext (by rw [coe_smul_M, coe_smul_M]; rfl)
lemma u_smul_m₂ : u • m₂ = e₂ • m₁ := Subtype.ext (by rw [coe_smul_M, coe_smul_M]; rfl)
lemma m₁_add_e₂_m₁ : m₁ + e₂ • m₁ = m₁ := Subtype.ext (by rw [coe_add_M, coe_smul_M]; rfl)
lemma m₂_add_e₁_m₂ : m₂ + e₁ • m₂ = m₂ := Subtype.ext (by rw [coe_add_M, coe_smul_M]; rfl)
lemma m₂_add_m₂ : m₂ + m₂ = m₂ := Subtype.ext (by rw [coe_add_M]; rfl)

lemma mem_decomp (x : M) : x = pair x m₁ • m₁ + pair x m₂ • m₂ := by
  apply Subtype.ext
  rw [coe_add_M, coe_smul_M, coe_smul_M, coe_pair, coe_pair]
  rcases x with ⟨⟨s0, s1, b1, b2⟩, _⟩
  cases s0 <;> cases s1 <;> cases b1 <;> cases b2 <;> rfl

lemma m₁_tmul_m₂_eq : (m₁ ⊗ₜ[R] m₂ : M ⊗[R] M) = m₂ ⊗ₜ[R] m₁ := by
  calc
    (m₁ ⊗ₜ[R] m₂ : M ⊗[R] M)
        = (e₁ • m₁) ⊗ₜ[R] m₂ := by rw [e₁_smul_m₁]
    _ = m₁ ⊗ₜ[R] (e₁ • m₂) := TensorProduct.smul_tmul e₁ m₁ m₂
    _ = m₁ ⊗ₜ[R] (u • m₁) := by rw [e₁_smul_m₂]
    _ = (u • m₁) ⊗ₜ[R] m₁ := (TensorProduct.smul_tmul u m₁ m₁).symm
    _ = (e₁ • m₂) ⊗ₜ[R] m₁ := by rw [← e₁_smul_m₂]
    _ = m₂ ⊗ₜ[R] (e₁ • m₁) := TensorProduct.smul_tmul e₁ m₂ m₁
    _ = m₂ ⊗ₜ[R] m₁ := by rw [e₁_smul_m₁]

/-- Forward map `M ⊗[R] M →ₗ[R] R`. -/
noncomputable def toR : M ⊗[R] M →ₗ[R] R :=
  TensorProduct.lift pair

/-- Inverse map `R →ₗ[R] M ⊗[R] M`, sending `r ↦ r • (m₁ ⊗ₜ m₁ + m₂ ⊗ₜ m₂)`. -/
noncomputable def fromR : R →ₗ[R] M ⊗[R] M :=
  LinearMap.toSpanSingleton R (M ⊗[R] M) (m₁ ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₂)

lemma fromR_e₁ : fromR e₁ = m₁ ⊗ₜ[R] m₁ := by
  change e₁ • (m₁ ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₂) = m₁ ⊗ₜ[R] m₁
  calc
    e₁ • (m₁ ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₂)
        = (e₁ • m₁) ⊗ₜ[R] m₁ + (e₁ • m₂) ⊗ₜ[R] m₂ := by
          rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    _ = m₁ ⊗ₜ[R] m₁ + (u • m₁) ⊗ₜ[R] m₂ := by rw [e₁_smul_m₁, e₁_smul_m₂]
    _ = m₁ ⊗ₜ[R] m₁ + m₁ ⊗ₜ[R] (u • m₂) := by rw [TensorProduct.smul_tmul]
    _ = m₁ ⊗ₜ[R] m₁ + m₁ ⊗ₜ[R] (e₂ • m₁) := by rw [u_smul_m₂]
    _ = m₁ ⊗ₜ[R] (m₁ + e₂ • m₁) := (TensorProduct.tmul_add m₁ m₁ (e₂ • m₁)).symm
    _ = m₁ ⊗ₜ[R] m₁ := by rw [m₁_add_e₂_m₁]

lemma fromR_e₂ : fromR e₂ = m₂ ⊗ₜ[R] m₂ := by
  change e₂ • (m₁ ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₂) = m₂ ⊗ₜ[R] m₂
  calc
    e₂ • (m₁ ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₂)
        = (e₂ • m₁) ⊗ₜ[R] m₁ + (e₂ • m₂) ⊗ₜ[R] m₂ := by
          rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    _ = (u • m₂) ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₂ := by rw [← u_smul_m₂, e₂_smul_m₂]
    _ = m₂ ⊗ₜ[R] (u • m₁) + m₂ ⊗ₜ[R] m₂ := by rw [TensorProduct.smul_tmul]
    _ = m₂ ⊗ₜ[R] (e₁ • m₂) + m₂ ⊗ₜ[R] m₂ := by rw [← e₁_smul_m₂]
    _ = m₂ ⊗ₜ[R] (e₁ • m₂ + m₂) := (TensorProduct.tmul_add m₂ (e₁ • m₂) m₂).symm
    _ = m₂ ⊗ₜ[R] m₂ := by rw [add_comm, m₂_add_e₁_m₂]

lemma fromR_u : fromR u = m₂ ⊗ₜ[R] m₁ := by
  change u • (m₁ ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₂) = m₂ ⊗ₜ[R] m₁
  calc
    u • (m₁ ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₂)
        = (u • m₁) ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] (u • m₂) := by
          rw [smul_add, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    _ = (e₁ • m₂) ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] (e₂ • m₁) := by rw [← e₁_smul_m₂, u_smul_m₂]
    _ = m₂ ⊗ₜ[R] (e₁ • m₁) + (e₂ • m₂) ⊗ₜ[R] m₁ := by
          rw [TensorProduct.smul_tmul e₁ m₂ m₁, ← TensorProduct.smul_tmul e₂ m₂ m₁]
    _ = m₂ ⊗ₜ[R] m₁ + m₂ ⊗ₜ[R] m₁ := by rw [e₁_smul_m₁, e₂_smul_m₂]
    _ = (m₂ + m₂) ⊗ₜ[R] m₁ := (TensorProduct.add_tmul m₂ m₂ m₁).symm
    _ = m₂ ⊗ₜ[R] m₁ := by rw [m₂_add_m₂]

/-- Explicit `R`-linear isomorphism `M ⊗[R] M ≃ₗ[R] R`. -/
noncomputable def tensorEquiv : M ⊗[R] M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap toR fromR
    (by
      ext
      simp [toR, fromR, LinearMap.toSpanSingleton_apply, pair_m₁_m₁, pair_m₂_m₂, e₁_add_e₂])
    (by
      apply TensorProduct.ext'
      intro x y
      change fromR (pair x y) = x ⊗ₜ[R] y
      set a₁ : R := pair x m₁
      set a₂ : R := pair x m₂
      set b₁ : R := pair y m₁
      set b₂ : R := pair y m₂
      have hx : x = a₁ • m₁ + a₂ • m₂ := mem_decomp x
      have hy : y = b₁ • m₁ + b₂ • m₂ := mem_decomp y
      rw [hx, hy]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
        smul_eq_mul, pair_m₁_m₁, pair_m₁_m₂, pair_m₂_m₁, pair_m₂_m₂,
        TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_add]
      have h11 : fromR (b₁ * (a₁ * e₁)) = ((b₁ * a₁) • m₁) ⊗ₜ[R] m₁ := by
        rw [← mul_assoc, ← smul_eq_mul, map_smul, fromR_e₁, TensorProduct.smul_tmul']
      have h12 : fromR (b₁ * (a₂ * u)) = ((b₁ * a₂) • m₂) ⊗ₜ[R] m₁ := by
        rw [← mul_assoc, ← smul_eq_mul, map_smul, fromR_u, TensorProduct.smul_tmul']
      have h21 : fromR (b₂ * (a₁ * u)) = ((b₂ * a₁) • m₁) ⊗ₜ[R] m₂ := by
        rw [← mul_assoc, ← smul_eq_mul, map_smul, fromR_u, ← m₁_tmul_m₂_eq, TensorProduct.smul_tmul']
      have h22 : fromR (b₂ * (a₂ * e₂)) = ((b₂ * a₂) • m₂) ⊗ₜ[R] m₂ := by
        rw [← mul_assoc, ← smul_eq_mul, map_smul, fromR_e₂, TensorProduct.smul_tmul']
      rw [h11, h12, h21, h22])

lemma card_R : Fintype.card R = 10 := by decide

lemma card_M : Fintype.card M = 9 := by decide

lemma finite_maximalSpectrum_R : Finite (MaximalSpectrum R) := by
  refine Finite.of_injective (fun p : MaximalSpectrum R => (p.asIdeal : Set R)) ?_
  intro p q h
  exact MaximalSpectrum.ext (SetLike.coe_injective h)

/-- Main disproof of `OMA.S_mo_511864.main`. -/
theorem main_disproof : ¬ (type_of% @OMA.S_mo_511864.main) := by
  intro hmain
  have hsub : Subsingleton (CommRing.Pic R) := hmain R finite_maximalSpectrum_R
  have hinv : Module.Invertible R M := Module.Invertible.right tensorEquiv
  have heq : CommRing.Pic.mk R M = 1 := Subsingleton.elim _ _
  obtain ⟨e⟩ := (CommRing.Pic.mk_eq_one_iff (R := R) (M := M)).mp heq
  have hcard : Fintype.card M = Fintype.card R := Fintype.card_congr e.toEquiv
  rw [card_M, card_R] at hcard
  exact absurd hcard (by decide)

end MO511864

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511864.main) :=
  MO511864.main_disproof
