import OMAStatements.S_mo_104661
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Coxeter.Length

namespace OMA
open S_mo_104661
abbrev rels (p q r : ℕ) : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 0 ^ p, FreeGroup.of 1 ^ q, FreeGroup.of 2 ^ r, FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2}
abbrev gen {p q r : ℕ} (i : Fin 3) : TriangleGroup p q r := PresentedGroup.of i
lemma tr_rel (p q r : ℕ) : (gen 0 : TriangleGroup p q r)^p = 1 ∧
    (gen 1 : TriangleGroup p q r)^q = 1 ∧ (gen 2 : TriangleGroup p q r)^r = 1 ∧
    (gen 0 * gen 1 * gen 2 : TriangleGroup p q r) = 1 := by
  change (PresentedGroup.mk (rels p q r) (FreeGroup.of 0))^p = 1 ∧
    (PresentedGroup.mk (rels p q r) (FreeGroup.of 1))^q = 1 ∧
    (PresentedGroup.mk (rels p q r) (FreeGroup.of 2))^r = 1 ∧
    PresentedGroup.mk (rels p q r) (FreeGroup.of 0) * PresentedGroup.mk (rels p q r) (FreeGroup.of 1) *
      PresentedGroup.mk (rels p q r) (FreeGroup.of 2) = 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_pow]; apply PresentedGroup.one_of_mem; simp [rels]
  · rw [← map_pow]; apply PresentedGroup.one_of_mem; simp [rels]
  · rw [← map_pow]; apply PresentedGroup.one_of_mem; simp [rels]
  · rw [← map_mul, ← map_mul]; apply PresentedGroup.one_of_mem; simp [rels]
lemma tr_c (p q r : ℕ) : (gen 2 : TriangleGroup p q r) = (gen 0 * gen 1)⁻¹ := by
  calc
    gen 2 = (gen 0 * gen 1)⁻¹ * (gen 0 * gen 1 * gen 2) := by group
    _ = _ := by rw [(tr_rel p q r).2.2.2, mul_one]
lemma tr_ab (p q r : ℕ) : (gen 0 * gen 1 : TriangleGroup p q r)^r = 1 := by
  have h := (tr_rel p q r).2.2.1
  rwa [tr_c, inv_pow, inv_eq_one] at h
def tr_lift {p q r : ℕ} {G : Type} [Group G] (a b : G)
    (ha : a^p = 1) (hb : b^q = 1) (hab : (a*b)^r = 1) : TriangleGroup p q r →* G :=
  PresentedGroup.toGroup (f := ![a,b,(a*b)⁻¹]) (by
    intro s hs
    change s ∈ rels p q r at hs
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with h|h|h|h <;> subst s
    · simpa using ha
    · simpa using hb
    · rw [map_pow, FreeGroup.lift_apply_of]
      change ((a*b)⁻¹)^r = 1
      rw [inv_pow,hab,inv_one]
    · simp)
@[simp] lemma tr_lift_a {p q r : ℕ} {G : Type} [Group G] (a b : G)
    (ha : a^p = 1) (hb : b^q = 1) (hab : (a*b)^r = 1) : tr_lift a b ha hb hab (gen 0) = a := PresentedGroup.toGroup.of _
@[simp] lemma tr_lift_b {p q r : ℕ} {G : Type} [Group G] (a b : G)
    (ha : a^p = 1) (hb : b^q = 1) (hab : (a*b)^r = 1) : tr_lift a b ha hb hab (gen 1) = b := PresentedGroup.toGroup.of _
lemma tr_ext_group {p q r : ℕ} {G : Type} [Group G] {f g : TriangleGroup p q r →* G}
    (h₀ : f (gen 0) = g (gen 0)) (h₁ : f (gen 1) = g (gen 1)) : f = g := by
  apply PresentedGroup.ext
  intro i
  change f (gen i) = g (gen i)
  fin_cases i
  · exact h₀
  · exact h₁
  · change f (gen 2) = g (gen 2)
    rw [tr_c, map_inv, map_inv, map_mul, map_mul, h₀, h₁]
lemma tr_ext {p q r : ℕ} {G : Type} [Monoid G] {f g : TriangleGroup p q r →* G}
    (h₀ : f (gen 0) = g (gen 0)) (h₁ : f (gen 1) = g (gen 1)) : f = g := by
  have h : f.toHomUnits = g.toHomUnits := tr_ext_group (Units.ext h₀) (Units.ext h₁)
  ext x
  exact congrArg Units.val (DFunLike.congr_fun h x)

abbrev D2 := Multiplicative (ZMod 2)
abbrev tau : D2 := Multiplicative.ofAdd 1
@[simp] lemma tau_mul : tau * tau = 1 := by decide
lemma tau_inv : tau⁻¹ = tau := inv_eq_of_mul_eq_one_left tau_mul
lemma d2_cases (x : D2) : x = 1 ∨ x = tau := by
  change (Multiplicative.toAdd x : ZMod 2) = 0 ∨ Multiplicative.toAdd x = 1
  generalize Multiplicative.toAdd x = y
  revert y
  decide
def d2_lift {G : Type} [Group G] (x : G) (hx : x * x = 1) : D2 →* G where
  toFun g := if g = 1 then 1 else x
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases d2_cases g with rfl|rfl <;> rcases d2_cases h with rfl|rfl <;> simp [hx]
@[simp] lemma d2_lift_tau {G : Type} [Group G] (x : G) (hx : x*x = 1) : d2_lift x hx tau = x := by simp [d2_lift]
def mk_aut {G : Type} [Group G] (f : G →* G) (hf : f.comp f = MonoidHom.id G) : MulAut G :=
  { toFun := f, invFun := f, left_inv := fun x => DFunLike.congr_fun hf x,
    right_inv := fun x => DFunLike.congr_fun hf x, map_mul' := f.map_mul }
@[simp] lemma mk_aut_apply {G : Type} [Group G] (f : G →* G) (hf : f.comp f = MonoidHom.id G) (x : G) :
    mk_aut f hf x = f x := rfl
lemma mk_aut_sq {G : Type} [Group G] (f : G →* G) (hf : f.comp f = MonoidHom.id G) : mk_aut f hf * mk_aut f hf = 1 := by
  ext x
  exact DFunLike.congr_fun hf x

abbrev T5 := TriangleGroup 5 5 5
abbrev Tbig := TriangleGroup 2 5 10
abbrev x5 : T5 := gen 0
abbrev y5 : T5 := gen 1
abbrev aB : Tbig := gen 0
abbrev bB : Tbig := gen 1
lemma xpow : x5^5 = 1 := (tr_rel 5 5 5).1
lemma ypow : y5^5 = 1 := (tr_rel 5 5 5).2.1
lemma xy5 : (x5*y5)^5 = 1 := tr_ab 5 5 5
lemma yx5 : (y5*x5)^5 = 1 := by
  have e : y5*x5 = y5 * (x5*y5) * y5⁻¹ := by group
  rw [e, conj_pow, xy5, mul_one, mul_inv_cancel]
def flip5 : T5 →* T5 := tr_lift y5 x5 ypow xpow yx5
lemma flip5_inv : flip5.comp flip5 = MonoidHom.id T5 := by apply tr_ext <;> simp [flip5]
abbrev act5 := d2_lift (mk_aut flip5 flip5_inv) (mk_aut_sq flip5 flip5_inv)
abbrev SD (act : D2 →* MulAut T5) := T5 ⋊[act] D2
abbrev inc (act : D2 →* MulAut T5) : T5 →* SD act := SemidirectProduct.inl
abbrev tt (act : D2 →* MulAut T5) : SD act := SemidirectProduct.inr tau
lemma tt_mul (act : D2 →* MulAut T5) : tt act * tt act = 1 := by
  change SemidirectProduct.inr (φ := act) tau * SemidirectProduct.inr tau = 1
  rw [← map_mul, tau_mul, map_one]
lemma tt_conj (act : D2 →* MulAut T5) (z : T5) : tt act * inc act z * tt act = inc act (act tau z) := by
  simpa only [tau_inv] using (SemidirectProduct.inl_aut (φ := act) tau z).symm
lemma tt_x : tt act5 * inc act5 x5 * tt act5 = inc act5 y5 := by rw [tt_conj]; simp [flip5]
lemma aB_mul : aB * aB = 1 := (pow_two aB).symm ▸ (tr_rel 2 5 10).1
lemma aB_inv : aB⁻¹ = aB := inv_eq_of_mul_eq_one_left aB_mul
lemma conjB : (aB*bB*aB)^5 = 1 := by
  have h : aB*bB*aB = aB*bB*aB⁻¹ := congrArg (fun a => aB*bB*a) aB_inv.symm
  rw [h, conj_pow, (tr_rel 2 5 10).2.1, mul_one, mul_inv_cancel]
lemma prodB : (bB*(aB*bB*aB))^5 = 1 := by
  have e : bB*(aB*bB*aB) = (bB*aB)^2 := by simp only [pow_two, mul_assoc]
  have h : (bB*aB)^10 = 1 := by
    rw [show bB*aB = bB*(aB*bB)*bB⁻¹ by group, conj_pow, tr_ab 2 5 10, mul_one, mul_inv_cancel]
  rw [e, ← pow_mul]
  exact h

def toB : T5 →* Tbig := tr_lift bB (aB*bB*aB) (tr_rel 2 5 10).2.1 conjB prodB
def rtB : D2 →* Tbig := d2_lift aB aB_mul
lemma compatB (g : D2) : toB.comp (act5 g).toMonoidHom = (MulAut.conj (rtB g)).toMonoidHom.comp toB := by
  rcases d2_cases g with rfl|rfl
  · ext x; simp
  · apply tr_ext
    · simp [rtB, toB, flip5, MulAut.conj_apply, aB_inv]
    · simp only [MonoidHom.comp_apply, d2_lift_tau, mk_aut_apply, flip5, tr_lift_b, tr_lift_a,
        MulEquiv.coe_toMonoidHom, rtB, MulAut.conj_apply, aB_inv, toB]
      calc
        bB = (aB*aB)*bB*(aB*aB) := by rw [aB_mul, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
def fromS : SD act5 →* Tbig := SemidirectProduct.lift toB rtB compatB
lemma tt_x_pow : (tt act5 * inc act5 x5)^10 = 1 := by
  have h : (tt act5 * inc act5 x5)^2 = inc act5 y5 * inc act5 x5 := by rw [pow_two, ← mul_assoc, tt_x]
  rw [show (10:ℕ) = 2*5 by decide, pow_mul,h, ← map_mul, ← map_pow, yx5, map_one]
def toS : Tbig →* SD act5 := tr_lift (tt act5) (inc act5 x5) (by rw [pow_two, tt_mul])
    (by rw [← map_pow,xpow,map_one]) tt_x_pow
lemma fromS_toS : fromS.comp toS = MonoidHom.id Tbig := by apply tr_ext <;> simp [toS, fromS, rtB, toB]
lemma toS_toB : toS.comp toB = inc act5 := by
  apply tr_ext
  · simp [toS,toB]
  · simp [toS,toB,tt_x]
noncomputable def iso_range {G H : Type} [Group G] [Group H] (f : G →* H) (hi : Function.Injective f) : G ≃* f.range where
  toEquiv := Equiv.ofBijective (fun x => ⟨f x, ⟨x,rfl⟩⟩)
    ⟨fun _ _ e => hi (congrArg Subtype.val e), by rintro ⟨x,y,rfl⟩; exact ⟨y,rfl⟩⟩
  map_mul' x y := Subtype.ext (f.map_mul x y)
lemma triangle_witness : ∃ H : Subgroup Tbig, H.index ≠ 0 ∧ Nonempty (T5 ≃* ↥H) := by
  let f := (SemidirectProduct.rightHom : SD act5 →* D2).comp toS
  have eval (x : Tbig) : fromS (toS x) = x := DFunLike.congr_fun fromS_toS x
  have eval' (x : T5) : toS (toB x) = inc act5 x := DFunLike.congr_fun toS_toB x
  have he : toB.range = f.ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change SemidirectProduct.rightHom (toS (toB y)) = 1
      rw [eval', SemidirectProduct.rightHom_inl]
    · intro hx
      change SemidirectProduct.rightHom (toS x) = 1 at hx
      obtain ⟨y, hy⟩ : toS x ∈ (inc act5).range := by
        rw [SemidirectProduct.range_inl_eq_ker_rightHom]
        exact hx
      refine ⟨y, ?_⟩
      have h := congrArg fromS hy
      rw [eval x] at h
      simpa [fromS] using h
  have hi : Function.Injective toB := by
    intro x y h
    have h' := congrArg toS h
    rw [eval', eval'] at h'
    exact SemidirectProduct.inl_injective h'
  refine ⟨f.ker, Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  rw [← he]
  exact ⟨iso_range toB hi⟩

def cox5 : CoxeterMatrix (Fin 3) where
  M i j := if i = j then 1 else 5
  isSymm := by
    ext i j
    change (if j = i then (1:ℕ) else 5) = (if i = j then 1 else 5)
    by_cases h : i = j
    · subst j; rfl
    · rw [if_neg (Ne.symm h), if_neg h]
  diagonal := by simp
  off_diagonal := by intro i j h; simp [h]
abbrev W5 := cox5.Group
abbrev cs5 := cox5.toCoxeterSystem
abbrev sr := cs5.simple
lemma sr5 (i j : Fin 3) (h : i ≠ j) : (sr i * sr j)^5 = 1 := by
  have e : cox5.M i j = 5 := if_neg h
  have hp := cs5.simple_mul_simple_pow i j
  rw [e] at hp
  exact hp

lemma invxy : (x5⁻¹*y5⁻¹)^5 = 1 := by rw [← mul_inv_rev, inv_pow, yx5, inv_one]
def inv5 : T5 →* T5 := tr_lift x5⁻¹ y5⁻¹ (by rw [inv_pow,xpow,inv_one]) (by rw [inv_pow,ypow,inv_one]) invxy
lemma inv5_inv : inv5.comp inv5 = MonoidHom.id T5 := by apply tr_ext <;> simp [inv5]
abbrev actI := d2_lift (mk_aut inv5 inv5_inv) (mk_aut_sq inv5 inv5_inv)
def sI : Fin 3 → SD actI := ![inc actI x5 * tt actI, tt actI, tt actI * inc actI y5]
lemma sI0 : sI 0 = inc actI x5 * tt actI := rfl
lemma sI1 : sI 1 = tt actI := rfl
lemma sI2 : sI 2 = tt actI * inc actI y5 := rfl
lemma sI01 : sI 0 * sI 1 = inc actI x5 := by rw [sI0,sI1,mul_assoc,tt_mul,mul_one]
lemma sI12 : sI 1 * sI 2 = inc actI y5 := by rw [sI1,sI2,← mul_assoc,tt_mul,one_mul]
lemma sI02 : sI 0 * sI 2 = inc actI (x5*y5) := by
  rw [sI0,sI2,← mul_assoc, mul_assoc (inc actI x5),tt_mul,mul_one,map_mul]
lemma sI_sq (i : Fin 3) : sI i * sI i = 1 := by
  have hx : tt actI * inc actI x5 * tt actI = (inc actI x5)⁻¹ := by rw [tt_conj]; simp [inv5]
  have hy : tt actI * inc actI y5 * tt actI = (inc actI y5)⁻¹ := by rw [tt_conj]; simp [inv5]
  fin_cases i
  · change (inc actI x5 * tt actI) * (inc actI x5 * tt actI) = 1
    calc
      _ = inc actI x5 * (tt actI * inc actI x5 * tt actI) := by simp only [mul_assoc]
      _ = 1 := by rw [hx,mul_inv_cancel]
  · exact tt_mul actI
  · change (tt actI * inc actI y5) * (tt actI * inc actI y5) = 1
    rw [← mul_assoc,hy,inv_mul_cancel]
lemma sI_lift : cox5.IsLiftable sI := by
  intro i j
  change (sI i * sI j) ^ (if i = j then 1 else 5) = 1
  have inv (i j : Fin 3) : sI j * sI i = (sI i * sI j)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (sI_sq i), inv_eq_of_mul_eq_one_left (sI_sq j)]
  have h01 : (sI 0 * sI 1)^5 = 1 := by rw [sI01, ← map_pow, xpow, map_one]
  have h12 : (sI 1 * sI 2)^5 = 1 := by rw [sI12, ← map_pow, ypow, map_one]
  have h02 : (sI 0 * sI 2)^5 = 1 := by rw [sI02, ← map_pow, xy5, map_one]
  have h10 : (sI 1 * sI 0)^5 = 1 := by rw [inv 0 1, inv_pow, h01, inv_one]
  have h21 : (sI 2 * sI 1)^5 = 1 := by rw [inv 1 2, inv_pow, h12, inv_one]
  have h20 : (sI 2 * sI 0)^5 = 1 := by rw [inv 0 2, inv_pow, h02, inv_one]
  by_cases h : i = j
  · subst j; simp [sI_sq]
  · rw [if_neg h]
    fin_cases i <;> fin_cases j <;> first | contradiction | exact h01 | exact h12 | exact h02 | exact h10 | exact h21 | exact h20
def even5 : T5 →* W5 := tr_lift (sr 0 * sr 1) (sr 1 * sr 2) (sr5 0 1 (by decide)) (sr5 1 2 (by decide)) (by
  rw [← mul_assoc, mul_assoc (sr 0), cs5.simple_mul_simple_self, mul_one]
  exact sr5 0 2 (by decide))
lemma even5_inj : Function.Injective even5 := by
  let f := cs5.lift ⟨sI, sI_lift⟩
  have H : f.comp even5 = inc actI := by
    apply tr_ext
    · change f (even5 x5) = _
      simp only [even5,tr_lift_a,map_mul,f,CoxeterSystem.lift_apply_simple,sI01]
    · change f (even5 y5) = _
      simp only [even5,tr_lift_b,map_mul,f,CoxeterSystem.lift_apply_simple,sI12]
  intro x y h
  have h' := congrArg f h
  change (f.comp even5) x = (f.comp even5) y at h'
  rw [H] at h'
  exact SemidirectProduct.inl_injective h'

noncomputable abbrev wl := cs5.length
lemma swap5 (i j : Fin 3) (h : i ≠ j) : sr i * sr j * sr i * sr j * sr i = sr j * sr i * sr j * sr i * sr j := by
  have hh : (sr i * sr j * sr i * sr j * sr i) * (sr j * sr i * sr j * sr i * sr j) = 1 := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using sr5 i j h
  exact (eq_inv_of_mul_eq_one_left hh).trans (by simp only [mul_inv_rev, cs5.inv_simple, mul_assoc])
lemma has_descent (w : W5) (hn : w ≠ 1) : ∃ j, wl (w * sr j) + 1 = wl w := by
  obtain ⟨l, hl, hw⟩ := cs5.exists_isReduced w
  cases l using List.reverseRecOn with
  | nil => exact False.elim (hn (by simpa using hw))
  | append_singleton l j =>
    refine ⟨j, ?_⟩
    have he : w = cs5.wordProd l * sr j := by rw [hw, cs5.wordProd_append, cs5.wordProd_singleton]
    have he' : w * sr j = cs5.wordProd l := by rw [he, mul_assoc, cs5.simple_mul_simple_self, mul_one]
    have hlen : wl w = l.length + 1 := by simpa only [hw, List.length_append, List.length_singleton] using hl.eq
    have hle := cs5.length_wordProd_le l
    rcases cs5.length_mul_simple w j with h|h
    · rw [he'] at h ⊢
      change wl (cs5.wordProd l) ≤ l.length at hle
      change wl (cs5.wordProd l) = wl w + 1 at h
      omega
    · exact h

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable (v : Fin 3 → V) (t : ℝ) (rep : W5 →* Module.End ℝ V)
variable (htt : t*t = t+1) (ht : 0 ≤ t)
variable (same : ∀ i, rep (sr i) (v i) = -v i)
variable (diff : ∀ i j, i ≠ j → rep (sr i) (v j) = v j + t • v i)
include htt same diff in
lemma alternating_roots (i j : Fin 3) (h : i ≠ j) :
    rep (sr j) (v i) = v i + t • v j ∧ rep (sr i * sr j) (v i) = t • v i + t • v j ∧
    rep (sr j * sr i * sr j) (v i) = t • v i + v j ∧ rep (sr i * sr j * sr i * sr j) (v i) = v j := by
  have h1 := diff j i h.symm
  have h2 : rep (sr i * sr j) (v i) = t • v i + t • v j := by
    simp only [map_mul, Module.End.mul_apply, h1, map_add, map_smul, same, diff i j h,
      smul_add, smul_smul, htt, add_smul, one_smul]
    abel
  have h3 : rep (sr j * sr i * sr j) (v i) = t • v i + v j := by
    rw [mul_assoc, map_mul, Module.End.mul_apply, h2]
    simp only [map_add, map_smul, same, h1, smul_add, smul_smul, htt, add_smul, one_smul, smul_neg]
    abel
  have h4 : rep (sr i * sr j * sr i * sr j) (v i) = v j := by
    rw [show sr i * sr j * sr i * sr j = sr i * (sr j * sr i * sr j) by simp [mul_assoc], map_mul, Module.End.mul_apply, h3]
    simp only [map_add, map_smul, same, diff i j h, smul_neg]
    abel
  exact ⟨h1,h2,h3,h4⟩
lemma len_steps (w : W5) (j : Fin 3) : wl (w * sr j) = wl w + 1 ∨ wl (w * sr j) + 1 = wl w := cs5.length_mul_simple w j
lemma cancel_s (w : W5) (j : Fin 3) : (w * sr j) * sr j = w := cs5.simple_mul_simple_cancel_right j

variable (L : V →ₗ[ℝ] ℝ) (hL : ∀ i, 0 < L (v i))
include htt ht same diff hL in
lemma root_pos (w : W5) (i : Fin 3) (hi : wl (w * sr i) = wl w + 1) : 0 ≤ L (rep w (v i)) := by
  generalize hn : wl w = n at *
  induction n using Nat.strong_induction_on generalizing w i with
  | h n ih =>
    by_cases hw : w = 1
    · simpa [hw] using (hL i).le
    obtain ⟨j, hj⟩ := has_descent w hw
    have hij : i ≠ j := by intro h; subst j; omega
    obtain ⟨r1,r2,r3,r4⟩ := alternating_roots v t rep htt same diff i j hij
    let a := w * sr j
    let b := a * sr i
    let c := b * sr j
    let d := c * sr i
    have lj1 : wl (a * sr j) = wl a + 1 := by simpa only [a, cancel_s] using hj.symm
    have e1 : a * sr j = w := cancel_s w j
    have e2 : b * (sr i * sr j) = w := by rw [← mul_assoc, show b * sr i = a from cancel_s a i, e1]
    have e3 : c * (sr j * sr i * sr j) = w := by
      rw [← mul_assoc, ← mul_assoc, show c * sr j = b from cancel_s b j, mul_assoc, e2]
    have e4 : d * (sr i * sr j * sr i * sr j) = w := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, show d * sr i = c from cancel_s c i]
      simpa only [mul_assoc] using e3
    have ha : wl a < n := by change wl (w * sr j) < n; omega
    rcases len_steps a i with li1|li1
    · have p := ih (wl a) ha a i rfl li1
      have q := ih (wl a) ha a j rfl lj1
      rw [← e1, map_mul, Module.End.mul_apply, r1, map_add, map_smul, map_add, map_smul, smul_eq_mul]
      exact add_nonneg p (mul_nonneg ht q)
    have hb : wl b < n := by change wl b + 1 = wl a at li1; omega
    have li2 : wl (b * sr i) = wl b + 1 := by simpa only [b, cancel_s] using li1.symm
    rcases len_steps b j with lj2|lj2
    · have p := ih (wl b) hb b i rfl li2
      have q := ih (wl b) hb b j rfl lj2
      rw [← e2, map_mul, Module.End.mul_apply, r2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ht p) (mul_nonneg ht q)
    have hc : wl c < n := by change wl c + 1 = wl b at lj2; omega
    have lj3 : wl (c * sr j) = wl c + 1 := by simpa only [c, cancel_s] using lj2.symm
    rcases len_steps c i with li3|li3
    · have p := ih (wl c) hc c i rfl li3
      have q := ih (wl c) hc c j rfl lj3
      rw [← e3, map_mul, Module.End.mul_apply, r3, map_add, map_smul, map_add, map_smul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ht p) q
    have hd : wl d < n := by change wl d + 1 = wl c at li3; omega
    rcases len_steps d j with lj4|lj4
    · rw [← e4, map_mul, Module.End.mul_apply, r4]
      exact ih (wl d) hd d j rfl lj4
    have hbad : w * sr i = (d * sr j) * (sr i * sr j * sr i * sr j) := by
      apply mul_right_cancel (b := sr i)
      rw [cancel_s, mul_assoc, swap5 i j hij, ← mul_assoc (d * sr j) (sr j * sr i * sr j * sr i) (sr j)]
      simp only [← mul_assoc, cancel_s]
      simpa only [mul_assoc] using e4.symm
    have le_mul (x y : W5) : wl (x * y) ≤ wl x + wl y := cs5.length_mul_le x y
    have le_i : wl (sr i) = 1 := cs5.length_simple i
    have le_j : wl (sr j) = 1 := cs5.length_simple j
    have hp := le_mul (sr i * sr j * sr i) (sr j)
    have hq := le_mul (sr i * sr j) (sr i)
    have hr := le_mul (sr i) (sr j)
    have hk := le_mul (d * sr j) (sr i * sr j * sr i * sr j)
    rw [← hbad] at hk
    change wl b + 1 = wl a at li1
    change wl c + 1 = wl b at lj2
    change wl d + 1 = wl c at li3
    change wl a + 1 = wl w at hj
    omega
include htt ht same diff hL in
lemma cox_faithful : Function.Injective rep := by
  apply (injective_iff_map_eq_one rep).mpr
  intro w h
  by_contra hn
  obtain ⟨j, hj⟩ := has_descent w hn
  have ha : wl ((w * sr j) * sr j) = wl (w * sr j) + 1 := by rwa [cancel_s, eq_comm]
  have hp := root_pos v t rep htt ht same diff L hL _ _ ha
  simp only [map_mul, h, one_mul, same, map_neg] at hp
  linarith [hL j]
end

abbrev pa : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
abbrev pb : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
set_option maxRecDepth 2048 in
lemma not_commB : aB*bB ≠ bB*aB := by
  let f : Tbig →* Equiv.Perm (Fin 5) := tr_lift pa pb
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) (by
      have h : (pa*pb)^2 = 1 := by ext i; fin_cases i <;> rfl
      rw [show 10=2*5 by decide,pow_mul,h,one_pow])
  intro h
  have he : pa * pb = pb * pa := by simpa [f] using congrArg f h
  exact (by decide : (pa*pb) 0 ≠ (pb*pa) 0) (congrArg (fun p : Equiv.Perm (Fin 5) => p 0) he)
lemma ab_sq_ne : (aB*bB)^2 ≠ 1 := by
  let v : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1
  let f : Tbig →* Multiplicative (ZMod 5) := tr_lift 1 v (by decide) (by decide) (by decide)
  intro h
  have he : v^2 = 1 := by simpa [f] using congrArg f h
  exact (by decide : v^2 ≠ 1) he

open Matrix
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev SL2 := SpecialLinearGroup (Fin 2) ℝ
lemma ch_two (A : M2) : A^2 = A.trace • A - A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.trace_fin_two, Matrix.det_fin_two, smul_eq_mul, Matrix.one_apply] <;> norm_num <;> ring
lemma tr_one : (1 : M2).trace = 2 := by simp
lemma tr_hyp_pow (A : M2) (hd : A.det = 1) (ht : 2 < A.trace) (n : ℕ) (hn : 0 < n) : 2 < (A^n).trace := by
  have recur (k : ℕ) : (A^(k+2)).trace = A.trace * (A^(k+1)).trace - (A^k).trace := by
    rw [pow_add, ch_two, hd, one_smul, mul_sub, Matrix.mul_smul, mul_one, ← pow_succ,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have asc (k : ℕ) : 2 ≤ (A^k).trace ∧ (A^k).trace < (A^(k+1)).trace := by
    induction k with
    | zero => simpa [tr_one] using ht
    | succ k ih =>
      have hp := mul_pos (show 0 < A.trace - 2 by linarith) (show 0 < (A^(k+1)).trace by linarith [ih.1, ih.2])
      constructor
      · exact ih.1.trans ih.2.le
      · rw [show k.succ+1 = k+2 by omega, recur]
        linarith [ih.2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (asc k).1.trans_lt (asc k).2
lemma det_sub_one2 (A : M2) : (A-1).det = A.det - A.trace + 1 := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply]
  norm_num
  ring
lemma tr_sq (A : M2) : (A^2).trace = A.trace ^ 2 - A.det * 2 := by
  rw [ch_two, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, tr_one, pow_two]
  rfl
lemma negdet_fin (A : M2) (hd : A.det = -1) (hp : A^10 = 1) : A^2 = 1 := by
  have h : (A^2).trace = A.trace^2 + 2 := by rw [tr_sq, hd]; ring
  have h0 : A.trace = 0 := by
    by_contra hn
    have ht : 2 < (A^2).trace := by rw [h]; nlinarith [sq_pos_of_ne_zero hn]
    have hd₂ : (A^2).det = 1 := by rw [Matrix.det_pow, hd]; norm_num
    have hh := tr_hyp_pow (A^2) hd₂ ht 5 (by decide)
    rw [← pow_mul, show 2*5 = 10 by decide, hp, tr_one] at hh
    exact (lt_irrefl _) hh
  rw [ch_two, h0, hd, zero_smul, neg_smul, one_smul, zero_sub, neg_neg]
lemma detone_inv_comm (A B : M2) (hd : A.det = 1) (hp : A^2 = 1) : A*B=B*A := by
  have h : A.trace • A = (2 : ℝ) • (1 : M2) := by
    have hh := ch_two A
    rw [hp, hd, one_smul, eq_sub_iff_add_eq] at hh
    rw [← hh, two_smul]
  have ht : A.trace ≠ 0 := by
    intro hh
    have h' := congrFun (congrFun h 0) 0
    simp [hh] at h'
  have hs : A = (A.trace⁻¹ * 2) • (1 : M2) := by
    simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using congrArg (fun M : M2 => A.trace⁻¹ • M) h
  rw [hs, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul]
lemma no_inj_big (f : Tbig →* M2) : ¬ Function.Injective f := by
  intro hf
  have ha : (f aB)^2 = 1 := by rw [← map_pow,(tr_rel 2 5 10).1,map_one]
  have hb : (f bB)^5 = 1 := by rw [← map_pow,(tr_rel 2 5 10).2.1,map_one]
  have da : (f aB).det^2 = 1 := by rw [← Matrix.det_pow,ha,Matrix.det_one]
  have db : (f bB).det = 1 := by
    apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (5:ℕ))).injective
    change (f bB).det^5 = (1:ℝ)^5
    rw [← Matrix.det_pow,hb,Matrix.det_one,one_pow]
  rcases (sq_eq_one_iff.mp da) with h|h
  · apply not_commB
    apply hf
    simpa only [map_mul] using detone_inv_comm (f aB) (f bB) h ha
  · apply ab_sq_ne
    apply hf
    rw [map_pow,map_one]
    apply negdet_fin
    · rw [map_mul,Matrix.det_mul,h,db,mul_one]
    · rw [← map_pow,tr_ab 2 5 10,map_one]

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
lemma phi_sq : phi * phi = phi + 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold phi
  nlinarith
lemma phi_gt : 1 < phi := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h0 := Real.sqrt_nonneg (5 : ℝ)
  unfold phi
  nlinarith
lemma phi_lt : phi < 2 := by nlinarith [phi_sq, phi_gt]
noncomputable def refmat (u b c : ℝ) : M2 := !![u,b;c,-u]
lemma refmat_trace (u b c : ℝ) : (refmat u b c).trace = 0 := by simp [refmat]
lemma refmat_det (u b c : ℝ) (h : u*u+b*c=1) : (refmat u b c).det = -1 := by
  simp [refmat, Matrix.det_fin_two]; linarith
lemma refmat_sq (u b c : ℝ) (h : u*u+b*c=1) : refmat u b c * refmat u b c = 1 := by
  rw [← pow_two, ch_two, refmat_trace, refmat_det u b c h]
  simp
lemma mk_sources : ∃ R : Fin 3 → M2,
    (∀ i, (R i).trace = 0 ∧ (R i).det = -1 ∧ R i * R i = 1) ∧ (∀ i j, i ≠ j → (R i * R j).trace = -phi) := by
  let u := -phi / 2
  have hu : u*u < 1 := by dsimp [u]; nlinarith [phi_gt, phi_lt]
  let d := Real.sqrt (1-u*u)
  have hd : 0 < d := Real.sqrt_pos.2 (sub_pos.2 hu)
  have hd2 : u*u+d*d=1 := by
    have h := Real.sq_sqrt (sub_nonneg.2 hu.le)
    dsimp [d]
    nlinarith
  let b := (-phi/2-u*u)/d
  have hb : d*b = -phi/2-u*u := by dsimp [b]; field_simp
  have hb' : b < -d := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn hd.le
    rw [hb, mul_neg] at hm
    have hh : phi*phi = 4*(u*u) := by dsimp [u]; ring
    linarith [phi_gt, phi_sq, hh, hd2]
  let c := Real.sqrt (b*b-d*d)
  have hc : b*b-c*c=d*d := by
    have hc0 : 0 ≤ b*b-d*d := by nlinarith [mul_pos (show 0 < -b-d by linarith) (show 0 < -b+d by linarith)]
    have hh := Real.sq_sqrt hc0
    dsimp [c]
    nlinarith
  have hR : u*u+(b+c)*(b-c)=1 := by linear_combination hd2 + hc
  refine ⟨![refmat 1 0 0, refmat u d d, refmat u (b+c) (b-c)], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨refmat_trace _ _ _, refmat_det _ _ _ (by norm_num), refmat_sq _ _ _ (by norm_num)⟩
    · exact ⟨refmat_trace _ _ _, refmat_det _ _ _ hd2, refmat_sq _ _ _ hd2⟩
    · exact ⟨refmat_trace _ _ _, refmat_det _ _ _ hR, refmat_sq _ _ _ hR⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      simp [refmat, Matrix.trace_fin_two]
      first | (dsimp [u]; ring; done) | linear_combination 2 * hb
lemma anti_two (A B : M2) (hA : A.trace = 0) (hB : B.trace = 0) : A*B+B*A = (A*B).trace • 1 := by
  rw [Matrix.trace_fin_two] at hA hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.trace_fin_two, smul_eq_mul, Matrix.one_apply] <;> norm_num <;>
    rw [show A 1 1 = -A 0 0 by linarith, show B 1 1 = -B 0 0 by linarith] <;> ring
lemma fifth_two (A : M2) (hd : A.det = 1) (ht : A.trace = -phi) : A^5 = 1 := by
  have h2 : A^2 = (-phi) • A - 1 := by rw [ch_two, hd, ht, one_smul]
  have h3 : A^3 = phi • A + phi • 1 := by
    rw [show 3 = 2+1 by decide, pow_succ, h2, sub_mul, Matrix.smul_mul, one_mul, ← pow_two, h2,
      smul_sub, smul_smul, neg_mul_neg, phi_sq, add_smul, one_smul, neg_smul]
    abel
  have h4 : A^4 = -A - phi • 1 := by
    rw [show 4 = 3+1 by decide, pow_succ, h3, add_mul, Matrix.smul_mul, Matrix.smul_mul,
      one_mul, ← pow_two, h2, smul_sub, smul_smul, mul_neg, phi_sq, neg_smul, add_smul, one_smul]
    abel
  rw [show 5 = 4+1 by decide, pow_succ, h4, sub_mul, neg_mul, ← pow_two, h2, Matrix.smul_mul, one_mul, neg_sub, neg_smul]
  abel
noncomputable def refConj (U : M2ˣ) : Module.End ℝ M2 where
  toFun A := (U : M2) * A * (↑U⁻¹ : M2)
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' t A := by simp
noncomputable def cHom : M2ˣ →* Module.End ℝ M2 where
  toFun := refConj
  map_one' := by ext A i j; simp [refConj]
  map_mul' U V := by ext A i j; simp [refConj, mul_assoc]
noncomputable def sl_coe : SL2 →* M2 where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
noncomputable def sl_units : SL2 →* M2ˣ := sl_coe.toHomUnits

lemma faithful_source : ∃ f : T5 →* SL2, Function.Injective f ∧ ∃ x, 2 < ((f x : SL2) : M2).trace := by
  obtain ⟨R,hs,ht⟩ := mk_sources
  let U : Fin 3 → M2ˣ := fun i => ⟨R i,R i,(hs i).2.2,(hs i).2.2⟩
  have hu (i : Fin 3) : U i * U i = 1 := by apply Units.ext; exact (hs i).2.2
  have detp (i j : Fin 3) : (R i * R j).det = 1 := by rw [Matrix.det_mul,(hs i).2.1,(hs j).2.1]; norm_num
  have h5 (i j : Fin 3) (h : i ≠ j) : (U i * U j)^5 = 1 := by
    apply Units.ext
    change (R i * R j)^5 = 1
    exact fifth_two _ (detp i j) (ht i j h)
  let r : Fin 3 → Module.End ℝ M2 := fun i => -cHom (U i)
  have rp (i j : Fin 3) : r i * r j = cHom (U i * U j) := by
    change (-cHom (U i)) * (-cHom (U j)) = _
    rw [map_mul]
    apply LinearMap.ext
    intro X
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg, neg_neg]
  have hr : cox5.IsLiftable r := by
    intro i j
    change (r i * r j) ^ (if i=j then 1 else 5) = 1
    by_cases h : i = j
    · subst j; simp [rp,hu]
    · rw [if_neg h,rp,← map_pow,h5 i j h,map_one]
  let rep := cs5.lift ⟨r,hr⟩
  have hre (i : Fin 3) : rep (sr i) = r i := cs5.lift_apply_simple hr i
  let L : M2 →ₗ[ℝ] ℝ := {
    toFun := fun X => -((R 0 + R 1 + R 2) * X).trace
    map_add' := by intro X Y; simp [mul_add,add_comm]
    map_smul' := by intro a X; simp [smul_eq_mul] }
  have hL (i : Fin 3) : 0 < L (R i) := by
    change 0 < -((R 0 + R 1 + R 2) * R i).trace
    simp only [add_mul, Matrix.trace_add]
    fin_cases i
    · change 0 < -((R 0 * R 0).trace + (R 1 * R 0).trace + (R 2 * R 0).trace)
      rw [(hs 0).2.2,tr_one,ht 1 0 (by decide),ht 2 0 (by decide)]
      linarith [phi_gt]
    · change 0 < -((R 0 * R 1).trace + (R 1 * R 1).trace + (R 2 * R 1).trace)
      rw [(hs 1).2.2,tr_one,ht 0 1 (by decide),ht 2 1 (by decide)]
      linarith [phi_gt]
    · change 0 < -((R 0 * R 2).trace + (R 1 * R 2).trace + (R 2 * R 2).trace)
      rw [(hs 2).2.2,tr_one,ht 0 2 (by decide),ht 1 2 (by decide)]
      linarith [phi_gt]
  have ref_eq (i j : Fin 3) (h : i ≠ j) : R i * R j * R i = (-phi) • R i - R j := by
    have he := congrArg (fun M : M2 => M * R i) (anti_two (R i) (R j) (hs i).1 (hs j).1)
    change (R i * R j + R j * R i) * R i = _ at he
    rw [add_mul, mul_assoc (R j), (hs i).2.2, mul_one, Matrix.smul_mul, one_mul, ht i j h] at he
    exact eq_sub_of_add_eq he
  have hsame (i : Fin 3) : rep (sr i) (R i) = -R i := by
    rw [hre]
    change -(R i * R i * R i) = -R i
    rw [(hs i).2.2,one_mul]
  have hdiff (i j : Fin 3) (h : i ≠ j) : rep (sr i) (R j) = R j + phi • R i := by
    rw [hre]
    change -(R i * R j * R i) = _
    rw [ref_eq i j h, neg_sub, neg_smul, sub_neg_eq_add]
  have faithful := cox_faithful R phi rep phi_sq (by linarith [phi_gt]) hsame hdiff L hL
  let A (i j : Fin 3) : SL2 := ⟨R i * R j, detp i j⟩
  have powA (i j : Fin 3) (h : i ≠ j) : A i j ^ 5 = 1 := by
    apply Subtype.ext
    exact fifth_two _ (detp i j) (ht i j h)
  have prod : A 0 1 * A 1 2 = A 0 2 := by
    apply Subtype.ext
    change (R 0 * R 1)*(R 1*R 2) = R 0*R 2
    rw [← mul_assoc, mul_assoc (R 0), (hs 1).2.2, mul_one]
  let f : T5 →* SL2 := tr_lift (A 0 1) (A 1 2) (powA 0 1 (by decide)) (powA 1 2 (by decide)) (by rw [prod]; exact powA 0 2 (by decide))
  have f₀ : f x5 = A 0 1 := tr_lift_a _ _ _ _ _
  have f₁ : f y5 = A 1 2 := tr_lift_b _ _ _ _ _
  have ch (i j : Fin 3) : sl_units (A i j) = U i * U j := by apply Units.ext; rfl
  have hcomp : rep.comp even5 = cHom.comp (sl_units.comp f) := by
    apply tr_ext
    · change rep (even5 x5) = cHom (sl_units (f x5))
      simp only [even5,tr_lift_a,map_mul,hre,f₀,ch,rp]
    · change rep (even5 y5) = cHom (sl_units (f y5))
      simp only [even5,tr_lift_b,map_mul,hre,f₁,ch,rp]
  refine ⟨f, ?_, x5*(x5*y5), ?_⟩
  · intro x y he
    apply even5_inj
    apply faithful
    change (rep.comp even5) x = (rep.comp even5) y
    rw [hcomp]
    simp only [MonoidHom.comp_apply,he]
  · rw [map_mul,map_mul,f₀,f₁,prod]
    change 2 < ((R 0 * R 1) * (R 0 * R 2)).trace
    rw [← mul_assoc, ref_eq 0 1 (by decide), Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, ht 0 2 (by decide), ht 1 2 (by decide), neg_mul_neg, phi_sq]
    linarith [phi_gt]

abbrev Three := Fin 2 ⊕ Fin 1
abbrev SL3' := SpecialLinearGroup Three ℝ
abbrev SL3 := SpecialLinearGroup (Fin 3) ℝ
abbrev M3' := Matrix Three Three ℝ
noncomputable def reidx : SL3' ≃* SL3 := by
  let e : Three ≃ Fin 3 := finSumFinEquiv
  let E := Matrix.reindexRingEquiv ℝ e
  have he (A : M3') : (E A).det = A.det := Matrix.det_submatrix_equiv_self e.symm A
  exact {
    toEquiv := E.toEquiv.subtypeEquiv (fun A => by
      change A.det = 1 ↔ (E A).det = 1
      rw [he])
    map_mul' := fun x y => Subtype.ext (E.map_mul (x : M3') (y : M3')) }
lemma trace_blk (A : M2) : (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = A.trace + 1 := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
noncomputable def blk (A : SL2) : SL3' :=
  ⟨fromBlocks (A : M2) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ), by
    rw [det_fromBlocks_zero₂₁, A.property, det_one, one_mul]⟩
noncomputable def blkHom : SL2 →* SL3' where
  toFun := blk
  map_one' := by apply Subtype.ext; change fromBlocks (1 : M2) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1; simp
  map_mul' A B := by
    apply Subtype.ext
    change fromBlocks ((A : M2)*(B : M2)) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) = (blk A : M3') * (blk B : M3')
    simp only [blk, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul, zero_add]
lemma blk_inj : Function.Injective blkHom := by
  intro A B e
  apply Subtype.ext
  have ee : ((blk A : SL3') : M3') = (blk B : SL3') := congrArg Subtype.val e
  simpa only [blk, toBlocks_fromBlocks₁₁] using congrArg (fun M : M3' => M.toBlocks₁₁) ee
lemma blk_diag (G : SL3') (A B : SL2) (eq : G * blkHom A = blkHom B * G)
    (ha : IsUnit ((A : M2)-1).det) (hb : IsUnit ((B : M2)-1).det) :
    (G : M3').toBlocks₁₂ = 0 ∧ (G : M3').toBlocks₂₁ = 0 := by
  have h : (G : M3') * (blk A : M3') = (blk B : M3') * (G : M3') := congrArg Subtype.val eq
  rw [← fromBlocks_toBlocks (G : M3')] at h
  simp only [blk, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one, Matrix.one_mul, fromBlocks_inj] at h
  rcases h with ⟨_, h12, h21, _⟩
  have hh12 : ((B : M2)-1) * (G : M3').toBlocks₁₂ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, ← h12, sub_self]
  have hh21 : (G : M3').toBlocks₂₁ * ((A : M2)-1) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h21, sub_self]
  constructor
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ => ((B : M2)-1)⁻¹ * M) hh12
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hb, Matrix.one_mul, Matrix.mul_zero] using this
  · have := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ => M * ((A : M2)-1)⁻¹) hh21
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ ha, Matrix.mul_one, Matrix.zero_mul] using this
lemma diag_project (K : Subgroup SL3')
    (hk : ∀ g : K, ((g : SL3') : M3').toBlocks₁₂ = 0 ∧ ((g : SL3') : M3').toBlocks₂₁ = 0) :
    ∃ f : K →* M2, Function.Injective f := by
  have decomp (g : K) : ((g : SL3') : M3') =
      fromBlocks ((g : SL3') : M3').toBlocks₁₁ 0 0 ((g : SL3') : M3').toBlocks₂₂ := by
    rw [← (hk g).1, ← (hk g).2, fromBlocks_toBlocks]
  let f : K →* M2 := {
    toFun := fun g => ((g : SL3') : M3').toBlocks₁₁
    map_one' := by
      change (1 : M3').toBlocks₁₁ = 1
      rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
    map_mul' := by
      intro g h
      change (((g : SL3') : M3') * ((h : SL3') : M3')).toBlocks₁₁ = _
      conv_lhs => rw [decomp g, decomp h]
      simp [fromBlocks_multiply] }
  refine ⟨f, ?_⟩
  intro g h e
  change ((g : SL3') : M3').toBlocks₁₁ = ((h : SL3') : M3').toBlocks₁₁ at e
  have det_eq (q : K) : ((q : SL3') : M3').toBlocks₁₁.det * ((q : SL3') : M3').toBlocks₂₂ 0 0 = 1 := by
    have he := (q : SL3').property
    rwa [decomp q, det_fromBlocks_zero₂₁, det_fin_one] at he
  have hn : ((h : SL3') : M3').toBlocks₁₁.det ≠ 0 := by
    intro he
    have hh := det_eq h
    rw [he, zero_mul] at hh
    exact zero_ne_one hh
  have hv : ((g : SL3') : M3').toBlocks₂₂ = ((h : SL3') : M3').toBlocks₂₂ := by
    ext i j
    fin_cases i
    fin_cases j
    apply mul_left_cancel₀ hn
    have hg := det_eq g
    rw [e] at hg
    exact hg.trans (det_eq h).symm
  apply Subtype.ext
  apply Subtype.ext
  rw [decomp g, decomp h,e,hv]
lemma extension_project (f : T5 →* SL2) (x : T5) (hx : 2 < ((f x : SL2) : M2).trace)
    (K : Subgroup SL3') (hle : (blkHom.comp f).range ≤ K)
    (hidx : (blkHom.comp f).range.relIndex K ≠ 0) : ∃ g : K →* M2, Function.Injective g := by
  let J := (blkHom.comp f).range.subgroupOf K
  let : J.FiniteIndex := ⟨hidx⟩
  let v : K := ⟨blkHom (f x), hle ⟨x,rfl⟩⟩
  obtain ⟨n, hn, _, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := J.normalCore) Subgroup.FiniteIndex.index_ne_zero v
  apply diag_project K
  intro g
  have hmem := (inferInstance : J.normalCore.Normal).conj_mem (v^n) hm g
  have hmem' := J.normalCore_le hmem
  change ((g * v^n * g⁻¹ : K) : SL3') ∈ (blkHom.comp f).range at hmem'
  obtain ⟨y, hy⟩ := hmem'
  have hy' : blkHom (f y) = (g : SL3') * blkHom ((f x)^n) * (g : SL3')⁻¹ := by
    rw [map_pow]
    exact hy
  have he : (g : SL3') * blkHom ((f x)^n) = blkHom (f y) * (g : SL3') := by rw [hy']; group
  have trace_eq : ((f y : SL2) : M2).trace = (((f x : SL2) : M2)^n).trace := by
    have tr_eq := congrArg (fun z : SL3' => (z : M3').trace) hy'
    change (blk (f y) : M3').trace = ((g : M3') * (blk ((f x)^n) : M3') * (((g : SL3')⁻¹ : SL3') : M3')).trace at tr_eq
    rw [Matrix.trace_mul_comm, ← mul_assoc] at tr_eq
    have hs : (((g : SL3')⁻¹ : SL3') : M3') * ((g : SL3') : M3') = 1 :=
      congrArg (fun t : SL3' => (t : M3')) (inv_mul_cancel (g : SL3'))
    rw [hs, one_mul] at tr_eq
    simp only [blk, trace_blk, Matrix.SpecialLinearGroup.coe_pow] at tr_eq
    linarith
  have ht := tr_hyp_pow ((f x : SL2) : M2) (f x).property hx n hn
  apply blk_diag _ _ _ he
  · rw [det_sub_one2, ((f x)^n : SL2).property]
    exact (show (1 : ℝ) - (↑(f x) ^ n : M2).trace + 1 ≠ 0 by linarith).isUnit
  · rw [det_sub_one2,(f y).property,trace_eq]
    exact (show (1 : ℝ) - (↑(f x) ^ n : M2).trace + 1 ≠ 0 by linarith).isUnit

lemma sig5 : HyperbolicSignature 5 5 5 := by norm_num [HyperbolicSignature]
lemma sigB : HyperbolicSignature 2 5 10 := by norm_num [HyperbolicSignature]
lemma extension_two_false : ¬ ExtensionProperty 2 := by
  intro h
  obtain ⟨f,hf,_,_⟩ := faithful_source
  obtain ⟨K,⟨e⟩,_,_⟩ := h 5 5 5 2 5 10 sig5 sigB triangle_witness f.range ⟨(iso_range f hf).symm⟩
  exact no_inj_big (sl_coe.comp (K.subtype.comp e.symm.toMonoidHom)) (Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective))
lemma extension_three_false : ¬ ExtensionProperty 3 := by
  intro h
  obtain ⟨f,hf,x,hx⟩ := faithful_source
  let e := reidx
  let g := e.toMonoidHom.comp (blkHom.comp f)
  have hg : Function.Injective g := e.injective.comp (blk_inj.comp hf)
  obtain ⟨K,⟨k⟩,hle,hi⟩ := h 5 5 5 2 5 10 sig5 sigB triangle_witness g.range ⟨(iso_range g hg).symm⟩
  have he : g.range.map e.symm.toMonoidHom = (blkHom.comp f).range := by
    ext z
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,(e.symm_apply_apply ((blkHom.comp f) y)).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨g y,⟨y,rfl⟩,e.symm_apply_apply _⟩
  have hle' := Subgroup.map_mono (f := e.symm.toMonoidHom) hle
  have hi' := Subgroup.relIndex_map_map_of_injective (f := e.symm.toMonoidHom) g.range K e.symm.injective
  rw [he] at hle' hi'
  have hfin : (blkHom.comp f).range.relIndex (K.map e.symm.toMonoidHom) ≠ 0 := by rwa [hi']
  obtain ⟨j,hj⟩ := extension_project f x hx (K.map e.symm.toMonoidHom) hle' hfin
  let i : K →* ↥(K.map e.symm.toMonoidHom) := (e.symm.toMonoidHom.comp K.subtype).codRestrict _ (fun z => ⟨z,z.property,rfl⟩)
  have hii : Function.Injective i := by
    intro u v hu
    exact Subtype.ext (e.symm.injective (congrArg Subtype.val hu))
  exact no_inj_big (j.comp (i.comp k.symm.toMonoidHom)) (hj.comp (hii.comp k.symm.injective))
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_104661.main := by
  exact ⟨OMA.extension_three_false, OMA.extension_two_false⟩
