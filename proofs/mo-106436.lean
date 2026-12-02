import OMAStatements.S_mo_106436

namespace OMA.S_mo_106436
open CategoryTheory Limits HomologicalComplex
universe u

abbrev cq (X : CrossedModule.{u}) : X.G →* X.pi1 := CrossedModule.quotient.{u,u,u} X
abbrev p1 (X Y : CrossedModule.{u}) (a : X.F →* Y.F) (b : X.G →* Y.G)
    (h : ∀ x, Y.boundary (a x) = b (X.boundary x)) : X.pi1 →* Y.pi1 := mapPi1.{u,u} X Y a b h
abbrev p2 (X Y : CrossedModule.{u}) (a : X.F →* Y.F) (b : X.G →* Y.G)
    (h : ∀ x, Y.boundary (a x) = b (X.boundary x)) : X.boundary.ker →* Y.boundary.ker := mapPi2.{u,u} X Y a b h
abbrev QI (X Y : CrossedModule.{u}) (a : X.F →* Y.F) (b : X.G →* Y.G) : Prop := IsQuasiIsomorphism.{u,u} X Y a b
abbrev ZC (X : CrossedModule.{u}) : Prop := CrossedModule.HasZeroClass.{u,u,u} X
abbrev triv (X : CrossedModule.{u}) : Prop := ∀ g (x : X.boundary.ker), X.rho g (x : X.F) = (x : X.F)
abbrev cmQ (X : CrossedModule.{u}) : Prop := ∀ a b : X.pi1, a*b=b*a

lemma bqsur (X : CrossedModule.{u}) : Function.Surjective (cq X) := by
  let := X.normalRange.2
  exact QuotientGroup.mk'_surjective _
lemma bqone (X : CrossedModule.{u}) (g : X.G) : cq X g = 1 ↔ ∃ x : X.F, X.boundary x = g := by
  let := X.normalRange.2
  exact QuotientGroup.eq_one_iff _
lemma bqe (X Y : CrossedModule.{u}) (a : X.F →* Y.F) (b : X.G →* Y.G)
    (h : ∀ x, Y.boundary (a x) = b (X.boundary x)) (g : X.G) :
    p1 X Y a b h (cq X g) = cq Y (b g) := rfl
lemma actmul (X : CrossedModule.{u}) (g h : X.G) (x : X.F) :
    X.rho (g * h) x = X.rho g (X.rho h x) := by rw [map_mul]; rfl
lemma actone (X : CrossedModule.{u}) (x : X.F) : X.rho 1 x = x := by rw [map_one]; rfl
lemma kc_aux {F G : Type u} [Group F] [Group G] (d : F →* G) (r : G →* MulAut F)
    (h : ∀ x y, r (d x) y = x * y * x⁻¹) (k : d.ker) (x : F) :
    (k : F) * x = x * (k : F) := by
  have e := h (k : F) x
  have hk : d (k : F) = 1 := k.property
  rw [hk, map_one] at e
  change x = (k : F) * x * (k : F)⁻¹ at e
  exact (eq_mul_inv_iff_mul_eq.mp e).symm
lemma kcomm (X : CrossedModule.{u}) (k : X.boundary.ker) (x : X.F) :
    (k : X.F) * x = x * (k : X.F) := kc_aux X.boundary X.rho X.2.2.2.2 k x
lemma actrep (X : CrossedModule.{u}) (g h : X.G) (e : cq X g = cq X h)
    (k : X.boundary.ker) : X.rho g (k : X.F) = X.rho h (k : X.F) := by
  have he : cq X (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  obtain ⟨x, hx⟩ := (bqone X _).mp he
  have hg : g = h * X.boundary x := by rw [hx]; group
  rw [hg, actmul, X.2.2.2.2, ← kcomm X k x, mul_inv_cancel_right]
lemma facact (X : CrossedModule.{u}) {P : Type u} [Group P] {s : P → X.G} {t : P → P → X.F}
    (h : ∀ i j, s i * s j = X.boundary (t i j) * s (i*j)) (i j : P) (x : X.F) :
    X.rho (s i) (X.rho (s j) x) = t i j * X.rho (s (i*j)) x * (t i j)⁻¹ := by
  rw [← actmul, h, actmul, X.2.2.2.2]

lemma gauge (X : CrossedModule.{u}) {P : Type u} [Group P] (s : P → X.G) (t : P → P → X.F)
    (h : ∀ i j, s i * s j = X.boundary (t i j) * s (i*j))
    (hc : ∀ i j k, X.rho (s i) (t j k) * t i (j*k) = t i j * t (i*j) k)
    (v : P → X.F) (s' : P → X.G) (hv : ∀ i, s' i = X.boundary (v i) * s i) :
    ∃ t' : P → P → X.F,
      (∀ i j, s' i * s' j = X.boundary (t' i j) * s' (i*j)) ∧
      (∀ i j k, X.rho (s' i) (t' j k) * t' i (j*k) = t' i j * t' (i*j) k) := by
  refine ⟨fun i j => v i * X.rho (s i) (v j) * t i j * (v (i*j))⁻¹, ?_, ?_⟩
  · intro i j
    simp only [hv, map_mul, map_inv, X.2.2.2.1]
    have ee := congrArg (fun z => X.boundary (v i) * (s i * X.boundary (v j) * (s i)⁻¹) * z) (h i j)
    convert ee using 1 <;> group
  · intro i j k
    rw [hv, actmul, X.2.2.2.2]
    simp only [map_mul, map_inv]
    calc
      _ = v i * X.rho (s i) (v j) * X.rho (s i) (X.rho (s j) (v k)) *
          (X.rho (s i) (t j k) * t i (j*k)) * (v (i*(j*k)))⁻¹ := by group
      _ = _ := by rw [facact X h, hc, ← mul_assoc i j k]; group

lemma fibers (X Y : CrossedModule.{u}) (a : X.F →* Y.F) (b : X.G →* Y.G)
    (h : ∀ x, Y.boundary (a x) = b (X.boundary x))
    (hb : Function.Bijective (p2 X Y a b h)) :
    (∀ x y : X.F, X.boundary x = X.boundary y → a x = a y → x = y) ∧
    (∀ g : X.G, cq X g = 1 → ∀ y : Y.F, Y.boundary y = b g →
      ∃ x : X.F, X.boundary x = g ∧ a x = y) := by
  constructor
  · intro x y hd ha
    let z : X.boundary.ker := ⟨x * y⁻¹, by change X.boundary (x*y⁻¹) = 1; simp [hd]⟩
    have hz : p2 X Y a b h z = p2 X Y a b h 1 := by
      apply Subtype.ext
      change a (x*y⁻¹) = a 1
      simp [ha]
    have he : x*y⁻¹ = 1 := congrArg Subtype.val (hb.1 hz)
    exact mul_inv_eq_one.mp he
  · intro g hg y hy
    obtain ⟨x₀, hx₀⟩ := (bqone X g).mp hg
    let z : Y.boundary.ker := ⟨y * (a x₀)⁻¹, by
      change Y.boundary (y * (a x₀)⁻¹) = 1
      simp [hy, h, hx₀]⟩
    obtain ⟨k, hk⟩ := hb.2 z
    have e : a (k : X.F) = y * (a x₀)⁻¹ := congrArg Subtype.val hk
    refine ⟨(k : X.F) * x₀, ?_, ?_⟩
    · simp [show X.boundary (k : X.F) = 1 from k.property, hx₀]
    · rw [map_mul, e]; group

set_option maxHeartbeats 2000000 in
lemma zero_arrow (X Y : CrossedModule.{u}) (a : X.F →* Y.F) (b : X.G →* Y.G)
    (H : QI X Y a b) : ZC X ↔ ZC Y := by
  obtain ⟨h, r, p, k⟩ := H
  let e := MulEquiv.ofBijective (p1 X Y a b h) p
  constructor
  · rintro ⟨s,t,hs,ht,hc⟩
    change ∀ i, cq X (s i) = i at hs
    refine ⟨fun i => b (s (e.symm i)), fun i j => a (t (e.symm i) (e.symm j)), ?_, ?_, ?_⟩
    · intro i
      change cq Y (b (s (e.symm i))) = i
      rw [← bqe X Y a b h, hs]
      exact e.apply_symm_apply i
    · intro i j
      dsimp only
      rw [h, ← map_mul, ← map_mul, map_mul e.symm, ht]
    · intro i j l
      dsimp only
      rw [← r, ← map_mul, ← map_mul, map_mul e.symm, map_mul e.symm, hc]
  · rintro ⟨S,T,hS,hT,hC⟩
    change ∀ i, cq Y (S i) = i at hS
    classical
    choose s hs using bqsur X
    have hv : ∀ i : X.pi1, ∃ v : Y.F, b (s i) = Y.boundary v * S (e i) := by
      intro i
      have hq : cq Y (b (s i) * (S (e i))⁻¹) = 1 := by
        rw [map_mul, map_inv, ← bqe X Y a b h, hs, hS]
        exact mul_inv_cancel (e i)
      obtain ⟨v, hv⟩ := (bqone Y _).mp hq
      exact ⟨v, (eq_mul_inv_iff_mul_eq.mp hv).symm⟩
    choose v hv using hv
    obtain ⟨t', ht', hc'⟩ := gauge Y (fun i => S (e i)) (fun i j => T (e i) (e j))
      (by intro i j; rw [map_mul, hT]) (by intro i j l; simp only [map_mul, hC]) v (fun i => b (s i)) hv
    have lift' : ∀ i j, ∃ x : X.F, X.boundary x = s i * s j * (s (i*j))⁻¹ ∧ a x = t' i j := by
      intro i j
      apply (fibers X Y a b h k).2
      · simp [hs]
      · rw [map_mul, map_mul, map_inv, ht', mul_inv_cancel_right]
    choose t hd ha using lift'
    have ht (i j : X.pi1) : s i * s j = X.boundary (t i j) * s (i*j) := by rw [hd, inv_mul_cancel_right]
    refine ⟨s,t,hs,ht,?_⟩
    intro i j l
    apply (fibers X Y a b h k).1
    · simp only [map_mul, X.2.2.2.1, hd, mul_assoc]
      group
    · simp only [map_mul, r, ha, hc']

set_option maxHeartbeats 1000000 in
lemma inv_arrow (X Y : CrossedModule.{u}) (a : X.F →* Y.F) (b : X.G →* Y.G)
    (H : QI X Y a b) : (cmQ X ↔ cmQ Y) ∧ (triv X ↔ triv Y) := by
  obtain ⟨h, r, p, k⟩ := H
  let f := p1 X Y a b h
  let j := p2 X Y a b h
  constructor
  · constructor
    · intro c x y
      obtain ⟨x,rfl⟩ := p.2 x
      obtain ⟨y,rfl⟩ := p.2 y
      change f x * f y = f y * f x
      rw [← map_mul, ← map_mul, c]
    · intro c x y
      apply p.1
      change f (x*y) = f (y*x)
      rw [map_mul, map_mul, c]
  · constructor
    · intro c g y
      obtain ⟨x,rfl⟩ := k.2 y
      obtain ⟨i, hi⟩ := p.2 (cq Y g)
      obtain ⟨g', rfl⟩ := bqsur X i
      rw [bqe] at hi
      calc
        Y.rho g (j x : Y.F) = Y.rho (b g') (j x : Y.F) := actrep Y _ _ hi.symm (j x)
        _ = (j x : Y.F) := by change Y.rho (b g') (a x) = a x; rw [← r, c]
    · intro c g x
      have hk : X.boundary (X.rho g (x : X.F)) = 1 := by
        rw [X.2.2.2.1, show X.boundary (x : X.F) = 1 from x.property, mul_one, mul_inv_cancel]
      let z : X.boundary.ker := ⟨X.rho g (x : X.F), hk⟩
      have hz : j z = j x := by
        apply Subtype.ext
        change a (X.rho g (x : X.F)) = a x
        rw [r]
        exact c (b g) (j x)
      exact congrArg Subtype.val (k.1 hz)

abbrev good (X : CrossedModule.{u}) : Prop := cmQ X ∧ triv X ∧ ZC X
lemma good_zig {X Y : CrossedModule.{u}} (z : CrossedZigzag X Y) : good X ↔ good Y := by
  induction z with
  | rel X Y h =>
    obtain ⟨a,b,h⟩ := h
    obtain ⟨p,q⟩ := inv_arrow X Y a b h
    exact and_congr p (and_congr q (zero_arrow X Y a b h))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma pi_zig {X Y : CrossedModule.{u}} (z : CrossedZigzag X Y) :
    Nonempty (X.pi1 ≃* Y.pi1) ∧ Nonempty (X.boundary.ker ≃* Y.boundary.ker) := by
  induction z with
  | rel X Y h =>
    obtain ⟨a,b,h,r,p,k⟩ := h
    exact ⟨⟨MulEquiv.ofBijective (p1 X Y a b h) p⟩,⟨MulEquiv.ofBijective (p2 X Y a b h) k⟩⟩
  | refl => exact ⟨⟨MulEquiv.refl _⟩,⟨MulEquiv.refl _⟩⟩
  | symm _ _ _ ih => obtain ⟨⟨p⟩,⟨k⟩⟩ := ih; exact ⟨⟨p.symm⟩,⟨k.symm⟩⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨⟨p⟩,⟨k⟩⟩ := ih₁
    obtain ⟨⟨p'⟩,⟨k'⟩⟩ := ih₂
    exact ⟨⟨p.trans p'⟩,⟨k.trans k'⟩⟩

lemma cz_span {X Y Z : CrossedModule.{u}} (a : CrossedZigzag X Z) (b : CrossedZigzag Y Z) : CrossedZigzag X Y :=
  Relation.EqvGen.trans X Z Y a (Relation.EqvGen.symm Y Z b)

structure BSquare {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]
    (d : A →* B) (e : C →* D) where
  a : A →* C
  b : B →* D
  comm : ∀ x, e (a x) = b (d x)
  injK : ∀ x, d x = 1 → a x = 1 → x = 1
  surK : ∀ y, e y = 1 → ∃ x, d x = 1 ∧ a x = y
  injQ : ∀ x, (∃ y, e y = b x) → ∃ y, d y = x
  surQ : ∀ z, ∃ x y, z = e y * b x

lemma sq_qi (X Y : CrossedModule.{u}) (S : BSquare X.boundary Y.boundary)
    (hr : ∀ g x, S.a (X.rho g x) = Y.rho (S.b g) (S.a x)) : QI X Y S.a S.b := by
  refine ⟨S.comm, hr, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_one (p1 X Y S.a S.b S.comm)).mpr
    intro z hz
    obtain ⟨g,rfl⟩ := bqsur X z
    rw [bqe] at hz
    exact (bqone X g).2 (S.injQ g ((bqone Y _).1 hz))
  · intro z
    obtain ⟨g,rfl⟩ := bqsur Y z
    obtain ⟨x,y,hy⟩ := S.surQ g
    refine ⟨cq X x, ?_⟩
    rw [bqe, hy, map_mul, (bqone Y _).2 ⟨y,rfl⟩, one_mul]
  · apply (injective_iff_map_eq_one (p2 X Y S.a S.b S.comm)).mpr
    intro x hx
    exact Subtype.ext (S.injK x x.property (congrArg Subtype.val hx))
  · intro y
    obtain ⟨x,hx,ha⟩ := S.surK y y.property
    exact ⟨⟨x,hx⟩, Subtype.ext ha⟩

lemma sq_cross (X Y : CrossedModule.{u}) (S : BSquare X.boundary Y.boundary)
    (hr : ∀ g x, S.a (X.rho g x) = Y.rho (S.b g) (S.a x)) : CrossedZigzag X Y :=
  Relation.EqvGen.rel _ _ ⟨S.a, S.b, sq_qi X Y S hr⟩

def abCM {F G : Type u} [CommGroup F] [CommGroup G] (d : F →* G) : CrossedModule.{u} :=
  ⟨GrpCat.of F, GrpCat.of G, ⟨(d,1), by
    constructor
    · intro g x
      change d x = g * d x * g⁻¹
      rw [mul_comm g, mul_inv_cancel_right]
    · intro x y
      change y = x * y * x⁻¹
      rw [mul_comm x, mul_inv_cancel_right]⟩⟩

lemma abQA {F G : Type u} [CommGroup F] [CommGroup G] (d : F →* G) :
    (abCM d).IsQuasiAbelian := by
  let X := abCM d
  have hF (x : F) : x ∈ X.sourceCenter := fun _ => rfl
  have hG (g : G) : g ∈ X.targetCenter := ⟨Subgroup.mem_center_iff.mpr (fun h => mul_comm (G := G) h g), rfl⟩
  have h1 (g : G) : g = d 1 * g := by rw [map_one,one_mul]
  let S : BSquare X.center.boundary X.boundary :=
    ⟨X.sourceCenter.subtype,X.targetCenter.subtype,fun _ => rfl,
      fun x _ h => Subtype.ext h,
      fun y hy => ⟨⟨y,hF y⟩,Subtype.ext hy,rfl⟩,
      fun g ⟨y,hy⟩ => ⟨⟨y,hF y⟩,Subtype.ext hy⟩,
      fun g => ⟨⟨g,hG g⟩,1,h1 g⟩⟩
  exact sq_qi X.center X S (by intros; rfl)

lemma splitZC (K Q : Type u) [CommGroup K] [CommGroup Q] : ZC (abCM (1 : K →* Q)) := by
  let X := abCM (1 : K →* Q)
  have hi : Function.Injective (cq X) := by
    apply (injective_iff_map_eq_one (cq X)).mpr
    intro g hg
    obtain ⟨k,hk⟩ := (bqone X g).1 hg
    exact hk.symm
  let e := MulEquiv.ofBijective (cq X) ⟨hi,bqsur X⟩
  refine ⟨e.symm, fun _ _ => 1, e.apply_symm_apply, ?_, ?_⟩
  · intro i j
    change e.symm i * e.symm j = 1 * e.symm (i*j)
    rw [one_mul, map_mul]
  · intros; rfl

structure Coc (X : CrossedModule.{u}) where
  s : X.pi1 → X.G
  t : X.pi1 → X.pi1 → X.F
  hs : ∀ i, cq X (s i) = i
  ht : ∀ i j, s i * s j = X.boundary (t i j) * s (i*j)
  hc : ∀ i j k, X.rho (s i) (t j k) * t i (j*k) = t i j * t (i*j) k
  s1 : s 1 = 1
  t1 : ∀ i, t 1 i = 1
  t2 : ∀ i, t i 1 = 1

set_option maxHeartbeats 1000000 in
lemma normalize_coc (X : CrossedModule.{u}) (tr : triv X) (hz : ZC X) : Nonempty (Coc X) := by
  obtain ⟨s,t,hs,ht,hc⟩ := hz
  change ∀ i, cq X (s i) = i at hs
  have h0 : X.boundary (t 1 1) = s 1 := by
    have e := ht 1 1
    rw [mul_one] at e
    exact (mul_right_cancel e).symm
  let v : X.F := (t 1 1)⁻¹
  let S (i : X.pi1) := X.boundary v * s i
  have h1 : S 1 = 1 := by change X.boundary ((t 1 1)⁻¹) * s 1 = 1; rw [map_inv,h0,inv_mul_cancel]
  have hS (i : X.pi1) : cq X (S i) = i := by
    change cq X (X.boundary v * s i) = i
    rw [map_mul, (bqone X _).mpr ⟨v,rfl⟩,one_mul,hs]
  obtain ⟨T,hT,hC⟩ := gauge X s t ht hc (fun _ => v) S (fun _ => rfl)
  have hk : X.boundary (T 1 1) = 1 := by simpa only [h1, one_mul, mul_one] using (hT 1 1).symm
  let k : X.boundary.ker := ⟨T 1 1,hk⟩
  have hL (i : X.pi1) : T 1 i = (k : X.F) := by
    have h := hC 1 1 i
    rw [h1,actone,one_mul,one_mul] at h
    exact mul_right_cancel h
  have hR (i : X.pi1) : T i 1 = (k : X.F) := by
    have h := hC i 1 1
    rw [mul_one,mul_one] at h
    exact (mul_right_cancel h).symm.trans (tr (S i) k)
  refine ⟨⟨S,fun i j => T i j * (k : X.F)⁻¹,hS,?_,?_,h1,?_,?_⟩⟩
  · intro i j
    rw [map_mul,map_inv,show X.boundary (k : X.F) = 1 from hk,inv_one,mul_one,hT]
  · intro i j l
    rw [map_mul,map_inv,tr (S i) k]
    have e (a b : X.F) : (a * (k : X.F)⁻¹) * (b * (k : X.F)⁻¹) =
        (a * b) * ((k : X.F)⁻¹ * (k : X.F)⁻¹) := by
      calc
        _ = a * ((k : X.F)⁻¹ * b) * (k : X.F)⁻¹ := by group
        _ = _ := by rw [show (k : X.F)⁻¹ * b = b * (k : X.F)⁻¹ from kcomm X k⁻¹ b]; group
    rw [e,e,hC]
  · intro i; rw [hL,mul_inv_cancel]
  · intro i; rw [hR,mul_inv_cancel]

structure CExt (X : CrossedModule.{u}) (c : Coc X) where
  x : X.F
  i : X.pi1

set_option maxHeartbeats 1000000 in
instance {X : CrossedModule.{u}} (c : Coc X) : Group (CExt X c) := by
  letI : Mul (CExt X c) := ⟨fun x y => ⟨x.x * X.rho (c.s x.i) y.x * c.t x.i y.i, x.i * y.i⟩⟩
  letI : One (CExt X c) := ⟨⟨1,1⟩⟩
  letI : Inv (CExt X c) := ⟨fun x => ⟨(X.rho (c.s x.i⁻¹) x.x * c.t x.i⁻¹ x.i)⁻¹, x.i⁻¹⟩⟩
  apply Group.ofLeftAxioms
  · rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩
    have e : x * X.rho (c.s i) y * c.t i j * X.rho (c.s (i*j)) z * c.t (i*j) k =
        x * X.rho (c.s i) (y * X.rho (c.s j) z * c.t j k) * c.t i (j*k) := by
      simp only [map_mul, facact X c.ht]
      symm
      calc
        _ = x * X.rho (c.s i) y * c.t i j * X.rho (c.s (i*j)) z * (c.t i j)⁻¹ *
            (X.rho (c.s i) (c.t j k) * c.t i (j*k)) := by group
        _ = _ := by rw [c.hc]; group
    exact congrArg₂ CExt.mk e (mul_assoc i j k)
  · rintro ⟨x,i⟩
    change CExt.mk (1 * X.rho (c.s 1) x * c.t 1 i) (1*i) = CExt.mk x i
    rw [c.s1, c.t1, actone, one_mul, mul_one, one_mul]
  · rintro ⟨x,i⟩
    change CExt.mk ((X.rho (c.s i⁻¹) x * c.t i⁻¹ i)⁻¹ * X.rho (c.s i⁻¹) x * c.t i⁻¹ i) (i⁻¹*i) = CExt.mk 1 1
    congr 1
    · group
    · exact inv_mul_cancel i

abbrev cproj {X : CrossedModule.{u}} (c : Coc X) : CExt X c →* X.pi1 := ⟨⟨CExt.i, rfl⟩, fun _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
def cbase {X : CrossedModule.{u}} (c : Coc X) : CExt X c →* X.G where
  toFun z := X.boundary z.x * c.s z.i
  map_one' := by change X.boundary 1 * c.s 1 = 1; rw [c.s1, map_one, mul_one]
  map_mul' := by
    rintro ⟨x,i⟩ ⟨y,j⟩
    change X.boundary (x * X.rho (c.s i) y * c.t i j) * c.s (i*j) =
      (X.boundary x * c.s i) * (X.boundary y * c.s j)
    simp only [map_mul, X.2.2.2.1]
    have ee := congrArg (fun z : X.G => X.boundary x * (c.s i * X.boundary y * (c.s i)⁻¹) * z) (c.ht i j)
    convert ee.symm using 1 <;> group

def cincl {X : CrossedModule.{u}} (c : Coc X) : X.F →* CExt X c where
  toFun x := ⟨x,1⟩
  map_one' := rfl
  map_mul' x y := by
    change CExt.mk (x*y) 1 = CExt.mk (x * X.rho (c.s 1) y * c.t 1 1) (1*1)
    rw [c.s1, c.t1, actone, mul_one, one_mul]

lemma cbase_incl {X : CrossedModule.{u}} (c : Coc X) (x : X.F) :
    cbase c (cincl c x) = X.boundary x := by
  change X.boundary x * c.s 1 = X.boundary x
  rw [c.s1,mul_one]

lemma cquot {X : CrossedModule.{u}} (c : Coc X) (z : CExt X c) : cq X (cbase c z) = cproj c z := by
  change cq X (X.boundary z.x * c.s z.i) = z.i
  rw [map_mul, c.hs, (bqone X _).2 ⟨z.x,rfl⟩,one_mul]

lemma cconj {X : CrossedModule.{u}} (c : Coc X) (z : CExt X c) (x : X.F) :
    cincl c (X.rho (cbase c z) x) = z * cincl c x * z⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).mpr
  obtain ⟨y,i⟩ := z
  change CExt.mk (X.rho (X.boundary y * c.s i) x * X.rho (c.s 1) y * c.t 1 i) (1*i) =
    CExt.mk (y * X.rho (c.s i) x * c.t i 1) (i*1)
  rw [actmul, X.2.2.2.2, c.s1, actone, c.t1, c.t2]
  simp only [inv_mul_cancel_right,one_mul,mul_one]

set_option maxHeartbeats 2000000 in
lemma coc_span (X : CrossedModule.{u}) (c : Coc X) (tr : triv X)
    (cm : cmQ X) : ∃ Y, Y.IsQuasiAbelian ∧ CrossedZigzag X Y := by
  let K := X.boundary.ker
  let kc : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (kcomm X x y) }
  let pc : CommGroup X.pi1 := { (inferInstance : Group X.pi1) with mul_comm := cm }
  let Y := abCM (1 : K →* X.pi1)
  let d : (X.F × K) →* CExt X c := (cincl c).comp (MonoidHom.fst X.F K)
  let r : CExt X c →* MulAut (X.F × K) :=
    { toFun := fun g => (X.rho (cbase c g)).prodCongr (MulEquiv.refl K)
      map_one' := by
        apply MulEquiv.ext
        rintro ⟨x,k⟩
        change (X.rho (cbase c 1) x,k) = (x,k)
        rw [map_one, actone]
      map_mul' := by
        intro g h
        apply MulEquiv.ext
        rintro ⟨x,k⟩
        change (X.rho (cbase c (g*h)) x,k) = (X.rho (cbase c g) (X.rho (cbase c h) x),k)
        rw [map_mul, actmul] }
  let Z : CrossedModule.{u} := ⟨GrpCat.of (X.F × K), GrpCat.of (CExt X c), ⟨(d,r), by
    constructor
    · rintro g ⟨x,k⟩
      exact cconj c g x
    · rintro ⟨x,k⟩ ⟨y,l⟩
      change (X.rho (cbase c (cincl c x)) y,l) = (x*y*x⁻¹,k*l*k⁻¹)
      rw [cbase_incl, X.2.2.2.2, mul_comm k l, mul_inv_cancel_right]⟩⟩
  let a : (X.F × K) →* X.F :=
    ⟨⟨fun x => x.1 * x.2, one_mul 1⟩, by
      rintro ⟨x,k⟩ ⟨y,l⟩
      change x*y*((k : X.F)*(l : X.F)) = x*(k : X.F)*(y*(l : X.F))
      rw [mul_assoc x (k : X.F), ← mul_assoc (k : X.F) y, kcomm X k y]
      simp only [mul_assoc]⟩
  have hd (x : X.F × K) : X.boundary (a x) = cbase c (d x) := by
    change X.boundary (x.1 * (x.2 : X.F)) = cbase c (cincl c x.1)
    rw [cbase_incl, map_mul, show X.boundary (x.2 : X.F) = 1 from x.2.property, mul_one]
  have hin (x : X.F × K) (h : d x = 1) : x.1 = 1 := congrArg CExt.x h
  have hpre (z : CExt X c) (h : cproj c z = 1) : ∃ x : X.F × K, d x = z := by
    obtain ⟨x,i⟩ := z
    change i = 1 at h
    subst i
    exact ⟨(x,1),rfl⟩
  let SX : BSquare Z.boundary X.boundary := by
    refine ⟨a,cbase c,hd, ?_, ?_, ?_, ?_⟩
    · intro x hx ha
      have hh := hin x hx
      have hk : (x.2 : X.F) = 1 := by change x.1 * (x.2 : X.F) = 1 at ha; simpa [hh] using ha
      exact Prod.ext hh (Subtype.ext hk)
    · intro y hy
      exact ⟨(1,⟨y,hy⟩),rfl,one_mul y⟩
    · intro z hz
      obtain ⟨x,hx⟩ := hz
      change X.boundary x = cbase c z at hx
      apply hpre z
      rw [← cquot, ← hx]
      exact (bqone X _).2 ⟨x,rfl⟩
    · intro g
      have hh : cq X (g * (c.s (cq X g))⁻¹) = 1 := by rw [map_mul,map_inv,c.hs,mul_inv_cancel]
      obtain ⟨x,hx⟩ := (bqone X _).1 hh
      refine ⟨⟨x,cq X g⟩,1,?_⟩
      change g = X.boundary 1 * (X.boundary x * c.s (cq X g))
      rw [map_one,one_mul,hx,inv_mul_cancel_right]
  let SY : BSquare Z.boundary Y.boundary := by
    refine ⟨MonoidHom.snd X.F K,cproj c,fun _ => rfl,
      fun x hx ha => Prod.ext (hin x hx) ha,
      fun y _ => ⟨(1,y),rfl,rfl⟩,?_,?_⟩
    · intro z hz
      obtain ⟨y,hy⟩ := hz
      exact hpre z (show (1 : X.pi1) = cproj c z from hy).symm
    · intro i
      exact ⟨⟨1,i⟩,1,(one_mul i).symm⟩
  have zX : CrossedZigzag Z X := sq_cross Z X SX (by
    rintro g ⟨x,k⟩
    change X.rho (cbase c g) x * (k : X.F) = X.rho (cbase c g) (x * (k : X.F))
    rw [map_mul, tr (cbase c g) k])
  have zY : CrossedZigzag Z Y := sq_cross Z Y SY (by intros; rfl)
  exact ⟨Y,abQA _, Relation.EqvGen.trans X Z Y (Relation.EqvGen.symm Z X zX) zY⟩

lemma ab_extend {A B J : Type u} [CommGroup A] [CommGroup B] [CommGroup J]
    [DivisibleBy (Additive J) ℤ] (f : A →* J) (i : A →* B) (hi : Function.Injective i) :
    ∃ g : B →* J, ∀ x, g (i x) = f x := by
  let ii := AddCommGrpCat.ofHom (MonoidHom.toAdditive i)
  let ff := AddCommGrpCat.ofHom (MonoidHom.toAdditive f)
  have : Mono ii := (AddCommGrpCat.mono_iff_injective ii).mpr hi
  obtain ⟨gg, hgg⟩ := Injective.factors ff ii
  exact ⟨gg.hom.toMultiplicative, fun x => DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hgg) x⟩

lemma ab_embed (A : Type u) [CommGroup A] :
    ∃ (I : Type u) (_ : CommGroup I) (_ : DivisibleBy (Additive I) ℤ) (j : A →* I), Function.Injective j := by
  let V := CharacterModule (Additive A) → ULift.{u} (AddCircle (1 : ℚ))
  let j : Additive A →+ V := ⟨⟨fun a i => ULift.up (i a), by aesop⟩, by aesop⟩
  have dv : DivisibleBy V ℤ := inferInstance
  refine ⟨Multiplicative V, inferInstance, dv, j.toMultiplicative, ?_⟩
  change Function.Injective j
  apply (injective_iff_map_eq_zero j).mpr
  intro a h
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  exact congrArg (fun v : V => (v c).down) h

lemma ab_span {A B K Q : Type u} [CommGroup A] [CommGroup B] [CommGroup K] [CommGroup Q]
    (d : A →* B) (q : B →* Q) (hs : Function.Surjective q)
    (hq : ∀ b, q b = 1 ↔ ∃ a, d a = b) (k : K ≃* d.ker) :
    ∃ (I J : Type u) (_ : CommGroup I) (_ : CommGroup J) (e : I →* J),
      Nonempty (BSquare d e) ∧ Nonempty (BSquare (1 : K →* Q) e) := by
  obtain ⟨I, iI, di, j, hj⟩ := ab_embed A
  let i : K →* I := j.comp (d.ker.subtype.comp k.toMonoidHom)
  let N := i.range
  let P := I ⧸ N
  let r : I →* P := QuotientGroup.mk' N
  have hr : Function.Surjective r := QuotientGroup.mk'_surjective N
  have hri (x : I) : r x = 1 ↔ ∃ a : K, i a = x := QuotientGroup.eq_one_iff _
  have hrj (x : A) : r (j x) = 1 ↔ d x = 1 := by
    rw [hri]
    constructor
    · rintro ⟨a, ha⟩
      have hh : (k a : A) = x := hj ha
      rw [← hh]
      exact (k a).property
    · intro hx
      obtain ⟨a, ha⟩ := k.surjective ⟨x,hx⟩
      exact ⟨a, congrArg (fun v : d.ker => j v) ha⟩
  let dp : DivisibleBy (Additive P) ℤ := hr.divisibleBy r.toAdditive (fun a n => map_zsmul r.toAdditive n a)
  have hker : d.ker ≤ (r.comp j).ker := fun x hx => (hrj x).2 hx
  let f : d.range →* P := (QuotientGroup.lift d.ker (r.comp j) hker).comp
      (QuotientGroup.quotientKerEquivRange d).symm.toMonoidHom
  have hf (x : A) : f (d.rangeRestrict x) = r (j x) := by
    change QuotientGroup.lift d.ker (r.comp j) hker ((QuotientGroup.quotientKerEquivRange d).symm (d.rangeRestrict x)) = _
    rw [show d.rangeRestrict x = QuotientGroup.quotientKerEquivRange d (QuotientGroup.mk x) from rfl,
      MulEquiv.symm_apply_apply]
    rfl
  obtain ⟨g, hg⟩ := ab_extend f d.range.subtype Subtype.val_injective
  have hg' (x : A) : g (d x) = r (j x) := (hg (d.rangeRestrict x)).trans (hf x)
  let e : I →* (P × Q) := r.prod 1
  let e₂ : B →* (P × Q) := g.prod q
  let e₃ : Q →* (P × Q) := (1 : Q →* P).prod (MonoidHom.id Q)
  have ee (z : P × Q) : (∃ y, e y = z) ↔ z.2 = 1 := by
    constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro hz
      obtain ⟨y, hy⟩ := hr z.1
      exact ⟨y, Prod.ext hy hz.symm⟩
  have es (z b : P × Q) (h : b.2 = z.2) : ∃ y, z = e y * b := by
    have hh : (z*b⁻¹).2 = 1 := by change z.2 * (b.2)⁻¹ = 1; rw [h, mul_inv_cancel]
    obtain ⟨y, hy⟩ := (ee _).2 hh
    exact ⟨y, (eq_mul_inv_iff_mul_eq.mp hy).symm⟩
  refine ⟨I, P × Q, iI, inferInstance, e, ⟨⟨j,e₂,?_,?_,?_,?_,?_⟩⟩, ⟨⟨i,e₃,?_,?_,?_,?_,?_⟩⟩⟩
  · intro x
    exact Prod.ext (hg' x).symm ((hq _).2 ⟨x,rfl⟩).symm
  · intro x _ hx
    exact hj (hx.trans j.map_one.symm)
  · intro y hy
    have hh : r y = 1 := congrArg Prod.fst hy
    obtain ⟨a, ha⟩ := (hri y).mp hh
    exact ⟨k a, (k a).property, ha⟩
  · intro b hb
    exact (hq b).mp ((ee _).mp hb)
  · intro z
    obtain ⟨b, hb⟩ := hs z.2
    exact ⟨b, es z (e₂ b) hb⟩
  · intro x
    exact Prod.ext ((hri _).2 ⟨x,rfl⟩) rfl
  · intro x _ hx
    have hii : Function.Injective i := hj.comp (Subtype.val_injective.comp k.injective)
    exact hii (hx.trans i.map_one.symm)
  · intro y hy
    obtain ⟨x,hx⟩ := (hri y).mp (congrArg Prod.fst hy)
    exact ⟨x,rfl,hx⟩
  · intro x hx
    exact ⟨1, ((ee _).mp hx).symm⟩
  · intro z
    exact ⟨z.2, es z (e₃ z.2) rfl⟩

lemma cq_comm (X : CrossedModule.{u}) (h : ∀ a b : X.G, a*b=b*a) : cmQ X := by
  intro a b
  obtain ⟨g,rfl⟩ := bqsur X a
  obtain ⟨k,rfl⟩ := bqsur X b
  rw [← map_mul, ← map_mul, h]

lemma good_ab {A B : Type u} [CommGroup A] [CommGroup B] (d : A →* B) : good (abCM d) := by
  let X := abCM d
  have hc : cmQ X := cq_comm X (mul_comm (G := B))
  let qcomm : CommGroup X.pi1 := { (inferInstance : Group X.pi1) with mul_comm := hc }
  obtain ⟨I,J,iI,iJ,e,⟨s⟩,⟨t⟩⟩ := ab_span (K := ↥d.ker) d (cq X) (bqsur X) (bqone X) (MulEquiv.refl d.ker)
  let Y := abCM (1 : d.ker →* X.pi1)
  have zx : CrossedZigzag X (abCM e) := sq_cross X (abCM e) s (by intros; rfl)
  have zy : CrossedZigzag Y (abCM e) := sq_cross Y (abCM e) t (by intros; rfl)
  have gy : good Y := ⟨cq_comm Y (mul_comm (G := X.pi1)), fun _ _ => rfl, splitZC _ _⟩
  exact (good_zig (cz_span zx zy)).mpr gy

lemma center_zig (X : CrossedModule.{u}) (h : X.IsQuasiAbelian) : CrossedZigzag X.center X :=
  Relation.EqvGen.rel _ _ ⟨_,_,h⟩

lemma good_qa (X : CrossedModule.{u}) (h : X.IsQuasiAbelian) : good X := by
  let := X.sourceCenterGroup
  let := X.targetCenterGroup
  exact (good_zig (center_zig X h)).mp (good_ab X.centerBoundary)

abbrev av (A : Type u) [CommGroup A] : AddCommGrpCat.{u} := AddCommGrpCat.of (Additive A)
abbrev ah {A B : Type u} [CommGroup A] [CommGroup B] (f : A →* B) : av A ⟶ av B := AddCommGrpCat.ofHom f.toAdditive
lemma db_rel : (ComplexShape.up ℤ).Rel (-1) 0 := by norm_num [ComplexShape.up]
lemma db_ne : (-1 : ℤ) ≠ 0 := by norm_num
noncomputable abbrev db {A B : AddCommGrpCat.{u}} (d : A ⟶ B) := double d db_rel
noncomputable abbrev dbc {A B : Type u} [CommGroup A] [CommGroup B] (d : A →* B) := db (ah d)

noncomputable def dbf {A B C D : AddCommGrpCat.{u}} {d : A ⟶ B} {e : C ⟶ D}
    (a : A ⟶ C) (b : B ⟶ D) (h : a ≫ e = d ≫ b) : db d ⟶ db e :=
  mkHomFromDouble db_rel db_ne (a ≫ (doubleXIso₀ e db_rel).inv) (b ≫ (doubleXIso₁ e db_rel db_ne).inv)
    (by simp [double_d e db_rel db_ne, h, Category.assoc])
    (by intro k _; rw [double_d_eq_zero₀ _ _ _ _ db_ne.symm, comp_zero])

noncomputable def dbK {A B : AddCommGrpCat.{u}} (d : A ⟶ B) :
    KernelFork ((db d).d (-1) 0) := KernelFork.ofι
  ((AddCommGrpCat.kernelCone d).ι ≫ (doubleXIso₀ d db_rel).inv) (by
    simp only [double_d d db_rel db_ne, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, KernelFork.condition,zero_comp])

noncomputable def dbKL {A B : AddCommGrpCat.{u}} (d : A ⟶ B) : IsLimit (dbK d) := by
  apply KernelFork.isLimitOfIsLimitOfIff (AddCommGrpCat.kernelIsLimit d) _ (doubleXIso₀ d db_rel).symm
  intro W φ
  have hh : φ ≫ (doubleXIso₀ d db_rel).symm.hom ≫ (db d).d (-1) 0 = (φ ≫ d) ≫ (doubleXIso₁ d db_rel db_ne).inv := by
    simp [double_d d db_rel db_ne, Category.assoc]
  rw [hh]
  constructor
  · intro h; rw [h,zero_comp]
  · intro h; apply (cancel_mono (doubleXIso₁ d db_rel db_ne).inv).mp; rw [h,zero_comp]

noncomputable def dbQ {A B : AddCommGrpCat.{u}} (d : A ⟶ B) :
    CokernelCofork ((db d).d (-1) 0) := CokernelCofork.ofπ
  ((doubleXIso₁ d db_rel db_ne).hom ≫ (AddCommGrpCat.cokernelCocone d).π) (by
    simp [double_d d db_rel db_ne, Category.assoc, CokernelCofork.condition])

noncomputable def dbQL {A B : AddCommGrpCat.{u}} (d : A ⟶ B) : IsColimit (dbQ d) := by
  apply CokernelCofork.isColimitOfIsColimitOfIff (AddCommGrpCat.cokernelIsColimit d) _ (doubleXIso₁ d db_rel db_ne)
  intro W φ
  rw [double_d d db_rel db_ne]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  constructor
  · intro h; rw [h,comp_zero]
  · intro h; apply (cancel_epi (doubleXIso₀ d db_rel).hom).mp; rw [h,comp_zero]

lemma db_iso {A B C D : AddCommGrpCat.{u}} (l : A ≅ B) (k : B ⟶ C) (r : D ≅ C) [IsIso k] : IsIso (l.hom ≫ k ≫ r.inv) := by infer_instance

set_option maxHeartbeats 1500000 in
lemma db_good {A B C D : AddCommGrpCat.{u}} {d : A ⟶ B} {e : C ⟶ D}
    (a : A ⟶ C) (b : B ⟶ D) (h : a ≫ e = d ≫ b)
    (k : (AddCommGrpCat.kernelCone d).pt ⟶ (AddCommGrpCat.kernelCone e).pt)
    (q : (AddCommGrpCat.cokernelCocone d).pt ⟶ (AddCommGrpCat.cokernelCocone e).pt)
    [IsIso k] [IsIso q]
    (hk : (AddCommGrpCat.kernelCone d).ι ≫ a = k ≫ (AddCommGrpCat.kernelCone e).ι)
    (hq : b ≫ (AddCommGrpCat.cokernelCocone e).π = (AddCommGrpCat.cokernelCocone d).π ≫ q) :
    QuasiIso (dbf a b h) := by
  apply (quasiIso_iff _).mpr
  intro i
  by_cases hi : i = -1
  · subst i
    rw [quasiIsoAt_iff' _ (-2) (-1) 0 (ComplexShape.prev_eq' _ (by norm_num)) (ComplexShape.next_eq' _ db_rel), ShortComplex.quasiIso_iff]
    let S := (db d).sc' (-2) (-1) 0
    let T := (db e).sc' (-2) (-1) 0
    let f : S ⟶ T := (shortComplexFunctor' AddCommGrpCat (ComplexShape.up ℤ) (-2) (-1) 0).map (dbf a b h)
    change IsIso (ShortComplex.homologyMap f)
    have hfd : S.f = 0 := double_d_eq_zero₀ d db_rel (-2) (-1) (by norm_num)
    have hfe : T.f = 0 := double_d_eq_zero₀ e db_rel (-2) (-1) (by norm_num)
    have hk' : (dbK d).ι ≫ f.τ₂ = k ≫ (dbK e).ι := by
      change (_ ≫ (doubleXIso₀ d db_rel).inv) ≫ (dbf a b h).f (-1) = k ≫ (_ ≫ (doubleXIso₀ e db_rel).inv)
      simp [dbf, Category.assoc, reassoc_of% hk]
    let z := ShortComplex.HomologyMapData.ofIsLimitKernelFork f hfd (dbK d) (dbKL d) hfe (dbK e) (dbKL e) k hk'
    rw [z.left.homologyMap_eq f]
    exact db_iso _ k _
  · by_cases hi' : i = 0
    · subst i
      rw [quasiIsoAt_iff' _ (-1) 0 1 (ComplexShape.prev_eq' _ db_rel) (ComplexShape.next_eq' _ (by norm_num)), ShortComplex.quasiIso_iff]
      let S := (db d).sc' (-1) 0 1
      let T := (db e).sc' (-1) 0 1
      let f : S ⟶ T := (shortComplexFunctor' AddCommGrpCat (ComplexShape.up ℤ) (-1) 0 1).map (dbf a b h)
      change IsIso (ShortComplex.homologyMap f)
      have hgd : S.g = 0 := double_d_eq_zero₀ d db_rel 0 1 (by norm_num)
      have hge : T.g = 0 := double_d_eq_zero₀ e db_rel 0 1 (by norm_num)
      have hq' : f.τ₂ ≫ (dbQ e).π = (dbQ d).π ≫ q := by
        change (dbf a b h).f 0 ≫ ((doubleXIso₁ e db_rel db_ne).hom ≫ _) = ((doubleXIso₁ d db_rel db_ne).hom ≫ _) ≫ q
        simp [dbf, Category.assoc, hq]
      let z := ShortComplex.HomologyMapData.ofIsColimitCokernelCofork f hgd (dbQ d) (dbQL d) hge (dbQ e) (dbQL e) q hq'
      rw [z.right.homologyMap_eq f]
      exact db_iso _ q _
    · apply (quasiIsoAt_iff_exactAt _ _ (ExactAt.of_isZero (isZero_double_X d db_rel i hi hi'))).mpr
      exact ExactAt.of_isZero (isZero_double_X e db_rel i hi hi')

lemma of_bij {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (h : Function.Bijective f) : IsIso f := by
  have : Mono f := (AddCommGrpCat.mono_iff_injective f).mpr h.1
  have : Epi f := (AddCommGrpCat.epi_iff_surjective f).mpr h.2
  exact isIso_of_mono_of_epi f

set_option maxHeartbeats 1500000 in
lemma sq_complex {A B C D : Type u} [CommGroup A] [CommGroup B] [CommGroup C] [CommGroup D]
    {d : A →* B} {e : C →* D} (s : BSquare d e) : ComplexZigzag (dbc d) (dbc e) := by
  let k : d.toAdditive.ker →+ e.toAdditive.ker := (s.a.toAdditive.comp d.toAdditive.ker.subtype).codRestrict _ (by
    rintro ⟨x,hx⟩
    have hx' : d x.toMul = 1 := hx
    have h := s.comm x.toMul
    rw [hx',map_one] at h
    exact h)
  let q := QuotientAddGroup.map d.toAdditive.range e.toAdditive.range s.b.toAdditive (by
    intro y hy
    change ∃ x, d x = y at hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨s.a x,s.comm x⟩)
  let kk : (AddCommGrpCat.kernelCone (ah d)).pt ⟶ (AddCommGrpCat.kernelCone (ah e)).pt := AddCommGrpCat.ofHom k
  let qq : (AddCommGrpCat.cokernelCocone (ah d)).pt ⟶ (AddCommGrpCat.cokernelCocone (ah e)).pt := AddCommGrpCat.ofHom q
  have ki : IsIso kk := of_bij kk (show Function.Bijective k from by
    constructor
    · apply (injective_iff_map_eq_zero k).mpr
      intro x hx
      exact Subtype.ext (s.injK x.val.toMul x.property (congrArg Subtype.val hx))
    · intro y
      obtain ⟨x,hx,ha⟩ := s.surK y.val.toMul y.property
      exact ⟨⟨x,hx⟩, Subtype.ext ha⟩)
  have qi : IsIso qq := of_bij qq (show Function.Bijective q from by
    constructor
    · apply (injective_iff_map_eq_zero q).mpr
      intro x hx
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective d.toAdditive.range x
      change QuotientAddGroup.mk' e.toAdditive.range (s.b.toAdditive b) = 0 at hx
      exact (QuotientAddGroup.eq_zero_iff _).mpr (s.injQ b.toMul ((QuotientAddGroup.eq_zero_iff _).mp hx))
    · intro y
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective e.toAdditive.range y
      obtain ⟨x,w,h⟩ := s.surQ z.toMul
      refine ⟨QuotientAddGroup.mk' d.toAdditive.range x, ?_⟩
      change QuotientAddGroup.mk' e.toAdditive.range (s.b.toAdditive x) = _
      have h' : z = e.toAdditive w + s.b.toAdditive x := h
      have hw : QuotientAddGroup.mk' e.toAdditive.range (e.toAdditive w) = 0 :=
        (QuotientAddGroup.eq_zero_iff (N := e.toAdditive.range) (e.toAdditive w)).mpr ⟨w,rfl⟩
      rw [h',map_add,hw,zero_add])
  have h : ah s.a ≫ ah e = ah d ≫ ah s.b := AddCommGrpCat.ext (fun x => s.comm x)
  apply Relation.EqvGen.rel
  refine ⟨dbf (ah s.a) (ah s.b) h, (mem_quasiIso_iff _).mpr ?_⟩
  exact @db_good _ _ _ _ (ah d) (ah e) (ah s.a) (ah s.b) h kk qq ki qi
    (AddCommGrpCat.ext (fun _ => rfl)) (AddCommGrpCat.ext (fun _ => rfl))

lemma cx_span {A B C : CochainComplex AddCommGrpCat.{u} ℤ} (h : ComplexZigzag A C) (k : ComplexZigzag B C) :
    ComplexZigzag A B := Relation.EqvGen.trans A C B h (Relation.EqvGen.symm B C k)

lemma ab_complex_split {A B K Q : Type u} [CommGroup A] [CommGroup B] [CommGroup K] [CommGroup Q]
    (d : A →* B) (q : B →* Q) (hs : Function.Surjective q)
    (hq : ∀ b, q b = 1 ↔ ∃ a, d a = b) (k : K ≃* d.ker) :
    ComplexZigzag (dbc d) (dbc (1 : K →* Q)) := by
  obtain ⟨I,J,iI,iJ,e,⟨s⟩,⟨t⟩⟩ := ab_span d q hs hq k
  exact cx_span (sq_complex s) (sq_complex t)

set_option maxHeartbeats 1500000 in
lemma centers_complex (X Y : CrossedModule.{u}) (hX : X.IsQuasiAbelian) (hY : Y.IsQuasiAbelian)
    (z : CrossedZigzag X Y) : ComplexZigzag X.centerComplex Y.centerComplex := by
  let := X.sourceCenterGroup
  let := X.targetCenterGroup
  let := Y.sourceCenterGroup
  let := Y.targetCenterGroup
  have zz : CrossedZigzag X.center Y.center := cz_span (Relation.EqvGen.trans X.center X Y (center_zig X hX) z) (center_zig Y hY)
  obtain ⟨⟨p⟩,⟨k⟩⟩ := pi_zig zz
  let K := X.centerBoundary.ker
  let Q := X.center.pi1
  let qcomm : CommGroup Q := { (inferInstance : Group Q) with mul_comm := cq_comm X.center (mul_comm (G := X.targetCenter)) }
  have hx := ab_complex_split (K := ↥K) X.centerBoundary (cq X.center) (bqsur X.center) (bqone X.center) (MulEquiv.refl K)
  let qY : Y.targetCenter →* Q := p.symm.toMonoidHom.comp (cq Y.center)
  have hy0 (b : Y.targetCenter) : qY b = 1 ↔ ∃ a, Y.centerBoundary a = b := by
    change p.symm (cq Y.center b) = 1 ↔ _
    rw [← p.symm.map_one, p.symm.injective.eq_iff]
    exact bqone Y.center b
  have hy := ab_complex_split (K := ↥K) Y.centerBoundary qY (p.symm.surjective.comp (bqsur Y.center)) hy0 k
  exact cx_span hx hy

end OMA.S_mo_106436

open OMA.S_mo_106436

theorem OMA.solution : type_of% @OMA.S_mo_106436.main := by
  constructor
  · intro X
    change (∃ Y, Y.IsQuasiAbelian ∧ CrossedZigzag X Y) ↔ good X
    constructor
    · rintro ⟨Y,hY,z⟩
      exact (good_zig z).mpr (good_qa Y hY)
    · rintro ⟨hc,tr,hz⟩
      obtain ⟨c⟩ := normalize_coc X tr hz
      exact coc_span X c tr hc
  · exact centers_complex