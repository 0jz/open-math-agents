import OMAStatements.S_mo_440876
namespace Ctr
open Monoid CoprodI
abbrev C := Multiplicative (ZMod 2)
abbrev I := Fin 4
abbrev F := fun _ : I => C
abbrev W := CoprodI F
abbrev t : C := Multiplicative.ofAdd 1
def gen (i : I) : W := of (i := i) t
lemma casesC (x : C) : x = 1 ∨ x = t := by revert x; decide
lemma tsq : t*t = 1 := by decide
lemma gensq (i : I) : gen i * gen i = 1 := by unfold gen; rw [← map_mul, tsq, map_one]
def fromC {M : Type*} [Monoid M] (a : M) (h : a*a = 1) : C →* M where
  toFun x := if x = 1 then 1 else a
  map_one' := by simp
  map_mul' x y := by rcases casesC x with rfl|rfl <;> rcases casesC y with rfl|rfl <;> simp [tsq, show t ≠ 1 by decide, h]
def rep {M : Type*} [Monoid M] (a : I → M) (h : ∀ i, a i*a i=1) : W →* M := lift fun i => fromC (a i) (h i)
@[simp] lemma repGen {M : Type*} [Monoid M] (a : I → M) (h) (i : I) : rep a h (gen i) = a i := by simp [gen, rep, fromC, show t ≠ 1 by decide]
lemma genInd {P : W → Prop} (g : W) (h1 : P 1) (ht : ∀ i, P (gen i)) (hm : ∀ x y, P x → P y → P (x*y)) : P g := by
  induction g using CoprodI.induction_on with
  | one => exact h1
  | of i x => rcases casesC x with rfl|rfl; simpa using h1; exact ht i
  | mul x y hx hy => exact hm x y hx hy

def step {X : Type*} [MulAction W X] (f : I → X → ℤ) (i : I) (p : X × ℤ) : X × ℤ :=
  (gen i • p.1, p.2 + f i (gen i • p.1) - f i p.1)
lemma stepStep {X : Type*} [MulAction W X] (f : I → X → ℤ) (i : I) (p : X × ℤ) : step f i (step f i p) = p := by
  cases p; simp [step, ← mul_smul, gensq]
def stepP {X : Type*} [MulAction W X] (f : I → X → ℤ) (i : I) : Equiv.Perm (X × ℤ) := ⟨step f i, step f i, stepStep f i, stepStep f i⟩
def rho {X : Type*} [MulAction W X] (f : I → X → ℤ) := rep (stepP f) (fun i => Equiv.ext (stepStep f i))
lemma rhoShape {X : Type*} [MulAction W X] (f : I → X → ℤ) (g : W) (x : X) (n : ℤ) : rho f g (x,n) = (g • x, n + (rho f g (x,0)).2) := by
  induction g using genInd generalizing x n with
  | h1 => simp
  | ht i => simp [rho, stepP, step]; abel
  | hm a b ha hb =>
    simp only [map_mul, Equiv.Perm.mul_apply, mul_smul]
    rw [hb x n, hb x 0, zero_add, ha _ (n + _), ha _ ((rho f b (x,0)).2), add_assoc]
lemma rhoFix {X : Type*} [MulAction W X] (f : I → X → ℤ) (g : W) (x : X) (hx : g • x = x) (hg : g*g=1) : rho f g (x,0) = (x,0) := by
  have hh : rho f g (rho f g (x,0)) = (x,0) := by rw [← Equiv.Perm.mul_apply, ← map_mul, hg, map_one]; rfl
  have hk := rhoShape f g x 0
  let k := (rho f g (x,0)).2
  have h0 : rho f g (x,0) = (x,k) := by simpa [hx,k] using hk
  rw [h0, rhoShape, hx] at hh
  have hv := congrArg Prod.snd hh
  have hz : k = 0 := by change k + k = 0 at hv; omega
  rw [h0,hz]

def triple {X : Type*} (x y z u v w : X) : Prop :=
  (x = u ∧ y = v ∧ z = w) ∨ (x = u ∧ y = w ∧ z = v) ∨
  (x = v ∧ y = u ∧ z = w) ∨ (x = w ∧ y = v ∧ z = u)
lemma tripleOf {X : Type*} (a : X → X) (ha : Function.Involutive a) (x y z : X)
  (h : ∀ f : X → ℤ, f x + f y + f z = f (a x) + f (a y) + f (a z)) : triple x y z (a x) (a y) (a z) := by
  classical
  have H (v : X) := h (fun k => if k = v then 1 else 0)
  have hx := H x; have hy := H y; have hz := H z
  have ax := ha x; have ay := ha y; have az := ha z
  unfold triple
  grind (splits := 36)

def spell {M : Type*} [Mul M] (s : I → M) : M := s 0 * (s 1 * (s 0 * (s 1 * (s 2 * (s 3 * (s 1 * (s 0 * (s 3 * (s 2 * (s 3 * s 2))))))))))
lemma stepPair {X : Type*} [MulAction W X] (f : I → X → ℤ) (i : I) (x : X) (k : ℤ) : stepP f i (x,k) = (gen i • x,k + f i (gen i • x) - f i x) := rfl
set_option maxHeartbeats 2000000 in
lemma walk {X : Type*} [MulAction W X] (x v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : X)
  (e1 : gen 2 • x = v1) (e2 : gen 3 • v1 = v2) (e3 : gen 2 • v2 = v3) (e4 : gen 3 • v3 = v4)
  (e5 : gen 0 • v4 = v5) (e6 : gen 1 • v5 = v6) (e7 : gen 3 • v6 = v7) (e8 : gen 2 • v7 = v8)
  (e9 : gen 1 • v8 = v9) (e10 : gen 0 • v9 = v10) (e11 : gen 1 • v10 = v11) (e12 : gen 0 • v11 = x)
  (h : ∀ f : I → X → ℤ, rho f (spell gen) (x,0) = (x,0)) : ∀ i, gen i • x = x := by
  have hi (i : I) : Function.Involutive (fun y : X => gen i • y) := by intro y; simp [← mul_smul,gensq]
  have bal (f : I → X → ℤ) := congrArg Prod.snd (h f)
  simp only [rho,spell,map_mul,repGen,Equiv.Perm.mul_apply,stepPair,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12] at bal
  have f0 := tripleOf _ (hi 0) v4 v9 v11 (fun f => by
    have hh := bal (fun i y => if i=0 then f y else 0); simp +decide at hh; simp only [e5,e10,e12]; linarith only [hh])
  have f1 := tripleOf _ (hi 1) v5 v8 v10 (fun f => by
    have hh := bal (fun i y => if i=1 then f y else 0); simp +decide at hh; simp only [e6,e9,e11]; linarith only [hh])
  have f2 := tripleOf _ (hi 2) x v2 v7 (fun f => by
    have hh := bal (fun i y => if i=2 then f y else 0); simp +decide at hh; simp only [e1,e3,e8]; linarith only [hh])
  have f3 := tripleOf _ (hi 3) v1 v3 v6 (fun f => by
    have hh := bal (fun i y => if i=3 then f y else 0); simp +decide at hh; simp only [e2,e4,e7]; linarith only [hh])
  clear hi h bal
  unfold triple at *
  suffices gen 0 • x = x ∧ gen 1 • x = x ∧ gen 2 • x = x ∧ gen 3 • x = x by
    intro i; fin_cases i <;> first | exact this.1 | exact this.2.1 | exact this.2.2.1 | exact this.2.2.2
  grind (splits := 32) only
lemma rigid {X : Type*} [MulAction W X] (x : X) (h : ∀ f : I → X → ℤ, rho f (spell gen) (x,0) = (x,0)) : ∀ i, gen i • x = x := by
  apply walk x _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ h
  simpa only [spell,mul_smul] using congrArg Prod.fst ((rhoShape (fun _ _ => 0) (spell gen) x 0).symm.trans (h _))
lemma full (H : Subgroup W) (l : List W) (hp : l.prod = spell gen) (hl : ∀ u ∈ l, u ∈ H ∧ u*u=1) : ∀ u, u ∈ H := by
  let x : W ⧸ H := ((1 : W) : W ⧸ H)
  have hx (u : W) : u ∈ H ↔ u • x = x := by change u ∈ H ↔ u ∈ MulAction.stabilizer W x; rw [MulAction.stabilizer_quotient]
  have hgen := rigid x (fun f => by
    rw [← hp]; clear hp
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.prod_cons, map_mul, Equiv.Perm.mul_apply]
      have hb := hl b (by simp)
      rw [ih (fun u hu => hl u (by simp [hu]))]
      exact rhoFix f b x ((hx _).mp hb.1) hb.2)
  intro u; exact genInd u H.one_mem (fun i => (hx _).mpr (hgen i)) (fun _ _ => H.mul_mem)

abbrev L := (i : I) × F i
def val (x : L) : W := of (i := x.1) x.2
lemma valInv (x : L) : (val x)⁻¹ = val x := by
  rw [val, ← map_inv]; congr 1; exact (show ∀ z : C, z⁻¹ = z by decide) x.2
lemma revProd (l : List L) : (l.reverse.map val).prod = (l.map val).prod⁻¹ := by
  induction l with
  | nil => simp
  | cons x xs ih => simpa [valInv] using congrArg (· * val x) ih
lemma palProd (l : List L) (h : l.reverse = l) : (l.map val).prod = 1 ∨ ∃ i, IsConj (gen i) (l.map val).prod := by
  induction l using List.bidirectionalRec with
  | nil => simp
  | singleton x =>
    rcases x with ⟨i,x⟩
    rcases casesC x with rfl | rfl
    · left; simp [val]
    · right; exact ⟨i, by simp only [List.map_singleton,List.prod_singleton]; apply IsConj.refl⟩
  | cons_append x l y ih =>
    simp at h
    obtain ⟨rfl, hl, _⟩ := h
    specialize ih hl
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.prod_append, mul_one]
    rcases ih with hh | ⟨i, hh⟩
    · left; rw [hh, one_mul]; simpa only [valInv] using mul_inv_cancel (val y)
    · right; refine ⟨i, hh.trans (isConj_iff.mpr ⟨val y, by simp [valInv, mul_assoc]⟩)⟩
lemma involClass (g : W) (hg : orderOf g = 2) : ∃ i, IsConj (gen i) g := by
  let w : Word F := Word.equiv g
  have hv : (w.toList.map val).prod = g := Word.equiv.symm_apply_apply g
  let r : Word F := ⟨w.toList.reverse, by simpa using w.ne_one, by rw [List.isChain_reverse]; exact w.chain_ne.imp (fun _ _ h => Ne.symm h)⟩
  have hi : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by simpa [hg,pow_two] using pow_orderOf_eq_one g)
  have hr : r = w := Word.equiv.symm.injective (show (w.toList.reverse.map val).prod = (w.toList.map val).prod by rw [revProd, hv, hi])
  rcases palProd _ (congrArg Word.toList hr) with h | h
  · rw [← hv, h, orderOf_one] at hg; contradiction
  · rwa [hv] at h

abbrev P := Equiv.Perm I
def sigm : I → P := ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 0 1]
def phi : W →* P := rep sigm (by decide)
lemma rel : phi (spell gen) = 1 := by simpa only [spell, phi, map_mul, repGen] using (show spell sigm = 1 by decide)
def tr : Fin 7 → P := ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3]
lemma trConj (i : I) (p : P) : ∃ k, p * sigm i * p⁻¹ = tr k := by
  have h (a b : I) : p * Equiv.swap a b * p⁻¹ = Equiv.swap (p a) (p b) := (Equiv.swap_apply_apply p a b).symm
  have h' : ∀ a b : I, ∃ k, Equiv.swap a b = tr k := by decide
  fin_cases i <;> dsimp [sigm] <;> rw [h] <;> apply h'
def color (m : Fin 7) (i : I) := Nat.testBit (m.val+1) i.val
def keep (p : P) (m : Fin 7) := ∀ i, color m (p i) = color m i
instance (p : P) (m : Fin 7) : Decidable (keep p m) := inferInstanceAs (Decidable (∀ i, color m (p i) = color m i))
lemma marked (m : Fin 7) : ¬ ∀ i, keep (sigm i) m := by revert m; decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma small {a b c d : Fin 7} (h : tr a * tr b * tr c * tr d = 1) : ∃ m, keep (tr a) m ∧ keep (tr b) m ∧ keep (tr c) m ∧ keep (tr d) m := by revert a b c d; decide

def ksub (m : Fin 7) : Subgroup P where
  carrier := {p | keep p m}
  one_mem' := fun _ => rfl
  mul_mem' {p q} hp hq i := (hp (q i)).trans (hq i)
  inv_mem' {p} hp i := by simpa using (hp (p.symm i)).symm
lemma markedList (l : List P) (hn : l.length ≤ 4) (hp : l.prod = 1) (ht : ∀ p ∈ l, ∃ k, p = tr k) : ∃ m, ∀ p ∈ l, p ∈ ksub m := by
  let T := l ++ List.replicate (4-l.length) (1 : P)
  have hl : T.length = 4 := by simp [T]; omega
  have hprod : T.prod = 1 := by simp [T, hp]
  have ht' : ∀ p ∈ T, ∃ k, p = tr k := by
    intro p h; rcases List.mem_append.mp h with h|h
    · exact ht _ h
    · exact ⟨0,(List.eq_of_mem_replicate h)⟩
  suffices ∃ m, ∀ p ∈ T, p ∈ ksub m by obtain ⟨m,h⟩ := this; exact ⟨m, fun p hp => h p (List.mem_append_left _ hp)⟩
  clear_value T
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, [a,b,c,d] = T := by simpa [List.length_eq_succ_iff] using hl
  obtain ⟨u,rfl⟩ := ht' a (by simp)
  obtain ⟨v,rfl⟩ := ht' b (by simp)
  obtain ⟨z,rfl⟩ := ht' c (by simp)
  obtain ⟨t,rfl⟩ := ht' d (by simp)
  obtain ⟨m,h1,h2,h3,h4⟩ := small (a := u) (b := v) (c := z) (d := t) (by simpa [mul_assoc] using hprod)
  refine ⟨m, ?_⟩; simp only [List.forall_mem_cons]; exact ⟨h1,h2,h3,h4,by simp⟩
end Ctr

open Ctr in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440876.main) := by
  classical
  intro h
  let e : ULift W ≃* W := MulEquiv.ulift
  obtain ⟨s,hs,ho,hn⟩ := h _ ⟨4,⟨e⟩⟩ (e.symm (spell gen))
  let H := Subgroup.closure (Set.range (fun i : Fin s.length => s.get i))
  have sm (i : Fin s.length) : s.get i ∈ H := Subgroup.subset_closure ⟨i,rfl⟩
  have hp : (s.map e).prod = spell gen := by rw [← map_list_prod, ← hs, e.apply_symm_apply]
  have hsall := full (H.comap e.symm.toMonoidHom) (s.map e) hp (by
    intro u hu; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    refine ⟨by simpa using sm i,?_⟩
    have hsq := pow_orderOf_eq_one (s.get i); rw [ho i,pow_two] at hsq; rw [← map_mul,hsq,map_one])
  have hall (u : ULift W) : u ∈ H := by simpa using hsall (e u)
  choose c hc using fun i => involClass (e (s.get i)) ((e.orderOf_eq _).trans (ho i))
  have hinj : Function.Injective c := by
    intro i j he; by_contra hh
    apply hn i j hh
    rw [isConj_iff]
    obtain ⟨z,hz⟩ := isConj_iff.mp ((hc i).symm.trans (he ▸ hc j))
    refine ⟨⟨e.symm z,hall _⟩,Subtype.ext ?_⟩
    apply e.injective; simpa using hz
  have hl : s.length ≤ 4 := by simpa using Fintype.card_le_of_injective c hinj
  let f := phi.comp e.toMonoidHom
  have hfp : (s.map f).prod = 1 := by rw [← map_list_prod, ← hs]; simpa [f] using rel
  obtain ⟨m,hm⟩ := markedList (s.map f) (by simpa using hl) hfp (by
    intro p hp; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨z,hz⟩ := isConj_iff.mp (hc i)
    change ∃ k, phi (e (s.get i)) = tr k
    rw [← hz,map_mul,map_mul,map_inv]; simpa [phi] using trConj (c i) (phi z))
  have hle : H ≤ (ksub m).comap f := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i,rfl⟩; exact hm _ (List.mem_map_of_mem (List.get_mem ..))
  apply marked m; intro i
  have hlast := hle (hall (e.symm (gen i)))
  change phi (e (e.symm (gen i))) ∈ ksub m at hlast
  change sigm i ∈ ksub m
  simpa only [e.apply_symm_apply,phi,repGen] using hlast