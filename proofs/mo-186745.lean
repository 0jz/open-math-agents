import OMAStatements.S_mo_186745

open OMA.S_mo_186745
open scoped Matrix BigOperators

namespace OMA

def mkSL (a b c d : ℤ) (h : a*d-b*c=1) : SL₂ := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two] using h⟩

lemma gcdBez (a c : ℤ) (hn : a ≠ 0 ∨ c ≠ 0) :
    ∃ (g : ℕ) (x y u v : ℤ), 0 < g ∧ a = (g : ℤ)*x ∧ c = (g : ℤ)*y ∧ u*x+v*y=1 := by
  let g := a.gcd c
  have hg : g ≠ 0 := by
    intro h
    have h' := Int.gcd_eq_zero_iff.mp h
    omega
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left a c
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right a c
  change a = (g : ℤ)*x at hx
  change c = (g : ℤ)*y at hy
  refine ⟨g,x,y,Int.gcdA a c,Int.gcdB a c,Nat.pos_of_ne_zero hg,hx,hy,?_⟩
  have hb : (g : ℤ) = a * Int.gcdA a c + c * Int.gcdB a c := Int.gcd_eq_gcd_ab a c
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg
  apply mul_left_cancel₀ hg'
  calc
    (g : ℤ) * (Int.gcdA a c * x + Int.gcdB a c * y) = a * Int.gcdA a c + c * Int.gcdB a c := by
      linear_combination -Int.gcdA a c * hx - Int.gcdB a c * hy
    _ = (g : ℤ)*1 := by rw [mul_one, ← hb]

lemma hnfExists {m : ℕ} (hm : 0 < m) (A : Mat₂) (hA : A.det = m) :
    ∃ (g : SL₂) (a b d : ℤ), 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧ a*d=m ∧
      (g : Mat₂)*A = !![a,b;0,d] := by
  have h0 : A 0 0 ≠ 0 ∨ A 1 0 ≠ 0 := by
    by_contra! h
    rw [Matrix.det_fin_two, h.1, h.2] at hA
    simp at hA
    omega
  obtain ⟨a,x,y,u,v,ha,hx,hy,huv⟩ := gcdBez _ _ h0
  let G := mkSL u v (-y) x (by linear_combination huv)
  let B := (G : Mat₂) * A
  have b0 : B 0 0 = a := by
    change ((G : Mat₂)*A) 0 0 = a
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change u * A 0 0 + v * A 1 0 = a
    rw [hx,hy]
    linear_combination (a : ℤ)*huv
  have b1 : B 1 0 = 0 := by
    change ((G : Mat₂)*A) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change -y * A 0 0 + x * A 1 0 = 0
    rw [hx,hy]
    ring
  let d := B 1 1
  let b := B 0 1
  have hB : B.det = m := by simp [B,Matrix.det_mul,G.property,hA]
  have hd0 : (a : ℤ)*d=m := by simpa [Matrix.det_fin_two,b0,b1,d] using hB
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hd : 0 < d := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos ha'.le h
    omega
  let S := mkSL 1 (-(b/d)) 0 1 (by simp)
  refine ⟨S*G,a,b%d,d,ha',hd,Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd,hd0,?_⟩
  change ((S : Mat₂) * (G : Mat₂)) * A = _
  rw [mul_assoc]
  change (S : Mat₂)*B = _
  ext i j
  fin_cases i <;> fin_cases j
  all_goals (simp [S,mkSL,Matrix.mul_apply,Fin.sum_univ_two,b0,b1]; try rfl)
  change b + -(b / d * d) = b % d
  linarith only [Int.emod_add_ediv_mul b d]

lemma hnfUnique {a b d a' b' d' : ℤ} (g : SL₂) (ha : 0 < a) (ha' : 0 < a')
    (hd : 0 < d) (hb : 0 ≤ b) (hbd : b < d) (hb' : 0 ≤ b') (hbd' : b' < d')
    (h : (g : Mat₂) * !![a,b;0,d] = !![a',b';0,d']) : g = 1 ∧ a = a' ∧ b = b' ∧ d = d' := by
  let C : Mat₂ := g
  have h00 : C 0 0 * a = a' := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat₂ => M 0 0) h
  have h10 : C 1 0 * a = 0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat₂ => M 1 0) h
  have z10 : C 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right ha.ne'
  have hdet : C 0 0 * C 1 1 = 1 := by
    have hg := g.property
    change C.det = 1 at hg
    simpa [Matrix.det_fin_two,z10] using hg
  have pos00 : 0 < C 0 0 := by
    by_contra! hp
    have := mul_nonpos_of_nonpos_of_nonneg hp ha.le
    omega
  have e00 : C 0 0 = 1 := by
    have hunit : IsUnit (C 0 0) := isUnit_iff_exists_inv.mpr ⟨_,hdet⟩
    rcases Int.isUnit_iff.mp hunit with he | he <;> omega
  have e11 : C 1 1 = 1 := by simpa [e00] using hdet
  have ea : a = a' := by simpa [e00] using h00
  have ed : d = d' := by
    have he : C 1 0 * b + C 1 1 * d = d' := by
      simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat₂ => M 1 1) h
    simpa [z10,e11] using he
  subst d'
  have h01 : b + C 0 1 * d = b' := by
    have he : C 0 0 * b + C 0 1 * d = b' := by
      simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat₂ => M 0 1) h
    simpa [e00] using he
  have eb : b = b' := by
    have he := congrArg (· % d) h01
    simpa [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hb hbd,Int.emod_eq_of_lt hb' hbd'] using he
  have z01 : C 0 1 = 0 := by
    have hz : C 0 1 * d = 0 := by omega
    exact (mul_eq_zero.mp hz).resolve_right hd.ne'
  refine ⟨?_,ea,eb,rfl⟩
  apply Subtype.ext
  change C = 1
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact e00 | exact e11 | exact z10 | exact z01

abbrev HParam (m : ℕ) := Σ d : ↥m.divisors, Fin d.val

lemma hParamFacts {m : ℕ} (hm : 0 < m) (t : HParam m) :
    0 < t.1.val ∧ 0 < m / t.1.val ∧ (m / t.1.val) * t.1.val = m := by
  have h : t.1.val ∣ m := (Nat.mem_divisors.mp t.1.property).1
  have hd : 0 < t.1.val := Nat.pos_of_dvd_of_pos h hm
  have he := Nat.div_mul_cancel h
  refine ⟨hd, Nat.pos_of_ne_zero ?_, he⟩
  intro hz
  rw [hz, zero_mul] at he
  omega

def hnfMat {m : ℕ} (hm : 0 < m) (t : HParam m) : detMatrices m :=
  ⟨!![((m/t.1.val : ℕ) : ℤ), (t.2.val : ℤ); 0, (t.1.val : ℤ)], by
    simp only [Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_zero,sub_zero]
    exact_mod_cast (hParamFacts hm t).2.2⟩

lemma hnfParam {m : ℕ} (hm : 0 < m) {a b d : ℤ} (ha : 0 < a) (hd : 0 < d)
    (hb : 0 ≤ b) (hbd : b < d) (hmul : a*d=m) :
    ∃ t : HParam m, (hnfMat hm t).val = !![a,b;0,d] := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  have he : a.toNat*d.toNat=m := by exact_mod_cast (ha'.symm ▸ hd'.symm ▸ hmul)
  have hdvd : d.toNat ∣ m := ⟨a.toNat, by rw [← he,mul_comm]⟩
  have hbdNat : b.toNat < d.toNat := by
    exact_mod_cast (show (b.toNat : ℤ) < (d.toNat : ℤ) by rwa [hb',hd'])
  let t : HParam m := ⟨⟨d.toNat,Nat.mem_divisors.mpr ⟨hdvd,hm.ne'⟩⟩,⟨b.toNat,hbdNat⟩⟩
  have hdNat : 0 < d.toNat := by omega
  have hq : m / d.toNat = a.toNat := by
    rw [← he]
    exact Nat.mul_div_cancel _ hdNat
  exact ⟨t, by change !![((m/d.toNat : ℕ) : ℤ), (b.toNat : ℤ); 0, (d.toNat : ℤ)] = _; rw [hq,ha',hb',hd']⟩

lemma param_ext {m : ℕ} {s t : HParam m} (hd : s.1.val = t.1.val) (hb : s.2.val = t.2.val) : s = t := by
  cases s with
  | mk ds bs =>
    cases t with
    | mk dt bt =>
      have h : ds = dt := Subtype.ext hd
      subst dt
      have h' : bs = bt := Fin.ext hb
      subst bt
      rfl

def actMat {m : ℕ} (g : SL₂) (A : detMatrices m) : detMatrices m :=
  ⟨(g : Mat₂)*A.val, by rw [Matrix.det_mul,g.property,one_mul,A.property]⟩

lemma actMat_mul {m : ℕ} (g h : SL₂) (A : detMatrices m) :
    actMat (g*h) A = actMat g (actMat h A) := Subtype.ext (mul_assoc _ _ _)

@[simp] lemma actMat_one {m : ℕ} (A : detMatrices m) : actMat 1 A = A := Subtype.ext (one_mul _)

lemma orbitForm {N m : ℕ} (A B : detMatrices m) :
    ((Quotient.mk _ A : orbitQuotient N m) = Quotient.mk _ B) ↔
      ∃ g : SL₂, g ∈ gammaUpper N ∧ actMat g A = B := by
  letI := leftAction N m
  change (Quotient.mk (MulAction.orbitRel ↥(gammaUpper N) (detMatrices m)) A = Quotient.mk _ B) ↔ _
  constructor
  · intro h
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
    change actMat g.val B = A at hg
    refine ⟨g.val⁻¹,(gammaUpper N).inv_mem g.property,?_⟩
    rw [← hg,← actMat_mul,inv_mul_cancel,actMat_one]
  · rintro ⟨g,hg,he⟩
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    refine ⟨⟨g⁻¹,(gammaUpper N).inv_mem hg⟩,?_⟩
    change actMat g⁻¹ B = A
    rw [← he,← actMat_mul,inv_mul_cancel,actMat_one]

abbrev RCoset (N : ℕ) := Quotient (QuotientGroup.rightRel (gammaUpper N))

noncomputable def orbitEquiv {N m : ℕ} (hm : 0 < m) : RCoset N × HParam m ≃ orbitQuotient N m := by
  let f : RCoset N × HParam m → orbitQuotient N m := fun (q,t) =>
    Quotient.lift (fun g : SL₂ => Quotient.mk _ (actMat g (hnfMat hm t))) (fun g h hgh => by
      apply (orbitForm _ _).mpr
      refine ⟨h*g⁻¹,QuotientGroup.rightRel_apply.mp hgh,?_⟩
      rw [← actMat_mul, mul_assoc, inv_mul_cancel,mul_one]) q
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨q,s⟩ ⟨r,t⟩
    induction q using Quotient.inductionOn with
    | h g =>
      induction r using Quotient.inductionOn with
      | h h =>
        intro he
        change (Quotient.mk _ (actMat g (hnfMat hm s)) : orbitQuotient N m) =
          Quotient.mk _ (actMat h (hnfMat hm t)) at he
        obtain ⟨k,hk,he⟩ := (orbitForm _ _).mp he
        have ht : actMat (h⁻¹*(k*g)) (hnfMat hm s) = hnfMat hm t := by
          rw [actMat_mul,actMat_mul k g,he,← actMat_mul,inv_mul_cancel,actMat_one]
        obtain ⟨hs,hs',_⟩ := hParamFacts hm s
        obtain ⟨ht',ht'',_⟩ := hParamFacts hm t
        obtain ⟨h1,_,hb,hd⟩ := hnfUnique (h⁻¹*(k*g)) (by exact_mod_cast hs') (by exact_mod_cast ht'')
          (by exact_mod_cast hs) (by positivity) (by exact_mod_cast s.2.isLt)
          (by positivity) (by exact_mod_cast t.2.isLt) (congrArg Subtype.val ht)
        have hkg : k*g = h := by
          have hh := congrArg (h * ·) h1
          simpa [← mul_assoc] using hh
        have hk' : h*g⁻¹ ∈ gammaUpper N := by rwa [← hkg, mul_assoc,mul_inv_cancel,mul_one]
        exact Prod.ext (Quotient.sound (QuotientGroup.rightRel_apply.mpr hk'))
          (param_ext (by exact_mod_cast hd) (by exact_mod_cast hb))
  · intro q
    induction q using Quotient.inductionOn with
    | h A =>
      obtain ⟨g,a,b,d,ha,hd,hb,hbd,hmul,hg⟩ := hnfExists hm A.val A.property
      obtain ⟨t,ht⟩ := hnfParam hm ha hd hb hbd hmul
      have hgt : actMat g A = hnfMat hm t := Subtype.ext (hg.trans ht.symm)
      refine ⟨(Quotient.mk _ g⁻¹,t),?_⟩
      change (Quotient.mk _ (actMat g⁻¹ (hnfMat hm t)) : orbitQuotient N m) = Quotient.mk _ A
      rw [← hgt,← actMat_mul,inv_mul_cancel,actMat_one]

lemma hParamCard (m : ℕ) : Nat.card (HParam m) = ArithmeticFunction.sigma 1 m := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,ArithmeticFunction.sigma_one_apply]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach m.divisors (fun d : ℕ => d)

abbrev PairP (R : Type) [CommRing R] := {v : R × R // IsCoprime v.1 v.2}

def lineRel (R : Type) [CommRing R] : Setoid (PairP R) where
  r a b := a.val.1*b.val.2 = a.val.2*b.val.1
  iseqv := ⟨fun a => mul_comm _ _, fun {a b} h => by
    linear_combination -h, fun {a b c} h₁ h₂ => by
    obtain ⟨u,v,h⟩ := b.property
    linear_combination (u*a.val.1+v*a.val.2)*h₂ + (u*c.val.1+v*c.val.2)*h₁ - (a.val.1*c.val.2-a.val.2*c.val.1)*h⟩

abbrev PLine (R : Type) [CommRing R] := Quotient (lineRel R)

def mapPair {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : PairP R) : PairP S :=
  ⟨(f a.val.1,f a.val.2),a.property.map f⟩

lemma mapRel {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : PairP R)
    (h : (lineRel R).r a b) : (lineRel S).r (mapPair f a) (mapPair f b) := by
  change f a.val.1 * f b.val.2 = f a.val.2 * f b.val.1
  rw [← map_mul,← map_mul]
  exact congrArg f h

def mapLine {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : PLine R → PLine S :=
  Quotient.map (mapPair f) (mapRel f)

def lineEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) : PLine R ≃ PLine S where
  toFun := mapLine e.toRingHom
  invFun := mapLine e.symm.toRingHom
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h a =>
      apply congrArg (Quotient.mk (lineRel R))
      apply Subtype.ext
      exact Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h a =>
      apply congrArg (Quotient.mk (lineRel S))
      apply Subtype.ext
      exact Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)

def pairProd {R S : Type} [CommRing R] [CommRing S] (a : PairP R) (b : PairP S) : PairP (R × S) := by
  refine ⟨((a.val.1,b.val.1),(a.val.2,b.val.2)),?_⟩
  obtain ⟨i,j,h⟩ := a.property
  obtain ⟨k,l,h'⟩ := b.property
  exact ⟨(i,k),(j,l),Prod.ext h h'⟩

noncomputable def lineProd (R S : Type) [CommRing R] [CommRing S] : PLine (R × S) ≃ PLine R × PLine S := by
  let f : PLine (R × S) → PLine R × PLine S := fun a =>
    (mapLine (RingHom.fst R S) a,mapLine (RingHom.snd R S) a)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        intro h
        exact Quotient.sound (Prod.ext (Quotient.exact (congrArg Prod.fst h)) (Quotient.exact (congrArg Prod.snd h)))
  · rintro ⟨a,b⟩
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => exact ⟨Quotient.mk _ (pairProd a b),rfl⟩

def firstChart {R : Type} [CommRing R] (x : R) : PairP R := ⟨(1,x),⟨1,0,by simp⟩⟩
def secondChart {R : Type} [CommRing R] (x : R) : PairP R := ⟨(x,1),⟨0,1,by simp⟩⟩

noncomputable def chartEquiv (R : Type) [CommRing R]
    (hu : ∀ a : PairP R, IsUnit a.val.1 ∨ IsUnit a.val.2) : R ⊕ {x : R // ¬ IsUnit x} ≃ PLine R := by
  let f : R ⊕ {x : R // ¬ IsUnit x} → PLine R := fun x =>
    Quotient.mk _ (x.elim firstChart (fun z => secondChart z.val))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have he : 1*b = a*1 := Quotient.exact h
        simp at he
        rw [he]
      | inr b =>
        have he : (1 : R)*1 = a*b.val := Quotient.exact h
        exact (b.property (isUnit_iff_exists_inv.mpr ⟨a,by simpa [mul_comm] using he.symm⟩)).elim
    | inr a =>
      cases b with
      | inl b =>
        have he : a.val*b = (1 : R)*1 := Quotient.exact h
        exact (a.property (isUnit_iff_exists_inv.mpr ⟨b,by simpa using he⟩)).elim
      | inr b =>
        have he : a.val*1 = 1*b.val := Quotient.exact h
        exact congrArg Sum.inr (Subtype.ext (by simpa using he))
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
      by_cases hx : IsUnit a.val.1
      · obtain ⟨u,hu'⟩ := hx
        refine ⟨Sum.inl ((↑u⁻¹ : R)*a.val.2),Quotient.sound ?_⟩
        change 1*a.val.2 = (↑u⁻¹ : R)*a.val.2*a.val.1
        rw [← hu']
        simp [mul_right_comm]
      · obtain ⟨u,hu'⟩ := (hu a).resolve_left hx
        have hnu : ¬ IsUnit ((↑u⁻¹ : R)*a.val.1) := by
          intro h
          have h' := u.isUnit.mul h
          exact hx (by simpa [← mul_assoc] using h')
        refine ⟨Sum.inr ⟨(↑u⁻¹ : R)*a.val.1,hnu⟩,Quotient.sound ?_⟩
        change (↑u⁻¹ : R)*a.val.1*a.val.2 = 1*a.val.1
        rw [← hu']
        simp [mul_right_comm]

lemma unitPowIff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ZMod (p^k)) :
    IsUnit x ↔ (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) x ≠ 0 := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
  exact not_congr (ZMod.natCast_eq_zero_iff x.val p).symm

lemma localUnit {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (a : PairP (ZMod (p^k))) :
    IsUnit a.val.1 ∨ IsUnit a.val.2 := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [unitPowIff hp hk]
  by_contra! h
  obtain ⟨u,v,h'⟩ := (mapPair (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) a).property
  change u * (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) a.val.1 +
    v * (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) a.val.2 = 1 at h'
  simp [h.1,h.2] at h'

lemma unitCard (n : ℕ) [NeZero n] : Nat.card {x : ZMod n // IsUnit x} = n.totient := by
  classical
  let e : (ZMod n)ˣ ≃ {x : ZMod n // IsUnit x} := Equiv.ofBijective (fun u => ⟨u,u.isUnit⟩) (by
    constructor
    · intro u v h
      exact Units.ext (congrArg Subtype.val h)
    · rintro ⟨x,⟨u,hu⟩⟩
      exact ⟨u,Subtype.ext hu⟩)
  let : Fintype (ZMod n)ˣ := Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

lemma lineCardPow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (PLine (ZMod (p^k))) = (p+1)*p^(k-1) := by
  classical
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := Nat.card_congr (Equiv.sumCompl (fun x : ZMod (p^k) => IsUnit x))
  rw [Nat.card_sum,unitCard,Nat.card_zmod,Nat.totient_prime_pow hp hk] at h
  rw [← Nat.card_congr (chartEquiv _ (localUnit hp hk)),Nat.card_sum,Nat.card_zmod]
  have hp' : p^k = p*p^(k-1) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, mul_comm]
  rw [hp'] at h ⊢
  have hsub : (p-1)*p^(k-1)+p^(k-1) = p*p^(k-1) := by
    nth_rw 2 [← one_mul (p^(k-1))]
    rw [← Nat.add_mul, Nat.sub_add_cancel hp.one_lt.le]
  rw [mul_comm (p^(k-1)) (p-1)] at h
  rw [Nat.add_mul,one_mul]
  omega

lemma stableZMod (n : ℕ) (hn : n ≠ 0) (a : PairP (ZMod n)) :
    ∃ t : ZMod n, IsUnit (a.val.1+t*a.val.2) := by
  revert hn a
  refine Nat.recOnPosPrimePosCoprime ?_ (by simp) ?_ ?_ n
  · intro p k hp hk _ a
    rcases localUnit hp hk a with hx | hy
    · exact ⟨0, by simpa using hx⟩
    · by_cases hx : IsUnit a.val.1
      · exact ⟨0, by simpa using hx⟩
      · refine ⟨1,?_⟩
        rw [unitPowIff hp hk,one_mul,map_add]
        have hz := not_ne_iff.mp (mt (unitPowIff hp hk a.val.1).mpr hx)
        rw [hz,zero_add]
        exact (unitPowIff hp hk _).mp hy
  · intro _ a
    exact ⟨0, by rw [Subsingleton.elim (a.val.1+0*a.val.2) 1]; exact isUnit_one⟩
  · intro x y hx hy hxy ihx ihy _ a
    let e := ZMod.chineseRemainder hxy
    obtain ⟨t,ht⟩ := ihx (by omega) (mapPair ((RingHom.fst _ _).comp e.toRingHom) a)
    obtain ⟨s,hs⟩ := ihy (by omega) (mapPair ((RingHom.snd _ _).comp e.toRingHom) a)
    refine ⟨e.symm (t,s),?_⟩
    have he : e (a.val.1 + e.symm (t,s)*a.val.2) = e a.val.1 + (t,s)*e a.val.2 := by
      rw [map_add,map_mul,e.apply_symm_apply]
    have hu : IsUnit (e (a.val.1 + e.symm (t,s)*a.val.2)) := by
      rw [he]
      exact Prod.isUnit_iff.mpr ⟨ht,hs⟩
    simpa using hu.map e.symm.toRingHom

lemma lineCardOne : Nat.card (PLine (ZMod 1)) = 1 := by
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨Quotient.mk _ (firstChart 0)⟩⟩

lemma lineCardMul (x y : ℕ) (hxy : x.Coprime y) :
    Nat.card (PLine (ZMod (x*y))) = Nat.card (PLine (ZMod x)) * Nat.card (PLine (ZMod y)) := by
  by_cases hx : x = 0
  · subst x
    have hy : y = 1 := by simpa using hxy
    subst y
    rw [zero_mul,lineCardOne,mul_one]
  by_cases hy : y = 0
  · subst y
    have hx' : x = 1 := by simpa using hxy
    subst x
    rw [mul_zero,lineCardOne,one_mul]
  rw [Nat.card_congr ((lineEquiv (ZMod.chineseRemainder hxy)).trans (lineProd _ _)), Nat.card_prod]

lemma lineCard (n : ℕ) (hn : n ≠ 0) : Nat.card (PLine (ZMod n)) =
    ∏ p ∈ n.primeFactors, (p+1)*p^(n.factorization p-1) := by
  rw [Nat.multiplicative_factorization (fun a => Nat.card (PLine (ZMod a))) lineCardMul lineCardOne hn]
  change (∏ p ∈ n.primeFactors, Nat.card (PLine (ZMod (p^(n.factorization p))))) = _
  refine Finset.prod_congr rfl (fun p hp => lineCardPow (Nat.prime_of_mem_primeFactors hp) ?_)
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hp))

def slRow (N : ℕ) (g : SL₂) : PairP (ZMod N) := by
  let C : Mat₂ := g
  have h : IsCoprime (C 0 0) (C 0 1) := by
    refine ⟨C 1 1,-(C 1 0),?_⟩
    have hg : C.det = 1 := g.property
    rw [Matrix.det_fin_two] at hg
    linear_combination hg
  exact ⟨((C 0 0 : ZMod N),(C 0 1 : ZMod N)),h.map (Int.castRingHom (ZMod N))⟩

lemma rowRel (N : ℕ) (g h : SL₂) : (QuotientGroup.rightRel (gammaUpper N)).r g h ↔
    (lineRel (ZMod N)).r (slRow N g) (slRow N h) := by
  rw [QuotientGroup.rightRel_apply]
  change (N : ℤ) ∣ ((h : Mat₂) * (↑g⁻¹ : Mat₂)) 0 1 ↔ _
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  change (N : ℤ) ∣ (h : Mat₂) 0 0 * -((g : Mat₂) 0 1) + (h : Mat₂) 0 1 * (g : Mat₂) 0 0 ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_neg]
  change _ ↔ ((g : Mat₂) 0 0 : ZMod N)*((h : Mat₂) 0 1 : ZMod N) =
    ((g : Mat₂) 0 1 : ZMod N)*((h : Mat₂) 0 0 : ZMod N)
  constructor <;> intro hh <;> linear_combination hh

noncomputable def cosetLine (N : ℕ) (hN : N ≠ 0) : RCoset N ≃ PLine (ZMod N) := by
  let f : RCoset N → PLine (ZMod N) := Quotient.map (slRow N) (fun g h => (rowRel N g h).mp)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | h g =>
      induction b using Quotient.inductionOn with
      | h h => exact fun he => Quotient.sound ((rowRel N g h).mpr (Quotient.exact he))
  · intro a
    induction a using Quotient.inductionOn with
    | h a =>
      obtain ⟨t,ht⟩ := stableZMod N hN a
      obtain ⟨u,hu⟩ := ht
      obtain ⟨T,hT⟩ := ZMod.intCast_surjective t
      obtain ⟨z,hz⟩ := ZMod.intCast_surjective ((↑u⁻¹ : ZMod N)*a.val.2)
      let g := mkSL (1-z*T) z (-T) 1 (by ring)
      refine ⟨Quotient.mk _ g,Quotient.sound ?_⟩
      change ((1-z*T : ℤ) : ZMod N)*a.val.2 = (z : ZMod N)*a.val.1
      push_cast
      rw [hz,hT]
      have hh : (↑u⁻¹ : ZMod N)*(a.val.1+t*a.val.2) = 1 := by
        rw [← hu]
        simp
      linear_combination -a.val.2*hh

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_186745.main := by
  intro m N hm hN
  rw [← Nat.card_congr (OMA.orbitEquiv (N := N) (m := m) (by omega)), Nat.card_prod,
    OMA.hParamCard, Nat.card_congr (OMA.cosetLine N (by omega)), OMA.lineCard N (by omega), mul_comm]
