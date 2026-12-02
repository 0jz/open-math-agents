import OMAStatements.S_mo_172624
open OMA.S_mo_172624
namespace OMA.Aux172624
variable {n : ℕ}
abbrev Vec (R : Type) (n : ℕ) := Fin n → R
abbrev L (X : Mat ℂ n) := Matrix.toLin' X
def dp (a b : ℂ) : D := ⟨a,b⟩
def P (a b : Vec ℂ n) : Vec D n := fun i => dp (a i) (b i)
def M (a b : Mat ℂ n) : Mat D n := fun i j => dp (a i j) (b i j)
def F (v : Vec D n) : Vec ℂ n := fun i => (v i).fst
def G (v : Vec D n) : Vec ℂ n := fun i => (v i).snd
def A (X : Mat D n) : Mat ℂ n := X.map TrivSqZeroExt.fst
def B (X : Mat D n) : Mat ℂ n := X.map TrivSqZeroExt.snd
@[local simp] lemma FP (a b : Vec ℂ n) : F (P a b) = a := rfl
@[local simp] lemma GP (a b : Vec ℂ n) : G (P a b) = b := rfl
@[local simp] lemma AM (a b : Mat ℂ n) : A (M a b) = a := rfl
@[local simp] lemma BM (a b : Mat ℂ n) : B (M a b) = b := rfl
lemma splitV (v : Vec D n) : P (F v) (G v) = v := rfl
lemma splitM (X : Mat D n) : M (A X) (B X) = X := rfl
lemma const (a : Mat ℂ n) : constantMatrix a = M a 0 := rfl
lemma liftV (v : Vec ℂ n) : (fun j => algebraMap ℂ D (v j)) = P v 0 := rfl
lemma dsnd (a b : D) : (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl
lemma dp_mul (a b c d : ℂ) : dp a b * dp c d = dp (a*c) (a*d+b*c) := by
  apply TrivSqZeroExt.ext
  · rfl
  · exact dsnd (dp a b) (dp c d)
lemma dp_sum {ι : Type} (s : Finset ι) (a b : ι → ℂ) :
    (∑ i ∈ s, dp (a i) (b i)) = dp (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  apply TrivSqZeroExt.ext
  · exact map_sum (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (fun i => dp (a i) (b i)) s
  · exact map_sum (TrivSqZeroExt.sndHom ℂ ℂ) (fun i => dp (a i) (b i)) s
@[local simp] lemma Mmul (a b c d : Mat ℂ n) : M a b * M c d = M (a*c) (a*d+b*c) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, M, dp_mul, dp_sum, Matrix.add_apply, Finset.sum_add_distrib]
@[local simp] lemma Mact (a b : Mat ℂ n) (v w : Vec ℂ n) :
    Matrix.toLin' (M a b) (P v w) = P (L a v) (L a w + L b v) := by
  funext i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, P, M, dp_mul, dp_sum,
    Pi.add_apply, Finset.sum_add_distrib]
@[local simp] lemma Mtrace (a b : Mat ℂ n) : Matrix.trace (M a b) = dp (Matrix.trace a) (Matrix.trace b) := by
  exact dp_sum Finset.univ (fun i => a i i) (fun i => b i i)
@[local simp] lemma Madd (a b c d : Mat ℂ n) : M a b + M c d = M (a+c) (b+d) := rfl
@[local simp] lemma Msub (a b c d : Mat ℂ n) : M a b - M c d = M (a-c) (b-d) := rfl
lemma epsMul (z : D) : (DualNumber.eps : D) * z = dp 0 z.fst := by
  apply TrivSqZeroExt.ext
  · change 0 * z.fst = 0
    exact zero_mul _
  · change 0 * z.snd + 1 * z.fst = z.fst
    simp
@[local simp] lemma Peps (v w : Vec ℂ n) : (DualNumber.eps : D) • P v w = P 0 v := by
  funext i
  exact epsMul (P v w i)
@[local simp] lemma Meps (a b : Mat ℂ n) : (DualNumber.eps : D) • M a b = M 0 a := by
  apply Matrix.ext
  intro i j
  exact epsMul (M a b i j)
lemma Mone : (1 : Mat D n) = M 1 0 := by
  ext i j <;> by_cases h : i = j <;> simp [M, dp, Matrix.one_apply, h]
@[local simp] lemma Aprod (X Y : Mat D n) : A (X * Y) = A X * A Y := by
  conv_lhs => rw [← splitM X, ← splitM Y]
  simp

noncomputable def liftSub (S : Submodule ℂ (Vec ℂ n)) : Submodule D (Vec D n) :=
  Submodule.span D ((fun v => P v 0) '' (S : Set (Vec ℂ n)))
lemma mem_lift (S : Submodule ℂ (Vec ℂ n)) (v w : Vec ℂ n) :
    P v w ∈ liftSub S ↔ v ∈ S ∧ w ∈ S := by
  constructor
  · change P v w ∈ Submodule.span D _ → _
    intro h
    change F (P v w) ∈ S ∧ G (P v w) ∈ S
    refine Submodule.span_induction (p := fun x _ => F x ∈ S ∧ G x ∈ S) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx, S.zero_mem⟩
    · exact ⟨S.zero_mem, S.zero_mem⟩
    · rintro x y _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨S.add_mem hx hy, S.add_mem hx' hy'⟩
    · rintro a x _ ⟨hx, hx'⟩
      have hh : G (a • x) = a.fst • G x + a.snd • F x := by
        funext i
        exact dsnd a (x i)
      exact ⟨S.smul_mem a.fst hx, hh ▸ S.add_mem (S.smul_mem a.fst hx') (S.smul_mem a.snd hx)⟩
  · rintro ⟨hv, hw⟩
    have h (x) (hx : x ∈ S) : P x 0 ∈ liftSub S := Submodule.subset_span ⟨x, hx, rfl⟩
    have hh := (liftSub S).add_mem (h v hv) ((liftSub S).smul_mem (DualNumber.eps : D) (h w hw))
    rw [Peps] at hh
    convert hh using 1
    funext i
    apply TrivSqZeroExt.ext
    · change v i = v i + 0
      simp
    · change w i = 0 + w i
      simp

noncomputable def bf {R : Type} [CommRing R] (b : Module.Basis (Fin n) R (Vec R n)) : Vec R n ≃ₗ[R] Vec R n := b.equivFun.symm
lemma bf_basis {R : Type} [CommRing R] (b : Module.Basis (Fin n) R (Vec R n)) (i : Fin n) :
    bf b ((Pi.basisFun R (Fin n)) i) = b i := by
  apply b.equivFun.injective
  simp [bf, Pi.basisFun_apply, Module.Basis.equivFun_apply]
lemma bf_inv {R : Type} [CommRing R] (b : Module.Basis (Fin n) R (Vec R n)) :
    (bf b).toLinearMap.toMatrix' * (bf b).symm.toLinearMap.toMatrix' = 1 ∧
    (bf b).symm.toLinearMap.toMatrix' * (bf b).toLinearMap.toMatrix' = 1 := by
  constructor <;> rw [← LinearMap.toMatrix'_comp] <;> simp
lemma singleP (i : Fin n) :
    (Pi.basisFun D (Fin n)) i = P ((Pi.basisFun ℂ (Fin n)) i) 0 := by
  ext j <;> by_cases h : j = i <;> simp [Pi.basisFun_apply, P, dp, h]
lemma reduce_basis (c : Module.Basis (Fin n) D (Vec D n)) :
    ∃ b : Module.Basis (Fin n) ℂ (Vec ℂ n), ∀ i, b i = F (c i) := by
  let X := (bf c).toLinearMap.toMatrix'
  let Y := (bf c).symm.toLinearMap.toMatrix'
  have h₁ : A X * A Y = 1 := by simpa [Aprod, Mone] using congrArg A (bf_inv c).1
  have h₂ : A Y * A X = 1 := by simpa [Aprod, Mone] using congrArg A (bf_inv c).2
  refine ⟨(Pi.basisFun ℂ (Fin n)).map (Matrix.toLin'OfInv h₂ h₁), fun i => ?_⟩
  change L (A X) ((Pi.basisFun ℂ (Fin n)) i) = F (c i)
  have hc : Matrix.toLin' X ((Pi.basisFun D (Fin n)) i) = c i := by
    rw [show X = (bf c).toLinearMap.toMatrix' from rfl, Matrix.toLin'_toMatrix']
    exact bf_basis c i
  rw [← hc, singleP i]
  conv_rhs => rw [← splitM X, Mact, FP]
lemma lift_basis (b : Module.Basis (Fin n) ℂ (Vec ℂ n)) :
    ∃ d : Module.Basis (Fin n) D (Vec D n), ∀ i, d i = P (b i) 0 := by
  let X := (bf b).toLinearMap.toMatrix'
  let Y := (bf b).symm.toLinearMap.toMatrix'
  have h₁ : M X 0 * M Y 0 = 1 := by rw [Mone]; simp [X, Y, (bf_inv b).1]
  have h₂ : M Y 0 * M X 0 = 1 := by rw [Mone]; simp [X, Y, (bf_inv b).2]
  refine ⟨(Pi.basisFun D (Fin n)).map (Matrix.toLin'OfInv h₂ h₁), fun i => ?_⟩
  change Matrix.toLin' (M X 0) ((Pi.basisFun D (Fin n)) i) = _
  rw [singleP, Mact]
  simpa [X] using congrArg (fun v => P v 0) (bf_basis b i)
lemma lift_flag {b : Module.Basis (Fin n) ℂ (Vec ℂ n)} {d : Module.Basis (Fin n) D (Vec D n)}
    (hd : ∀ i, d i = P (b i) 0) (k : Fin (n+1)) : liftSub (b.flag k) = d.flag k := by
  apply le_antisymm
  · change Submodule.span D _ ≤ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    let T : Vec ℂ n →ₗ[ℂ] Vec D n :=
      { toFun := fun x => P x 0
        map_add' := fun x y => by
          funext i
          apply TrivSqZeroExt.ext
          · rfl
          · change (0 : ℂ) = 0 + 0
            simp
        map_smul' := fun a x => by
          funext i
          apply TrivSqZeroExt.ext
          · rfl
          · change (0 : ℂ) = a * 0
            simp }
    have h : b.flag k ≤ ((d.flag k).restrictScalars ℂ).comap T := by
      rw [Module.Basis.flag_le_iff]
      intro i hi
      change P (b i) 0 ∈ d.flag k
      rw [← hd]
      exact d.self_mem_flag hi
    exact h hv
  · rw [Module.Basis.flag_le_iff]
    intro i hi
    rw [hd, mem_lift]
    exact ⟨b.self_mem_flag hi, (b.flag k).zero_mem⟩

noncomputable def trans (u : Mat ℂ n) : Vec D n ≃ₗ[D] Vec D n :=
  Matrix.toLin'OfInv (M := M 1 (-u)) (M' := M 1 u)
    (by rw [Mone]; simp) (by rw [Mone]; simp)
noncomputable def U (u : Mat ℂ n) (V : FlagFamily ℂ n) : FlagFamily D n :=
  fun k => (liftSub (V k)).map (Matrix.toLin' (M 1 u))
lemma act_trans (u : Mat ℂ n) (v w : Vec ℂ n) :
    Matrix.toLin' (M 1 u) (P v w) = P v (w + L u v) := by
  rw [Mact, show L (1 : Mat ℂ n) = LinearMap.id from Matrix.toLin'_one,
    LinearMap.id_apply, LinearMap.id_apply]
lemma mem_U (u : Mat ℂ n) (V : FlagFamily ℂ n) (k : Fin (n+1)) (v w : Vec ℂ n) :
    P v w ∈ U u V k ↔ v ∈ V k ∧ w - L u v ∈ V k := by
  change (∃ z ∈ liftSub (V k), Matrix.toLin' (M 1 u) z = P v w) ↔ _
  constructor
  · rintro ⟨z, hz, he⟩
    rw [← splitV z, mem_lift] at hz
    rw [← splitV z, act_trans] at he
    have hv := congrArg F he
    have hw := congrArg G he
    simp only [FP, GP] at hv hw
    rw [← hv, ← hw, add_sub_cancel_right]
    exact hz
  · rintro ⟨hv, hw⟩
    refine ⟨P v (w - L u v), (mem_lift ..).2 ⟨hv, hw⟩, ?_⟩
    rw [act_trans, sub_add_cancel]
lemma U_red (u : Mat ℂ n) (V : FlagFamily ℂ n) (k : Fin (n+1)) :
    F '' (U u V k : Set (Vec D n)) = (V k : Set (Vec ℂ n)) := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    change z ∈ U u V k at hz
    rw [← splitV z, mem_U] at hz
    exact hz.1
  · intro hv
    exact ⟨P v (L u v), (mem_U ..).2 ⟨hv, by simp⟩, rfl⟩
lemma U_basis (u : Mat ℂ n) (b : Module.Basis (Fin n) ℂ (Vec ℂ n)) :
    ∃ c : Module.Basis (Fin n) D (Vec D n), U u b.flag = c.flag ∧
      ∀ i, c i = P (b i) (L u (b i)) := by
  obtain ⟨d, hd⟩ := lift_basis b
  refine ⟨d.map (trans u), ?_, fun i => ?_⟩
  · funext k
    change (liftSub (b.flag k)).map (Matrix.toLin' (M 1 u)) = _
    rw [lift_flag hd k]
    simp only [Module.Basis.flag, Submodule.map_span, Set.image_image, Module.Basis.map_apply]
    rfl
  · change Matrix.toLin' (M 1 u) (d i) = _
    rw [hd, act_trans, zero_add]
lemma U_full (u : Mat ℂ n) (V : FlagFamily ℂ n) (h : IsFullFlag V) : IsFullFlag (U u V) := by
  obtain ⟨b, rfl⟩ := h
  obtain ⟨c, hc, _⟩ := U_basis u b
  exact ⟨c, hc⟩
lemma U_exists (W : FlagFamily D n) (V : FlagFamily ℂ n) (hw : IsFullFlag W)
    (hr : ∀ k, F '' (W k : Set (Vec D n)) = (V k : Set (Vec ℂ n))) :
    ∃ u : Mat ℂ n, U u V = W := by
  obtain ⟨c, rfl⟩ := hw
  obtain ⟨b, hb⟩ := reduce_basis c
  let u := LinearMap.toMatrix' (b.constr ℂ (fun i => G (c i)))
  obtain ⟨d, hd, hd'⟩ := U_basis u b
  have he : d = c := by
    apply DFunLike.ext d c
    intro i
    have hu : L u (b i) = G (c i) := by simp [u]
    rw [hd', hu, hb, splitV]
  subst d
  have hV : b.flag = V := by
    funext k
    apply SetLike.coe_injective
    rw [← U_red u b.flag k, hd, hr]
  exact ⟨u, hV ▸ hd⟩
lemma U_eq (u a : Mat ℂ n) (V : FlagFamily ℂ n) : U u V = U a V ↔
    ∀ k v, v ∈ V k → L u v - L a v ∈ V k := by
  constructor
  · intro h k v hv
    have hm : P v (L u v) ∈ U u V k := (mem_U ..).2 ⟨hv, by simp⟩
    rw [h, mem_U] at hm
    exact hm.2
  · intro h
    funext k
    ext z
    rw [← splitV z, mem_U, mem_U]
    constructor
    · rintro ⟨hv, hw⟩
      refine ⟨hv, ?_⟩
      convert (V k).add_mem hw (h k _ hv) using 1
      abel
    · rintro ⟨hv, hw⟩
      refine ⟨hv, ?_⟩
      convert (V k).sub_mem hw (h k _ hv) using 1
      abel

abbrev ch (u x : Mat ℂ n) := u*x - x*u
lemma trace_ch (u x : Mat ℂ n) : Matrix.trace (ch u x) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm u x, sub_self]
lemma lower (u x w : Mat ℂ n) (V : FlagFamily ℂ n) (i : Fin n) :
    M x (w + ch u x) ∈ mapsInto (U u V i.succ) (U u V i.castSucc) ↔
      x ∈ mapsInto (V i.succ) (V i.castSucc) ∧ w ∈ mapsInto (V i.succ) (V i.castSucc) := by
  have test (v z : Vec ℂ n) : Matrix.toLin' (M x (w + ch u x)) (P v (z + L u v)) =
      P (L x v) (L x z + L w v + L u (L x v)) := by
    rw [Mact]
    congr 1
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Matrix.toLin'_mul_apply]
    abel
  constructor
  · intro h
    have h' (v : Vec ℂ n) (hv : v ∈ V i.succ) : L x v ∈ V i.castSucc ∧ L w v ∈ V i.castSucc := by
      have h₁ : P v (0 + L u v) ∈ U u V i.succ := (mem_U ..).2 ⟨hv, by simp⟩
      have h₂ : Matrix.toLin' (M x (w + ch u x)) (P v (0 + L u v)) ∈ U u V i.castSucc := h _ h₁
      rw [test, mem_U] at h₂
      simpa using h₂
    exact ⟨fun v hv => (h' v hv).1, fun v hv => (h' v hv).2⟩
  · rintro ⟨hx, hw⟩
    change ∀ v ∈ U u V i.succ, Matrix.toLin' (M x (w + ch u x)) v ∈ U u V i.castSucc
    intro v hv
    rw [← splitV v, mem_U] at hv
    rw [← splitV v, ← sub_add_cancel (G v) (L u (F v)), test, mem_U, add_sub_cancel_right]
    exact ⟨hx _ hv.1, (V i.castSucc).add_mem (hx _ hv.2) (hw _ hv.1)⟩

lemma normalize (hn : 0 < n) (u : Mat ℂ n) (V : FlagFamily ℂ n) :
    ∃ a : Sl n, U u V = U (a : Mat ℂ n) V := by
  let c : ℂ := Matrix.trace u / (n : ℂ)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have ht : Matrix.trace (u - c • (1 : Mat ℂ n)) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    change Matrix.trace u - Matrix.trace u / (n : ℂ) * (n : ℂ) = 0
    rw [div_mul_cancel₀ _ hn', sub_self]
  refine ⟨⟨u - c • 1, ht⟩, (U_eq ..).2 (fun k v hv => ?_)⟩
  change L u v - L (u - c • 1) v ∈ V k
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLin'_one,
    LinearMap.id_apply, sub_sub_cancel]
  exact (V k).smul_mem c hv

lemma borel_cond (V : FlagFamily ℂ n) (u : Sl n) : u ∈ borel V ↔
    ∀ k v, v ∈ V k → L (u : Mat ℂ n) v ∈ V k := by
  change (u : Mat ℂ n) ∈ (⨅ k, mapsInto (V k) (V k)) ↔ _
  rw [Submodule.mem_iInf]
  rfl
lemma nil_cond (V : FlagFamily ℂ n) (u : Sl n) : u ∈ nilradical V ↔
    ∀ i : Fin n, (u : Mat ℂ n) ∈ mapsInto (V i.succ) (V i.castSucc) := by
  change (u : Mat ℂ n) ∈ (⨅ i : Fin n, mapsInto (V i.succ) (V i.castSucc)) ↔ _
  rw [Submodule.mem_iInf]
lemma U_quot (V : FlagFamily ℂ n) (u a : Sl n) :
    U (u : Mat ℂ n) V = U (a : Mat ℂ n) V ↔ (borel V).mkQ u = (borel V).mkQ a := by
  rw [← sub_eq_zero (a := (borel V).mkQ u), ← map_sub]
  change _ ↔ (Submodule.Quotient.mk (u - a) : FlagDirection V) = 0
  rw [Submodule.Quotient.mk_eq_zero, borel_cond, U_eq]
  simp only [show ((u-a : Sl n) : Mat ℂ n) = (u : Mat ℂ n) - (a : Mat ℂ n) from rfl,
    map_sub, LinearMap.sub_apply]

lemma point_eq (V : FlagFamily ℂ n) (x : Sl n) (s : FlagDirection V →ₗ[ℂ] Sl n)
    (p : SpringerDirection V) : dualPoint V x s p =
      (U (s p.1 : Mat ℂ n) V, M (x : Mat ℂ n) ((p.2.val : Mat ℂ n) + ch (s p.1 : Mat ℂ n) (x : Mat ℂ n))) := by
  unfold dualPoint U liftSub
  simp only [liftV, const, Meps, Mone, Madd, Msub, Mmul, add_zero, zero_add, sub_zero, zero_sub,
    one_mul, mul_one, mul_neg]
  congr 2
  unfold ch
  abel

lemma lin_iff {V : FlagFamily ℂ n} (f x : Sl n) (s : FlagDirection V →ₗ[ℂ] Sl n)
    (p : SpringerDirection V) : p ∈ LinearMap.ker (sliceLinearization f x s) ↔
      Commute (f : Mat ℂ n) ((p.2.val : Mat ℂ n) + ch (s p.1 : Mat ℂ n) (x : Mat ℂ n)) := by
  rw [LinearMap.mem_ker]
  unfold sliceLinearization
  simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.neg_apply, LieAlgebra.ad_apply]
  rw [← Subtype.coe_inj]
  let a : Mat ℂ n := s p.1
  let w : Mat ℂ n := p.2.val
  let X : Mat ℂ n := x
  let H : Mat ℂ n := f
  change H * (-(X*a-a*X)+w) - (-(X*a-a*X)+w) * H = 0 ↔ Commute H (w + ch a X)
  have he : -(X*a-a*X)+w = w + ch a X := by
    unfold ch
    abel
  rw [he, sub_eq_zero]
  rfl

lemma comm_iff (e f x y : Mat ℂ n) (hx : Commute f (x - e)) :
    Commute (constantMatrix f) (M x y - constantMatrix e) ↔ Commute f y := by
  simp only [Commute, SemiconjBy, const, Msub, Mmul, sub_zero, mul_zero, zero_mul, add_zero, zero_add]
  exact ⟨fun h => congrArg B h, fun h => by rw [hx.eq, h]⟩

lemma trace_tangent (x y : Mat ℂ n) (hx : Matrix.trace x = 0) :
    Matrix.trace (M x y) = 0 ↔ Matrix.trace y = 0 := by
  rw [Mtrace, hx]
  exact ⟨fun h => congrArg (fun z : D => z.snd) h, fun h => by rw [h]; rfl⟩

lemma solve (hn : 0 < n) (e f x : Sl n) (V : FlagFamily ℂ n)
    (hx : IsSlicePoint (e : Mat ℂ n) (f : Mat ℂ n) V (x : Mat ℂ n))
    (s : FlagDirection V →ₗ[ℂ] Sl n) (hs : Function.RightInverse s (borel V).mkQ) :
    Set.BijOn (dualPoint V x s) (LinearMap.ker (sliceLinearization f x s) : Set (SpringerDirection V))
      (sliceTangent (e : Mat ℂ n) (f : Mat ℂ n) (x : Mat ℂ n) V) := by
  obtain ⟨hfull, htrace, hlower, hcomm⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [point_eq]
    refine ⟨⟨U_full _ _ hfull, ?_, fun i => (lower ..).2 ⟨hlower i, (nil_cond V p.2.val).1 p.2.property i⟩,
      (comm_iff _ _ _ _ hcomm).2 ((lin_iff f x s p).1 hp)⟩, U_red _ _, rfl⟩
    apply (trace_tangent _ _ htrace).2
    rw [Matrix.trace_add, trace_ch, add_zero]
    exact p.2.val.property
  · intro p _ p' _ hp
    rw [point_eq, point_eq] at hp
    have hq := (U_quot V _ _).1 (congrArg Prod.fst hp)
    rw [hs p.1, hs p'.1] at hq
    have hw := congrArg (fun z : FlagFamily D n × Mat D n => B z.2) hp
    change (p.2.val : Mat ℂ n) + ch (s p.1 : Mat ℂ n) (x : Mat ℂ n) =
      (p'.2.val : Mat ℂ n) + ch (s p'.1 : Mat ℂ n) (x : Mat ℂ n) at hw
    rw [hq] at hw
    exact Prod.ext hq (Subtype.ext (Subtype.ext (add_right_cancel hw)))
  · rintro ⟨W, Y⟩ ⟨⟨hW, hYt, hYl, hYc⟩, hWr, hYr⟩
    obtain ⟨u, hu⟩ := U_exists W V hW hWr
    obtain ⟨a, ha⟩ := normalize hn u V
    let q := (borel V).mkQ a
    have hflag : U (s q : Mat ℂ n) V = W :=
      ((U_quot V (s q) a).2 (hs q)).trans (ha.symm.trans hu)
    let w := B Y - ch (s q : Mat ℂ n) (x : Mat ℂ n)
    have hA : A Y = (x : Mat ℂ n) := hYr
    have hmat : M (x : Mat ℂ n) (w + ch (s q : Mat ℂ n) (x : Mat ℂ n)) = Y := by
      dsimp only [w]
      rw [sub_add_cancel, ← hA, splitM]
    have hwtrace : Matrix.trace w = 0 := by
      have ht := (trace_tangent (x : Mat ℂ n) _ htrace).1 (hmat ▸ hYt)
      rwa [Matrix.trace_add, trace_ch, add_zero] at ht
    let wsl : Sl n := ⟨w, hwtrace⟩
    have hwl : wsl ∈ nilradical V := by
      apply (nil_cond V wsl).2
      intro i
      have hh := (lower (s q : Mat ℂ n) (x : Mat ℂ n) w V i)
      rw [hflag, hmat] at hh
      exact (hh.1 (hYl i)).2
    let p : SpringerDirection V := (q, ⟨wsl, hwl⟩)
    refine ⟨p, (lin_iff f x s p).2 ?_, ?_⟩
    · apply (comm_iff _ _ _ _ hcomm).1
      change Commute (constantMatrix (f : Mat ℂ n))
        (M (x : Mat ℂ n) (w + ch (s q : Mat ℂ n) (x : Mat ℂ n)) - constantMatrix (e : Mat ℂ n))
      rw [hmat]
      exact hYc
    · rw [point_eq]
      exact Prod.ext hflag hmat
end OMA.Aux172624

theorem OMA.solution : type_of% @OMA.S_mo_172624.main := by
  intro n hn e h f he hh V x hx s hs
  exact OMA.Aux172624.solve hn e f x V hx s hs
