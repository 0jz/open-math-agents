import OMAStatements.S_mo_402907
open OMA.S_mo_402907
namespace Dodec
abbrev V (R : Type) := Fin 3 → R
abbrev Cfg (R : Type) := Fin 20 → V R
abbrev liftP (p : Cfg ℝ) : Configuration := fun i => WithLp.toLp 2 (p i)
abbrev castP (p : Cfg ℤ) : Cfg ℝ := fun i j => p i j
def cr {R : Type} [CommRing R] (x y : V R) (i : Fin 3) := x i * y (i+1) - x (i+1) * y i
def vol {R : Type} [CommRing R] (x y z : V R) := cr x y 0 * z 2 + cr x y 1 * z 0 + cr x y 2 * z 1
def delta {R : Type} [CommRing R] (p : Cfg R) (f : Fin 12) (l : Fin 5) : V R := p (face f l) - p (face f 4)
def edge {R : Type} [CommRing R] (p : Cfg R) (f : Fin 12) (l : Fin 5) (i : Fin 3) := p (face f l) i - p (face f (l+1)) i
def topCheck {R : Type} [CommRing R] [LinearOrder R] (p : Cfg R) := p 16 0 > p 17 0 ∧ p 8 1 > p 9 1 ∧ p 12 2 > p 13 2 ∧ p 16 1 = p 17 1 ∧ p 16 2 = p 17 2 ∧ p 8 2 = p 9 2

def Good (p : Cfg ℝ) := (∀ f l, ∃ i, edge p f l i ≠ 0) ∧ (∀ f, ∃ m i, cr (delta p f 3) (delta p f m) i ≠ 0 ∧ ∀ l, vol (delta p f 3) (delta p f m) (delta p f l) = 0) ∧ topCheck p
lemma shift (x y z : V ℝ) (i : Fin 3) : vol x y z = cr x y i*z (i+2) + cr x y (i+1)*z i + cr x y (i+2)*z (i+1) := by fin_cases i <;> dsimp [vol] <;> ring
lemma fd (s : Set Point) : affineDim s = Module.finrank ℝ (vectorSpan ℝ s) := by rw [affineDim, direction_affineSpan]
lemma dm {ι : Type*} (p : ι → Point) (i j : ι) : p i - p j ∈ vectorSpan ℝ (Set.range p) := vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
lemma notfull {ι : Type*} (p : ι → Point) (L : Point →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ i, L (p i) = c) (v : Point) (hv : L v ≠ 0) : affineDim (Set.range p) ≤ 2 := by
  have hh : vectorSpan ℝ (Set.range p) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change L (p i - p j) = 0; rw [map_sub, h, h, sub_self]
  have hs : vectorSpan ℝ (Set.range p) < ⊤ := lt_top_iff_ne_top.mpr (by intro he; exact hv (hh (he ▸ Submodule.mem_top)))
  have hf := Submodule.finrank_lt_finrank_of_lt hs
  rw [fd]; have h3 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range p)) < 3 := by simpa using hf
  omega
noncomputable abbrev pr (i : Fin 3) : Point →ₗ[ℝ] ℝ := EuclideanSpace.projₗ i
lemma dimFace (p : Fin 5 → V ℝ) (m : Fin 5) (i : Fin 3) (d : Fin 5 → V ℝ) (hd : ∀ l a, d l a = p l a - p 4 a)
  (hn : cr (d 3) (d m) i ≠ 0) (h : ∀ l, vol (d 3) (d m) (d l) = 0) : affineDim (Set.range (fun l => WithLp.toLp 2 (p l))) = 2 := by
  let P := fun l => WithLp.toLp 2 (p l)
  let n := cr (d 3) (d m)
  let L := n i • pr (i+2) + n (i+1) • pr i + n (i+2) • pr (i+1)
  apply Nat.le_antisymm
  · refine notfull P L (L (P 4)) ?_ (WithLp.toLp 2 (fun a => if a = i+2 then 1 else 0)) ?_
    · intro l; have e := h l; rw [shift _ _ _ i] at e
      change n i * _ + n (i+1) * _ + n (i+2) * _ = _ at e
      change n i * p l (i+2) + n (i+1) * p l i + n (i+2) * p l (i+1) = n i * p 4 (i+2) + n (i+1) * p 4 i + n (i+2) * p 4 (i+1)
      simp only [hd] at e; linarith only [e]
    · change n i * (if i+2=i+2 then (1:ℝ) else 0) + n (i+1) * (if i=i+2 then (1:ℝ) else 0) + n (i+2) * (if i+1=i+2 then (1:ℝ) else 0) ≠ 0
      have h1 : i ≠ i+2 := by fin_cases i <;> decide
      have h2 : i+1 ≠ i+2 := by fin_cases i <;> decide
      simpa [h1,h2] using hn
  · let S := vectorSpan ℝ (Set.range P)
    let u := P 3 - P 4
    have hu : u ∈ S := dm P 3 4
    have hh : ¬ ∃ r : ℝ, r • u = P m - P 4 := by
      rintro ⟨r,hr⟩
      have g (a) : r * d 3 a = d m a := by simp only [hd]; exact congrArg (fun z : Point => z a) hr
      apply hn; rw [cr, ← g i, ← g (i+1)]; ring
    have hlt : Submodule.span ℝ {u} < S := lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) (by
      intro e; exact hh (Submodule.mem_span_singleton.mp (e ▸ dm P m 4 : P m - P 4 ∈ Submodule.span ℝ {u})))
    have hne : u ≠ 0 := by
      intro he; apply hn; have g (a) : d 3 a = 0 := by rw [hd]; exact congrArg (fun z : Point => z a) he
      simp [cr,g]
    have hf := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton hne] at hf
    rw [fd]; exact hf
lemma full (p : Cfg ℝ) (h : topCheck p) : affineDim (Set.range (liftP p)) = 3 := by
  let q : Fin 3 → Fin 20 := ![16,8,12]; let r : Fin 3 → Fin 20 := ![17,9,13]
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => p (q j) i - p (r j) i
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have hd : M.det ≠ 0 := by
    rw [Matrix.det_fin_three M]; change (p 16 0-p 17 0)*(p 8 1-p 9 1)*(p 12 2-p 13 2) - _*(p 12 1-p 13 1)*(p 8 2-p 9 2) - _*(p 16 1-p 17 1)*_ + _*_*(p 16 2-p 17 2) + _*(p 16 1-p 17 1)*_ - _*_*(p 16 2-p 17 2) ≠ 0
    simp [h4,h5,h6,sub_ne_zero.mpr (ne_of_gt h1),sub_ne_zero.mpr (ne_of_gt h2),sub_ne_zero.mpr (ne_of_gt h3)]
  let S := vectorSpan ℝ (Set.range (liftP p))
  have hh : S = ⊤ := by
    apply top_unique; intro x _
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
    obtain ⟨a,ha⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) x.ofLp
    have hrepr : x = ∑ i, a i • (liftP p (q i) - liftP p (r i)) := by
      ext j; change x.ofLp j = _; rw [← ha]; simp [Matrix.mulVec, dotProduct, M, mul_comm]
    rw [hrepr]; apply Submodule.sum_mem; intro i _; exact S.smul_mem _ (dm (liftP p) _ _)
  rw [fd, show vectorSpan ℝ (Set.range (liftP p)) = S from rfl, hh]; simp
lemma sound {p : Cfg ℝ} (h : Good p) : HasRequiredDimensions (liftP p) := by
  refine ⟨?_,?_,full p h.2.2⟩
  · intro f l e; obtain ⟨i,hi⟩ := h.1 f l; exact hi (sub_eq_zero.mpr (congrArg (fun z : Point => z i) e))
  · intro f; obtain ⟨m,i,hn,hv⟩ := h.2.1 f; exact dimFace _ m i (delta p f) (by intros; rfl) hn hv

def lin {R : Type} [CommRing R] [LinearOrder R] (x y : R) := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)
def quad {R : Type} [CommRing R] [LinearOrder R] (x y z : R) := (0 < x ∧ 0 ≤ y ∧ 0 < z) ∨ (x < 0 ∧ y ≤ 0 ∧ z < 0)
def tri {R : Type} [CommRing R] [LinearOrder R] (a b : Fin 5 → V R) (m : Fin 5) (i : Fin 3) := quad (cr (a 3) (a m) i) (cr (a 3) (b m) i + cr (b 3) (a m) i) (cr (b 3) (b m) i)
def plane {R : Type} [CommRing R] (a b : Fin 5 → V R) (m l : Fin 5) := vol (a 3) (a m) (a l) = 0 ∧ vol (b 3) (a m) (a l) + vol (a 3) (b m) (a l) + vol (a 3) (a m) (b l) = 0 ∧ vol (a 3) (b m) (b l) + vol (b 3) (a m) (b l) + vol (b 3) (b m) (a l) = 0 ∧ vol (b 3) (b m) (b l) = 0

def Check {R : Type} [CommRing R] [LinearOrder R] (p q : Cfg R) := (∀ f l, ∃ i, lin (edge p f l i) (edge q f l i)) ∧ (∀ f, ∃ m i, tri (delta p f) (delta q f) m i ∧ ∀ l, plane (delta p f) (delta q f) m l) ∧ topCheck p ∧ topCheck q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma cast_check {p q : Cfg ℤ} (h : Check p q) : Check (castP p) (castP q) := by
  simp only [Check,lin,edge,tri,quad,plane,vol,cr,delta,topCheck,Pi.sub_apply,castP] at *
  exact_mod_cast h

def mix {ι : Type} (s t : ℝ) (p q : ι → ℝ) := fun i => s*p i + t*q i
lemma crmix (s t : ℝ) (a b u v : V ℝ) (i : Fin 3) : cr (mix s t a b) (mix s t u v) i = s^2*cr a u i + s*t*(cr a v i + cr b u i) + t^2*cr b v i := by unfold cr mix; ring
lemma volmix (s t : ℝ) (a b c d e f : V ℝ) : vol (mix s t a b) (mix s t c d) (mix s t e f) = s^3*vol a c e + s^2*t*(vol b c e+vol a d e+vol a c f) + s*t^2*(vol a d f+vol b c f+vol b d e) + t^3*vol b d f := by simp only [vol,crmix,mix]; ring
lemma posmix {x z s t : ℝ} (hx : 0 < x) (hz : 0 < z) (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 0 < s ∨ 0 < t) : 0 < s*x+t*z := by rcases hh with h|h <;> positivity
lemma linmix {x z s t : ℝ} (h : lin x z) (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 0 < s ∨ 0 < t) : s*x+t*z ≠ 0 := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact (posmix a b hs ht hh).ne'
  · linarith only [posmix (neg_pos.mpr a) (neg_pos.mpr b) hs ht hh]
lemma quadmix {x y z s t : ℝ} (h : quad x y z) (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 0 < s ∨ 0 < t) : s^2*x+s*t*y+t^2*z ≠ 0 := by
  have hh' : 0 < s^2 ∨ 0 < t^2 := by rcases hh with h|h; exact Or.inl (by positivity); exact Or.inr (by positivity)
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
  · linarith only [posmix a c (sq_nonneg s) (sq_nonneg t) hh', mul_nonneg (mul_nonneg hs ht) b]
  · linarith only [posmix (neg_pos.mpr a) (neg_pos.mpr c) (sq_nonneg s) (sq_nonneg t) hh', mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs ht) b]
lemma mixgood {p q : Cfg ℝ} (h : Check p q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 0 < s ∨ 0 < t) : Good (fun i => mix s t (p i) (q i)) := by
  have hd (f l) : delta (fun i => mix s t (p i) (q i)) f l = mix s t (delta p f l) (delta q f l) := by ext j; simp [delta,mix]; ring
  obtain ⟨he,hf,hp,hq⟩ := h
  constructor
  · intro f l; obtain ⟨i,hi⟩ := he f l; refine ⟨i,?_⟩; convert linmix hi hs ht hh using 1 <;> simp [edge,mix] <;> ring
  constructor
  · intro f; obtain ⟨m,i,hi,hl⟩ := hf f; refine ⟨m,i,?_,?_⟩
    · rw [hd,hd,crmix]; exact quadmix hi hs ht hh
    · intro l; simp only [hd,volmix]; obtain ⟨a,b,c,d⟩ := hl l; rw [a,b,c,d]; ring
  · obtain ⟨a,b,c,d,e,f⟩ := hp; obtain ⟨g,j,k,l,m,n⟩ := hq
    dsimp only [topCheck,mix]; refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals first | rw [d,l] | rw [e,m] | rw [f,n] | linarith only [posmix (sub_pos.mpr a) (sub_pos.mpr g) hs ht hh] | linarith only [posmix (sub_pos.mpr b) (sub_pos.mpr j) hs ht hh] | linarith only [posmix (sub_pos.mpr c) (sub_pos.mpr k) hs ht hh]
lemma connect {p q : Cfg ℝ} (h : Check p q) : JoinedIn Good p q := by
  apply JoinedIn.ofLine (f := fun t i => mix (1-t) t (p i) (q i))
  · unfold mix; exact (by fun_prop : Continuous _).continuousOn
  · funext i j; simp [mix]
  · funext i j; simp [mix]
  · rintro _ ⟨t,ht,rfl⟩; apply mixgood h (sub_nonneg.mpr ht.2) ht.1; by_cases he : 0 < t
    · exact Or.inr he
    · exact Or.inl (by linarith)
instance (p q : Cfg ℤ) : Decidable (Check p q) := by unfold Check tri quad plane topCheck lin; infer_instance
def recCheck (p q : Cfg ℤ) : ℕ → Bool
| 0 => decide (Check p q)
| n+1 => decide (Check p q) || (recCheck p (p+q) n && recCheck (p+q) q n)
lemma recSound (n : ℕ) (p q : Cfg ℤ) (h : recCheck p q n = true) : JoinedIn Good (castP p) (castP q) := by
  induction n generalizing p q with
  | zero => exact connect (cast_check (of_decide_eq_true h))
  | succ n ih =>
    simp only [recCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h,k⟩
    · exact connect (cast_check h)
    · exact (ih p (p+q) h).trans (ih (p+q) q k)

def table (x z a u q b v n c r d e w h : ℤ) : Cfg ℤ :=
  ![![x,x,z],![-x,x,z],![x,-x,z],![-x,-x,z],![x,x,-z],![-x,x,-z],![x,-x,-z],![-x,-x,-z],
    ![0,a,u],![0,-a,u],![q,b,-v+n],![-q,-b,-v-n],![c+r,0,d],![c-r,0,-d],![-c+r,0,d],![-c-r,0,-d],
    ![e,w,h],![-e,w,h],![e,-w,h],![-e,-w,h]]
def row (j : Fin 13) : Cfg ℤ := ![
  table 4 4 3 6 0 3 6 0 6 0 3 3 6 0,
  table 0 4 3 6 0 3 6 0 0 0 3 3 (-6) 0,
  table 0 4 3 6 3 0 4 0 0 0 3 3 (-6) 0,
  table 0 4 3 6 3 0 4 0 0 0 3 3 0 4,
  table 0 4 3 4 3 0 4 0 0 0 3 3 0 4,
  table 0 3 3 3 0 0 3 3 0 1 3 3 0 3,
  table 0 2 3 2 (-3) 0 2 0 0 0 3 3 0 2,
  table 0 2 3 3 (-3) 0 2 0 0 0 3 3 0 2,
  table 0 2 3 3 (-3) 0 2 0 0 0 3 3 (-6) 0,
  table 0 2 3 3 0 3 3 0 0 0 3 3 (-6) 0,
  table 0 0 3 0 0 3 0 0 0 0 3 3 (-6) 0,
  table 0 0 3 0 0 3 0 0 0 0 3 3 0 0,
  table 0 0 1 0 0 1 0 0 0 0 1 1 0 0] j
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma cert : ∀ i : Fin 12, recCheck (row i.castSucc) (row i.succ) 3 = true := by intro i; fin_cases i <;> decide
lemma middle : JoinedIn Good (castP (row 0)) (castP (row 12)) := by
  have h (i : Fin 12) := recSound 3 _ _ (cert i)
  exact (h 0).trans ((h 1).trans ((h 2).trans ((h 3).trans ((h 4).trans ((h 5).trans ((h 6).trans ((h 7).trans ((h 8).trans ((h 9).trans ((h 10).trans (h 11)))))))))))

def sym {R : Type} [CommRing R] (c a b : R) : Cfg R :=
  ![![c,c,c],![-c,c,c],![c,-c,c],![-c,-c,c],![c,c,-c],![-c,c,-c],![c,-c,-c],![-c,-c,-c],![0,a,b],![0,-a,b],![0,a,-b],![0,-a,-b],![b,0,a],![b,0,-a],![-b,0,a],![-b,0,-a],![a,b,0],![-a,b,0],![a,-b,0],![-a,-b,0]]
def base (c a b : ℝ) : Fin 5 → V ℝ := ![![c,c,c],![0,a,b],![-c,c,c],![-a,b,0],![a,b,0]]
def rot : Fin 12 → Fin 3 := ![0,0,0,0,1,1,1,1,2,2,2,2]
def sy : Fin 12 → Bool := ![false,true,false,true,false,true,false,true,false,true,false,true]
def sz : Fin 12 → Bool := ![false,false,true,true,false,false,true,true,false,false,true,true]
def flip (f : Fin 12) (i : Fin 3) := ![false,sy f,sz f] i
lemma faceShape (c a b : ℝ) (f : Fin 12) (l : Fin 5) (i : Fin 3) : sym c a b (face f l) (rot f+i) = (if flip f i then -base c a b l i else base c a b l i) := by
  fin_cases f <;> fin_cases l <;> fin_cases i <;> first | rfl | exact (neg_zero.symm)
def RowGood (p : Fin 5 → V ℝ) := (∀ l, ∃ i, p l i - p (l+1) i ≠ 0) ∧ ∃ (m : Fin 5) (i : Fin 3), let d := fun l => p l - p 4; cr (d 3) (d m) i ≠ 0 ∧ ∀ l, vol (d 3) (d m) (d l) = 0
lemma rowMap {p q : Fin 5 → V ℝ} (k : Fin 3) (s : V ℝ) (hs : ∀ i, s i ≠ 0) (h : ∀ l i, q l (k+i) = s i * p l i) (hp : RowGood p) : RowGood q := by
  obtain ⟨he,m,i,hh,hv⟩ := hp
  let a := fun l => q l - q 4; let b := fun l => p l - p 4
  have hd l j : a l (k+j) = s j * b l j := by simp [a,b,h,mul_sub]
  have hc l j : cr (a 3) (a l) (k+j) = s j*s (j+1)* cr (b 3) (b l) j := by simp only [cr,add_assoc,hd]; ring
  constructor
  · intro l; obtain ⟨j,hj⟩ := he l; use k+j; rw [h,h,← mul_sub]; exact mul_ne_zero (hs j) hj
  · refine ⟨m,k+i,?_,?_⟩
    · change cr (a 3) (a m) (k+i) ≠ 0; rw [hc]; exact mul_ne_zero (mul_ne_zero (hs _) (hs _)) hh
    · intro l; change vol (a 3) (a m) (a l) = 0
      have hc0 : cr (a 3) (a m) k = s 0*s 1*cr (b 3) (b m) 0 := by simpa using hc m 0
      rw [shift _ _ _ k, hc0, hc, hc,hd,hd,show a l k = s 0*b l 0 by simpa using hd l 0]
      have hl := hv l; change vol (b 3) (b m) (b l) = 0 at hl
      unfold vol at hl; change s 0*s 1*_*(s 2*_) + s 1*s 2*_*(s 0*_) + s 2*s 0*_*(s 1*_) = 0
      linear_combination s 0*s 1*s 2*hl
lemma basevol (c a b : ℝ) (m l : Fin 5) : let p := base c a b; let d := fun j => p j - p 4; vol (d 3) (d m) (d l) = (-a-a)*((p m 1 - b)*p l 2-p m 2*(p l 1-b)) := by
  let p := base c a b
  change ((-a-a)*(p m 1-b)-(b-b)*(p m 0-a))*(p l 2-0)+((b-b)*(p m 2-0)-(0-0)*(p m 1-b))*(p l 0-a)+((0-0)*(p m 0-a)-(-a-a)*(p m 2-0))*(p l 1-b) = (-a-a)*((p m 1-b)*p l 2-p m 2*(p l 1-b)); ring
lemma baseGood (c a b : ℝ) (ha : 0 < a) (h : b*b-2*b*c+a*c=0) : RowGood (base c a b) := by
  have hg : c = 0 → b = 0 := by intro e; rw [e] at h; nlinarith
  constructor
  · intro l; by_cases hc : c=0
    · have hb := hg hc; subst c; subst b
      fin_cases l
      · exact ⟨1,by change 0-a ≠ 0; linarith⟩
      · exact ⟨1,by change a-0 ≠ 0; linarith⟩
      · exact ⟨0,by change -0- -a ≠ 0; linarith⟩
      · exact ⟨0,by change -a-a ≠ 0; linarith⟩
      · exact ⟨0,by change a-0 ≠ 0; linarith⟩
    · fin_cases l
      · exact ⟨0,by change c-0 ≠ 0; simpa⟩
      · exact ⟨0,by change 0- -c ≠ 0; simpa⟩
      · exact ⟨2,by change c-0 ≠ 0; simpa⟩
      · exact ⟨0,by change -a-a ≠ 0; linarith⟩
      · exact ⟨2,by change 0-c ≠ 0; simpa⟩
  · by_cases hc : c=0
    · have hb := hg hc; subst c; subst b
      refine ⟨1,0,?_,?_⟩
      · change (-a-a)*(a-0)-(0-0)*(0-a) ≠ 0; nlinarith [sq_pos_of_pos ha]
      · intro l; rw [basevol]; have hz : base 0 a 0 l 2=0 := by fin_cases l <;> rfl
        rw [hz]; change _ * (_*0-0*_) = 0; ring
    · refine ⟨0,2,?_,?_⟩
      · change (0-0)*(c-a)-(-a-a)*(c-0) ≠ 0; convert mul_ne_zero (show 2*a ≠ 0 by positivity) hc using 1 <;> ring
      · intro l; rw [basevol]; change (-a-a)*((c-b)*base c a b l 2-c*(base c a b l 1-b))=0
        apply mul_eq_zero_of_right
        fin_cases l
        · change (c-b)*c-c*(c-b)=0; ring
        · change (c-b)*b-c*(a-b)=0; linarith
        · change (c-b)*c-c*(c-b)=0; ring
        · change (c-b)*0-c*(b-b)=0; ring
        · change (c-b)*0-c*(b-b)=0; ring
lemma symGood (c a b : ℝ) (ha : 0<a) (h : b*b-2*b*c+a*c=0) : Good (sym c a b) := by
  have hh (f) : RowGood (fun l => sym c a b (face f l)) := by
    apply rowMap (rot f) (fun i => if flip f i then -1 else 1) _ _ (baseGood c a b ha h)
    · intro i; split <;> norm_num
    · intro l i; rw [faceShape]; split <;> simp
  exact ⟨fun f => (hh f).1, fun f => (hh f).2,by change a > -a ∧ a > -a ∧ a > -a ∧ _; exact ⟨by linarith,by linarith,by linarith,rfl,rfl,rfl⟩⟩
lemma castSym (c a b : ℤ) : castP (sym c a b) = sym (c:ℝ) (a:ℝ) (b:ℝ) := by funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact Int.cast_neg _ | exact Int.cast_zero
lemma symCont {c a b : ℝ → ℝ} (hc : Continuous c) (ha : Continuous a) (hb : Continuous b) : Continuous (fun t => sym (c t) (a t) (b t)) := by apply continuous_pi; intro i; apply continuous_pi; intro j; fin_cases i <;> fin_cases j <;> first | exact hc | exact ha | exact hb | exact hc.neg | exact ha.neg | exact hb.neg | exact continuous_const

def rev : Fin 20 → Fin 20 := ![7,6,5,4,3,2,1,0,11,10,9,8,15,14,13,12,19,18,17,16]
def perm : Equiv.Perm (Fin 20) := ⟨rev,rev,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
lemma pres : PreservesIncidence perm := by unfold PreservesIncidence; decide
lemma endEq (b : ℝ) : liftP (sym (-1) (-(b-1)) (-b)) = fun i => vertices b (perm i) := by
  funext i; ext j; fin_cases i <;> fin_cases j <;> first | rfl | exact neg_neg _
lemma arcs :
  JoinedIn Good (sym 1 ((1+Real.sqrt 5)/2-1) ((1+Real.sqrt 5)/2)) (sym 4 3 6) ∧
  JoinedIn Good (sym 0 1 0) (sym (-1) (-((1-Real.sqrt 5)/2-1)) (-((1-Real.sqrt 5)/2))) := by
  let x := (1+Real.sqrt 5)/2
  let y := (1-Real.sqrt 5)/2
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h1 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h2 : Real.sqrt 5 < 5/2 := by nlinarith [Real.sqrt_nonneg 5]
  constructor
  · let b := fun t : ℝ => (1-t)*x+t*(3/2)
    let c := fun t : ℝ => 1+3*t
    apply JoinedIn.ofLine (f := fun t => sym (c t) (c t*(b t*(2-b t))) (c t*b t))
    · exact (symCont (by dsimp [c]; fun_prop) (by dsimp [c,b]; fun_prop) (by dsimp [c,b]; fun_prop)).continuousOn
    · congr 1 <;> dsimp [b,c,x] <;> nlinarith
    · norm_num [b,c]
    · rintro _ ⟨t,ht,rfl⟩; have ht0 := ht.1; have ht1 := ht.2
      have hb1 : 0 < b t := by
        dsimp [b]; nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ x-1 by dsimp [x];linarith)]
      have hb2 : 0 < 2-b t := by
        dsimp [b]; nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 7/4-x by dsimp [x];linarith)]
      apply symGood
      · have hc : 0<c t := by dsimp [c]; linarith
        positivity
      · ring
  · let k := fun t : ℝ => 1-t*y
    apply JoinedIn.ofLine (f := fun t => sym (-(t*t)) ((k t-t)*(k t+t)) (t*(k t-t)))
    · exact (symCont (by fun_prop) (by dsimp [k]; fun_prop) (by dsimp [k]; fun_prop)).continuousOn
    · norm_num [k]
    · congr 1 <;> (try dsimp [k,y]) <;> nlinarith
    · rintro _ ⟨t,ht,rfl⟩; have ht0 := ht.1; have ht1 := ht.2
      have h₁ : 0<k t-t := by dsimp [k]; nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 (show y+1/2 ≤ 0 by dsimp [y];linarith)]
      have h₂ : 0<k t+t := by dsimp [k]; nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 (show y ≤ 0 by dsimp [y];linarith)]
      apply symGood
      · positivity
      · ring
end Dodec

open Dodec in
theorem OMA.solution : type_of% @OMA.S_mo_402907.main := by
  refine ⟨perm,pres,?_⟩
  have h := middle
  rw [show row 0 = sym 4 3 6 by decide, show row 12 = sym 0 1 0 by decide,castSym,castSym] at h
  norm_num only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] at h
  obtain ⟨γ,hγ⟩ := (arcs.1.trans h).trans arcs.2
  rw [← endEq]
  have hc : Continuous liftP := continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_apply i)
  exact ⟨γ.map hc, fun t => sound (hγ t)⟩