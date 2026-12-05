import OMAStatements.S_mo_181336

open OMA.S_mo_181336 Finset

namespace ZZ181

noncomputable def av {X : Type} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X
lemma av_congr {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)
@[simp] lemma av_const {X : Type} [Fintype X] [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold av
  simp [h]
lemma av_add {X : Type} [Fintype X] (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp [av, Finset.sum_add_distrib, add_div]
lemma av_sub {X : Type} [Fintype X] (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp [av, Finset.sum_sub_distrib, sub_div]
lemma av_mul {X : Type} [Fintype X] (c : ℝ) (f : X → ℝ) : av (fun x => c * f x) = c * av f := by
  rw [av, av, ← Finset.mul_sum, mul_div_assoc]
lemma av_mul_right {X : Type} [Fintype X] (c : ℝ) (f : X → ℝ) : av (fun x => f x * c) = av f * c := by
  simpa only [mul_comm] using av_mul c f
lemma av_mono {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
lemma av_nonneg {X : Type} [Fintype X] {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)
lemma av_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    av f = av (fun x => av (fun y => f (x,y))) := by
  simp only [av, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.sum_div]
  rw [mul_comm (Fintype.card X : ℝ), div_div]
lemma av_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    av (fun x => f (e x)) = av f := by
  unfold av
  rw [Fintype.card_congr e, Equiv.sum_comp e f]
lemma av_swap {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    av (fun x => av (fun y => f x y)) = av (fun y => av (fun x => f x y)) := by
  simpa only [av_prod, Equiv.prodComm_apply, Prod.swap_prod_mk] using av_equiv (Equiv.prodComm X Y) (fun t => f t.2 t.1)

noncomputable def ip {X : Type} [Fintype X] (f g : X → ℝ) : ℝ := av (fun x => f x * g x)
noncomputable def mass {X : Type} [Fintype X] (f : X → ℝ) : ℝ := av (fun x => f x ^ 2)
lemma mass_nonneg {X : Type} [Fintype X] (f : X → ℝ) : 0 ≤ mass f :=
  av_nonneg fun x => sq_nonneg (f x)
lemma ip_le {X : Type} [Fintype X] (f g : X → ℝ) (c : ℝ) (hc : 0 < c) :
    2 * ip f g ≤ c * mass f + c⁻¹ * mass g := by
  have h := av_mono (f := fun x => 2 * (f x * g x))
    (g := fun x => c * f x ^ 2 + c⁻¹ * g x ^ 2) (fun x => by
      calc
        _ ≤ 2 * (f x * g x) + (c * f x - g x)^2 / c := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hc.le)
        _ = _ := by field_simp [hc.ne']; ring)
  simpa only [av_add, av_mul, ip, mass] using h

noncomputable def energy {X P : Type} [Fintype X] [Fintype P] (r : PortMap X P)
    (f g : X → ℝ) : ℝ := av (fun x : X × P => f x.1 * g (r x).1)
lemma en_symm {X P : Type} [Fintype X] [Fintype P] {r : PortMap X P}
    (hr : Function.Involutive r) (f g : X → ℝ) : energy r f g = energy r g f := by
  rw [energy, energy, ← av_equiv hr.toPerm]
  apply av_congr
  intro x
  change f (r x).1 * g (r (r x)).1 = g x.1 * f (r x).1
  rw [hr x, mul_comm]
lemma en_le {X P : Type} [Fintype X] [Fintype P] [Nonempty P] {r : PortMap X P}
    (hr : Function.Involutive r) (f : X → ℝ) : energy r f f ≤ mass f := by
  have h := ip_le (fun x : X × P => f x.1) (fun x => f (r x).1) 1 (by norm_num)
  have he : mass (fun x : X × P => f (r x).1) = mass (fun x : X × P => f x.1) :=
    av_equiv hr.toPerm (fun x => f x.1 ^ 2)
  have hm : mass (fun x : X × P => f x.1) = mass f := by simp [mass, av_prod]
  rw [he, hm] at h
  change 2 * energy r f f ≤ 1 * mass f + (1 : ℝ)⁻¹ * mass f at h
  norm_num at h
  linarith
lemma en_add_r {X P : Type} [Fintype X] [Fintype P] (r : PortMap X P) (f g h : X → ℝ) :
    energy r f (fun x => g x + h x) = energy r f g + energy r f h := by
  simp only [energy, mul_add, av_add]
lemma en_expand {X P : Type} [Fintype X] [Fintype P] {r : PortMap X P}
    (hr : Function.Involutive r) (g h : X → ℝ) :
    energy r (fun x => g x + h x) (fun x => g x + h x) = energy r g g + 2 * energy r h g + energy r h h := by
  have he : energy r (fun x => g x + h x) (fun x => g x + h x) =
      (energy r g g + energy r h g) + (energy r g h + energy r h h) := by
    simp only [energy, add_mul, mul_add, av_add]
  rw [he, en_symm hr g h]
  ring

lemma zig_inv {X W P : Type} {r : PortMap X W} {s : PortMap W P}
    (hr : Function.Involutive r) (hs : Function.Involutive s) : Function.Involutive (zigZag r s) := by
  rintro ⟨⟨v,w⟩,p,q⟩
  simp only [zigZag, Prod.eta, show ∀ z, s (s z) = z from hs, show ∀ z, r (r z) = z from hr]
noncomputable def cloud {X W P : Type} [Fintype P] (s : PortMap W P)
    (f : X × W → ℝ) (x : X × W) : ℝ := av (fun p => f (x.1,(s (x.2,p)).1))
lemma en_zig {X W P : Type} [Fintype X] [Fintype W] [Fintype P]
    (r : PortMap X W) {s : PortMap W P} (hs : Function.Involutive s) (f g : X × W → ℝ) :
    energy (zigZag r s) f g = ip (cloud s f) (fun x => cloud s g (r x)) := by
  calc
    energy (zigZag r s) f g = av (fun x : X × (W × P) =>
      f (x.1,x.2.1) * cloud s g (r (x.1,(s x.2).1))) := by
      simp only [energy, av_prod, zigZag, cloud, av_mul]
    _ = av (fun x : X × (W × P) => f (x.1,(s x.2).1) * cloud s g (r (x.1,x.2.1))) := by
      rw [← av_equiv ((Equiv.refl X).prodCongr hs.toPerm)]
      apply av_congr
      intro x
      change f (x.1,(s x.2).1) * cloud s g (r (x.1,(s (s x.2)).1)) = _
      rw [hs x.2]
    _ = _ := by simp only [ip, av_prod, cloud, av_mul_right]

def lift {X Y : Type} (f : X → ℝ) : X × Y → ℝ := fun x => f x.1
noncomputable def fiber {X Y : Type} [Fintype Y] (f : X × Y → ℝ) (x : X) : ℝ := av (fun y => f (x,y))
noncomputable def high {X Y : Type} [Fintype Y] (f : X × Y → ℝ) (x : X × Y) : ℝ := f x - fiber f x.1
lemma decomp {X Y : Type} [Fintype Y] (f : X × Y → ℝ) :
    f = fun x => lift (fiber f) x + high f x := by
  funext x
  simp only [lift, high]
  ring
lemma high_zero {X Y : Type} [Fintype Y] [Nonempty Y] (f : X × Y → ℝ) (x : X) : fiber (high f) x = 0 := by
  simp [fiber, high, av_sub]
lemma mass_outer {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (f : X → ℝ) : mass (lift (Y := Y) f) = mass f := by
  simp [mass, lift, av_prod]
lemma mass_decomp {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (f : X × Y → ℝ) :
    mass f = mass (fiber f) + mass (high f) := by
  have hf : (fun x => f x ^ 2) = (fun x => (fiber f x.1)^2 + (high f x)^2 + 2*(high f x * fiber f x.1)) := by
    funext x
    simp only [high]
    ring
  have hh : av (fun x => high f x * fiber f x.1) = 0 := by
    rw [av_prod]
    simp only [av_mul_right]
    change av (fun x => fiber (high f) x * fiber f x) = 0
    simp [high_zero, av]
  simp only [mass, hf, av_add, av_mul, hh, mul_zero, add_zero]
  rw [av_prod (fun x : X × Y => (fiber f x.1)^2)]
  simp only [av_const]
lemma cloud_lift {X W P : Type} [Fintype P] [Nonempty P] (s : PortMap W P) (f : X → ℝ) :
    cloud s (lift f) = lift f := by
  funext x
  simp [cloud, lift]
lemma en_lift {X W P : Type} [Fintype X] [Fintype W] [Fintype P] [Nonempty P]
    (r : PortMap X W) {s : PortMap W P} (hs : Function.Involutive s) (f : X → ℝ) :
    energy (zigZag r s) (lift f) (lift f) = energy r f f := by
  rw [en_zig r hs, cloud_lift]
  rfl

section
variable {X P : Type} [Fintype X] [Fintype P] (r : PortMap X P)
lemma row (f : X → ℝ) (x : X) :
    (normalizedAdjacency r).mulVec f x = av (fun p => f (r (x,p)).1) := by
  classical
  simp only [Matrix.mulVec, dotProduct, normalizedAdjacency, Matrix.of_apply, av, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (r (x,p)).1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
lemma ray [Nonempty X] (f : X → ℝ) : dotProduct f ((normalizedAdjacency r).mulVec f) = Fintype.card X * energy r f f := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [dotProduct, row, energy, av_prod, av_mul]
  unfold av
  rw [mul_div_cancel₀ _ hc]
lemma mass_eq (f : X → ℝ) : mass f = dotProduct f f / Fintype.card X := by
  simp [mass, av, dotProduct, pow_two]
lemma find_mean_zero (hc : 2 ≤ Fintype.card X) : ∃ f : X → ℝ, ∑ x, f x = 0 ∧ f ≠ 0 := by
  classical
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card X by omega) |>.exists_pair_ne
  let f : X → ℝ := fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0)
  refine ⟨f, ?_, ?_⟩
  · simp [f, Finset.sum_sub_distrib]
  · intro he
    have hh := congrFun he a
    simp [f, hab] at hh
lemma rescale (f : X → ℝ) (hf : f ≠ 0) (h0 : ∑ x, f x = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ (∑ x, k * f x) = 0 ∧ dotProduct (fun x => k * f x) (fun x => k * f x) = 1 := by
  classical
  have hpos : 0 < dotProduct f f := by
    obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
      by_contra! hh
      exact hf (funext hh)
    unfold dotProduct
    exact Finset.sum_pos' (fun x _ => mul_self_nonneg _) ⟨a, mem_univ a, mul_self_pos.mpr ha⟩
  let k := (Real.sqrt (dotProduct f f))⁻¹
  have hs : Real.sqrt (dotProduct f f) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  refine ⟨k, inv_ne_zero hs, by rw [← mul_sum, h0, mul_zero], ?_⟩
  calc
    _ = k ^ 2 * dotProduct f f := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = 1 := by dsimp only [k]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
noncomputable def scores : Set ℝ := {a | ∃ f : X → ℝ, ∑ x, f x = 0 ∧ dotProduct f f = 1 ∧
  a = dotProduct f ((normalizedAdjacency r).mulVec f)}
lemma scores_nonempty (hc : 2 ≤ Fintype.card X) : (scores r).Nonempty := by
  obtain ⟨f,h0,hf⟩ := find_mean_zero hc
  obtain ⟨k,_,h0',h1⟩ := rescale f hf h0
  exact ⟨_, fun x => k * f x, h0', h1, rfl⟩
lemma energy_scale (f : X → ℝ) (k : ℝ) :
    energy r (fun x => k * f x) (fun x => k * f x) = k ^ 2 * energy r f f := by
  unfold energy
  rw [← av_mul]
  exact av_congr fun x => by ring
lemma mass_scale (f : X → ℝ) (k : ℝ) : mass (fun x => k * f x) = k ^ 2 * mass f := by
  simp only [mass, mul_pow, av_mul]
lemma spec_iff [Nonempty X] (c : ℝ) (hc : 2 ≤ Fintype.card X)
    (hb : ∀ f, energy r f f ≤ mass f) :
    secondEigenvalue r ≤ c ↔ ∀ f, av f = 0 → energy r f f ≤ c * mass f := by
  have hn : (scores r).Nonempty := scores_nonempty r hc
  have hcard : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hunit (f : X → ℝ) (hf : dotProduct f f = 1) : (Fintype.card X : ℝ) * mass f = 1 := by
    rw [mass_eq, hf, mul_div_cancel₀ _ hcard.ne']
  have hu : BddAbove (scores r) := by
    refine ⟨1, ?_⟩
    rintro a ⟨f,_,hf,rfl⟩
    rw [ray]
    exact (mul_le_mul_of_nonneg_left (hb f) hcard.le).trans (hunit f hf).le
  change sSup (scores r) ≤ c ↔ _
  constructor
  · intro h f hf
    have hf0 : ∑ x, f x = 0 := (div_eq_zero_iff.mp hf).resolve_right hcard.ne'
    by_cases hz : f = 0
    · simp [hz, energy, mass, av]
    obtain ⟨k,hk,hk0,hk1⟩ := rescale f hz hf0
    let g : X → ℝ := fun x => k * f x
    have hi : dotProduct g ((normalizedAdjacency r).mulVec g) ≤ c :=
      (le_csSup hu ⟨g,hk0,hk1,rfl⟩).trans h
    rw [ray, ← mul_one c, ← hunit g hk1, mul_left_comm c,
      mul_le_mul_iff_right₀ hcard] at hi
    change energy r (fun x => k * f x) (fun x => k * f x) ≤ c * mass (fun x => k * f x) at hi
    rw [energy_scale, mass_scale, mul_left_comm c, mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hk)] at hi
    exact hi
  · intro h
    apply csSup_le hn
    rintro a ⟨f,hf0,hf1,rfl⟩
    rw [ray]
    calc
      _ ≤ Fintype.card X * (c * mass f) := mul_le_mul_of_nonneg_left (h f (by simp [av,hf0])) hcard.le
      _ = c := by rw [mul_left_comm, hunit f hf1, mul_one]
end

abbrev K := ZMod 11
abbrev W := Fin 11 × Fin 11
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
def bval (x y z : K) : K := x*z-y
def aff (a b z : K) : K := z*b+a

def gadget : PortMap W (Fin 11) := fun ((x,y),z) => ((z,bval x y z),x)
lemma gadget_inv : Function.Involutive gadget := by
  rintro ⟨⟨x,y⟩,z⟩
  change ((x,bval z (bval x y z) x),z) = ((x,y),z)
  have hh (a b c : K) : bval c (bval a b c) a = b := by simp [bval, mul_comm c a]
  exact congrArg (fun t : Fin 11 => ((x,t),z)) (hh x y z)
noncomputable def T (f : W → ℝ) (w : W) : ℝ := av (fun p => f (gadget (w,p)).1)
lemma avg_affine (f : Fin 11 → ℝ) (a b : K) (hb : b ≠ 0) :
    av (fun z : Fin 11 => f (aff a b z)) = av f := by
  let e : K ≃ K := {
    toFun := aff a b
    invFun := fun z => (z-a)/b
    left_inv := fun z => by simp [aff, mul_div_cancel_right₀ _ hb]
    right_inv := fun z => by simp [aff, div_mul_cancel₀ _ hb] }
  exact av_equiv (show Fin 11 ≃ Fin 11 from e) f
lemma T_sq (f : W → ℝ) (h : av f = 0) (x y : Fin 11) :
    T (T f) (x,y) = (f (x,y) - av (fun b => f (x,b))) / 11 := by
  classical
  change av (fun z : Fin 11 => av (fun w : Fin 11 => f (w,bval z (bval x y z) w))) = _
  rw [av_swap]
  calc
    _ = av (fun w : Fin 11 => av (fun b => f (w,b)) + if w = x then f (x,y) - av (fun b => f (x,b)) else 0) := by
      apply av_congr
      intro w
      by_cases hw : w = x
      · subst w
        simp only [if_true, add_sub_cancel]
        have he (a b z : K) : bval z (bval a b z) a = b := by unfold bval; ring
        calc
          _ = av (fun _ : Fin 11 => f (x,y)) := av_congr fun z => congrArg (fun b : Fin 11 => f (x,b)) (he x y z)
          _ = _ := av_const _
      · have he (a b z w : K) : bval z (bval a b z) w = aff b (w-a) z := by unfold bval aff; ring
        have hne : (show K from w) ≠ x := hw
        have hv := avg_affine (fun b => f (w,b)) y ((show K from w)-(show K from x)) (sub_ne_zero.mpr hne)
        rw [if_neg hw, add_zero, ← hv]
        exact av_congr fun z => congrArg (fun b => f (w,b)) (he x y z w)
    _ = _ := by
      rw [av_add, ← av_prod f, h, zero_add, av]
      simp
lemma en_T (f g : W → ℝ) : energy gadget f g = ip f (T g) := by
  simp only [energy, av_prod, av_mul, ip, T]
lemma T_ip (f g : W → ℝ) : ip (T f) g = ip f (T g) := by
  calc
    _ = ip g (T f) := av_congr fun x => mul_comm _ _
    _ = energy gadget g f := (en_T g f).symm
    _ = _ := (en_symm gadget_inv g f).trans (en_T f g)
lemma T_mass (f : W → ℝ) (hf : av f = 0) : mass (T f) ≤ mass f / 11 := by
  have hv (x : Fin 11) : av (fun y => f (x,y) * T (T f) (x,y)) =
      (av (fun y => f (x,y)^2) - (fiber f x)^2) / 11 := by
    calc
      _ = av (fun y => (f (x,y)^2 - f (x,y)*fiber f x) * (11:ℝ)⁻¹) := by
        apply av_congr
        intro y
        rw [T_sq f hf]
        change f (x,y) * ((f (x,y) - fiber f x) / 11) = _
        ring
      _ = _ := by
        rw [av_mul_right, av_sub, av_mul_right]
        change (_ - fiber f x * fiber f x) * _ = _
        ring
  calc
    mass (T f) = ip (T f) (T f) := by simp only [mass, ip, pow_two]
    _ = ip f (T (T f)) := T_ip _ _
    _ = (mass f - mass (fiber f)) / 11 := by
      unfold ip
      rw [av_prod]
      simp only [hv]
      rw [show mass f = av (fun x : Fin 11 => av (fun y => f (x,y)^2)) from av_prod _]
      unfold mass
      simp only [div_eq_mul_inv, av_mul_right, av_sub]
    _ ≤ mass f / 11 := div_le_div_of_nonneg_right (sub_le_self _ (mass_nonneg _)) (by norm_num)
lemma cloud_mass {X : Type} [Fintype X] (h : X × W → ℝ) (hh : ∀ x, fiber h x = 0) :
    mass (cloud gadget h) ≤ (1/9 : ℝ) * mass h := by
  have ht (x : X) := T_mass (fun w => h (x,w)) (hh x)
  calc
    mass (cloud gadget h) ≤ mass h / 11 := by
      change av (fun x => (cloud gadget h x)^2) ≤ av (fun x => (h x)^2) / 11
      rw [av_prod (fun x => (cloud gadget h x)^2), av_prod (fun x => (h x)^2)]
      rw [div_eq_mul_inv, ← av_mul_right]
      exact av_mono fun x => by simpa only [div_eq_mul_inv, mass, cloud, T] using ht x
    _ ≤ _ := by linarith [mass_nonneg h]
lemma diag {X : Type} [Fintype X] {r : PortMap X W} (hr : Function.Involutive r)
    (h : X × W → ℝ) (hh : ∀ x, fiber h x = 0) : energy (zigZag r gadget) h h ≤ (1/9 : ℝ)*mass h := by
  rw [en_zig r gadget_inv]
  have h1 := ip_le (cloud gadget h) (fun x => cloud gadget h (r x)) 1 (by norm_num)
  have he : mass (fun x => cloud gadget h (r x)) = mass (cloud gadget h) :=
    av_equiv hr.toPerm (fun x => cloud gadget h x ^ 2)
  rw [he] at h1
  norm_num at h1
  linarith [cloud_mass h hh]
lemma cross {X : Type} [Fintype X] {r : PortMap X W} (hr : Function.Involutive r)
    (h : X × W → ℝ) (hh : ∀ x, fiber h x = 0) (g : X → ℝ) :
    2 * energy (zigZag r gadget) h (lift g) ≤ (1/3 : ℝ)*mass h + (1/3 : ℝ)*mass g := by
  rw [en_zig r gadget_inv, cloud_lift]
  have h1 := ip_le (cloud gadget h) (fun x => lift g (r x)) 3 (by norm_num)
  have he : mass (fun x => lift g (r x)) = mass (lift (Y := W) g) := av_equiv hr.toPerm (fun x => lift g x ^ 2)
  rw [he, mass_outer] at h1
  linarith [cloud_mass h hh]
lemma zero_low {X : Type} [Fintype X] (r : PortMap X W) (h : (X × W) × W → ℝ)
    (hh : ∀ x, fiber h x = 0) (g : X → ℝ) :
    energy (zigZag (zigZag r gadget) gadget) h (lift (lift g)) = 0 := by
  rw [en_zig _ gadget_inv, cloud_lift]
  change av (fun x : (X × W) × W => cloud gadget h x * g (r (x.1.1,(gadget (x.1.2,x.2.1)).1)).1) = 0
  rw [av_prod]
  have hv (v : X × W) : av (fun w : W => cloud gadget h (v,w) * g (r (v.1,(gadget (v.2,w.1)).1)).1) = 0 := by
    let k : Fin 11 → ℝ := fun p => g (r (v.1,(gadget (v.2,p)).1)).1
    change ip (T (fun w => h (v,w))) (fun w => k w.1) = 0
    rw [T_ip]
    change av (fun w : W => h (v,w) * av k) = 0
    rw [av_mul_right]
    exact mul_eq_zero_of_left (hh v) _
  simp only [hv]
  simp [av]

def seed : PortMap (Fin 11) W := fun (v,(a,b)) => (a,(v,b))
lemma seed_inv : Function.Involutive seed := by rintro ⟨v,a,b⟩; rfl
lemma seed_energy (f : Fin 11 → ℝ) : energy seed f f = av f * av f := by
  simp only [energy, seed, av_prod, av_const, av_mul, av_mul_right]

abbrev V (n : ℕ) : Type := Nat.rec (Fin 11) (fun _ T => T × W) n
instance vFintype (n : ℕ) : Fintype (V n) :=
  Nat.rec (motive := fun k => Fintype (V k)) (inferInstanceAs (Fintype (Fin 11)))
    (fun k ih => letI := ih; inferInstanceAs (Fintype (V k × W))) n
instance vNonempty (n : ℕ) : Nonempty (V n) := by
  induction n with
  | zero => exact ⟨(0 : Fin 11)⟩
  | succ n ih => exact ⟨(Classical.choice ih, ((0 : Fin 11),(0 : Fin 11)))⟩
abbrev R (n : ℕ) : PortMap (V n) W :=
  Nat.rec (motive := fun k => PortMap (V k) W) seed (fun _ r => zigZag r gadget) n
lemma R_inv (n : ℕ) : Function.Involutive (R n) := by
  induction n with
  | zero => exact seed_inv
  | succ n ih => exact zig_inv ih gadget_inv
noncomputable def credit : (n : ℕ) → (V n → ℝ) → ℝ
  | 0, f => mass f
  | n+1, f => mass (high (X := V n) (Y := W) f)
lemma iter_cross (n : ℕ) (h : V (n+1) → ℝ) (hh : ∀ x : V n, fiber (Y := W) h x = 0) (g : V n → ℝ) :
    2 * energy (R (n+1)) h (lift (Y := W) g) ≤ (1/3 : ℝ)*mass h + (1/3 : ℝ)*credit n g := by
  cases n with
  | zero => exact cross seed_inv h hh g
  | succ n =>
    have hg : lift (Y := W) g = fun x => lift (Y := W) (lift (Y := W) (fiber g)) x + lift (Y := W) (high g) x := by
      funext x
      exact congrFun (decomp (X := V n) (Y := W) g) x.1
    change 2 * energy (zigZag (zigZag (R n) gadget) gadget) h (lift (Y := W) g) ≤ _
    rw [hg, en_add_r, zero_low (R n) h hh, zero_add]
    exact cross (R_inv (n+1)) h hh (high g)
lemma iter_bound (n : ℕ) (f : V n → ℝ) (hf : av f = 0) :
    energy (R n) f f ≤ (7/9 : ℝ) * mass f - (1/3 : ℝ) * credit n f := by
  induction n with
  | zero =>
    change energy seed f f ≤ (7/9 : ℝ) * mass f - (1/3 : ℝ) * mass f
    rw [seed_energy, hf]
    linarith [mass_nonneg f]
  | succ n ih =>
    let g := fiber (X := V n) (Y := W) f
    let h := high (X := V n) (Y := W) f
    have hdec : f = fun x => lift (Y := W) g x + h x := decomp f
    have h0 : av g = 0 := (av_prod f).symm.trans hf
    have hh : ∀ x, fiber (Y := W) h x = 0 := high_zero f
    have hd : energy (R (n+1)) h h ≤ _ := diag (R_inv n) h hh
    have hc := iter_cross n h hh g
    have hm : mass f = mass g + mass h := mass_decomp f
    have he : energy (R (n+1)) f f = energy (R n) g g + 2 * energy (R (n+1)) h (lift (Y := W) g) + energy (R (n+1)) h h := by
      calc
        _ = energy (R (n+1)) (lift (Y := W) g) (lift (Y := W) g) + 2 * energy (R (n+1)) h (lift (Y := W) g) + energy (R (n+1)) h h :=
          (congrArg (fun u => energy (R (n+1)) u u) hdec).trans (en_expand (R_inv (n+1)) _ _)
        _ = _ := by rw [show energy (R (n+1)) (lift (Y := W) g) (lift (Y := W) g) = energy (R n) g g from en_lift (R n) gadget_inv g]
    change _ ≤ (7/9 : ℝ) * mass f - (1/3 : ℝ) * mass h
    rw [he, hm]
    linarith only [hc, hd, ih g h0]
lemma vcard (n : ℕ) : 2+n ≤ Fintype.card (V n) := by
  induction n with
  | zero => change 2+0 ≤ 11; omega
  | succ n ih =>
    change 2+(n+1) ≤ Fintype.card (V n × W)
    rw [Fintype.card_prod, show Fintype.card W = 121 by simp [W]]
    omega
lemma expanding : IteratedExpansion := by
  refine ⟨11, 11, gadget, seed, 2/9, by norm_num, by norm_num, gadget_inv, seed_inv, by norm_num, ?_, ?_⟩
  · change Filter.Tendsto (fun n => Fintype.card (V n)) Filter.atTop Filter.atTop
    apply Filter.tendsto_atTop.2
    intro b
    exact Filter.eventually_atTop.2 ⟨b, fun n hn => le_trans (by omega : b ≤ 2+n) (vcard n)⟩
  · intro n
    change secondEigenvalue (R n) ≤ 1 - 2/9
    apply (spec_iff (R n) _ (le_trans (Nat.le_add_right 2 n) (vcard n)) (en_le (R_inv n))).2
    intro f hf
    have hp : 0 ≤ credit n f := by cases n <;> exact mass_nonneg _
    linarith [iter_bound n f hf, mass_nonneg f]

lemma comparison : SingleStepComparison (· ≤ ·) := by
  intro m q d r s hm hq hd hr hs
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hX : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  have hY : 2 ≤ Fintype.card (Fin m × Fin q) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact hm.trans (Nat.le_mul_of_pos_right _ hq)
  apply (spec_iff r _ hX (en_le hr)).2
  intro f hf
  have h := (spec_iff (zigZag r s) _ hY (en_le (zig_inv hr hs))).1 le_rfl (lift (Y := Fin q) f)
    (by simp [lift, av_prod, hf])
  rwa [en_lift r hs, mass_outer] at h
lemma spec_id {X P : Type} [Fintype X] [Fintype P] [Nonempty X] [Nonempty P]
    (hc : 2 ≤ Fintype.card X) : secondEigenvalue (id : PortMap X P) = 1 := by
  have hn := scores_nonempty (id : PortMap X P) hc
  have he : ∀ a ∈ scores (id : PortMap X P), a = 1 := by
    rintro a ⟨f,_,hf,rfl⟩
    have hi : energy (id : PortMap X P) f f = mass f := by simp [energy, mass, av_prod, pow_two]
    have hnX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [ray, hi, mass_eq, hf, mul_div_cancel₀ _ hnX]
  have hs : scores (id : PortMap X P) = {1} := by
    ext a
    constructor
    · exact fun h => Set.mem_singleton_iff.mpr (he a h)
    · rintro (rfl : a = 1)
      obtain ⟨b,hb⟩ := hn
      rwa [he b hb] at hb
  change sSup (scores (id : PortMap X P)) = _
  rw [hs, csSup_singleton]
lemma not_strict : ¬ SingleStepComparison (· < ·) := by
  intro h
  have hh := h 2 1 1 id id (by omega) (by omega) (by omega) (fun _ => rfl) (fun _ => rfl)
  change secondEigenvalue (id : PortMap (Fin 2) (Fin 1)) < secondEigenvalue (zigZag (id : PortMap (Fin 2) (Fin 1)) (id : PortMap (Fin 1) (Fin 1))) at hh
  rw [spec_id (by simp)] at hh
  have hi : zigZag (id : PortMap (Fin 2) (Fin 1)) (id : PortMap (Fin 1) (Fin 1)) = id := by
    funext x
    rcases x with ⟨⟨v,w⟩,p,q⟩
    have hp : p = q := Subsingleton.elim _ _
    subst q
    rfl
  rw [hi, spec_id (by simp)] at hh
  exact (lt_irrefl _ hh)

end ZZ181

theorem OMA.solution : type_of% @OMA.S_mo_181336.main := by
  exact ⟨ZZ181.expanding, ZZ181.comparison, ZZ181.not_strict⟩