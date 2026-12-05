import OMAStatements.S_mo_215207
namespace OMA.S_mo_215207
open PowerSeries
abbrev S := PowerSeries ℂ
lemma mz (f : S) : coeff 0 f = constantCoeff f := by rw [coeff_zero_eq_constantCoeff]
lemma dz (n : ℕ) (f : S) : (X : S)^n ∣ f ↔ ∀ i < n, coeff i f = 0 := X_pow_dvd_iff
noncomputable def sh (f : S) : S := PowerSeries.mk (fun n => coeff (n+1) f)
lemma Xsh (f : S) : X * sh f = f - C (constantCoeff f) := by
  ext i
  rw [map_sub]
  cases i with
  | zero => simp [mz]
  | succ i => rw [← pow_one (X : S), coeff_X_pow_mul']; simp [sh]
lemma sh0 (f : S) : constantCoeff (sh f) = coeff 1 f := by rw [← mz]; simp [sh]
noncomputable abbrev sa {f : S} (hf : constantCoeff f = 0) :=
  substAlgHom (R := ℂ) (HasSubst.of_constantCoeff_zero hf)
lemma sae {f : S} (hf : constantCoeff f = 0) (p : S) : sa hf p = subst f p :=
  congrFun (coe_substAlgHom (R := ℂ) (HasSubst.of_constantCoeff_zero hf)) p
lemma csa {f : S} (hf : constantCoeff f = 0) (p : S) :
    constantCoeff (sa hf p) = constantCoeff p := by
  rw [sae, ← mz, ← mz, coeff_subst' (HasSubst.of_constantCoeff_zero hf)]
  rw [finsum_eq_single _ 0]
  · simp [mz]
  · intro i hi; simp [mz, hf, zero_pow hi]
lemma xsa {f : S} (hf : constantCoeff f = 0) : sa hf X = f := by
  rw [sae]; exact subst_X (HasSubst.of_constantCoeff_zero hf)
lemma Csa {f : S} (hf : constantCoeff f = 0) (a : ℂ) : sa hf (C a) = C a := by
  rw [sae]; exact subst_C a
lemma safac {f : S} (hf : constantCoeff f = 0) (n : ℕ) (u : S) :
    sa hf (X^n * u) = X^n * (sh f ^ n * sa hf u) := by
  have hx : X * sh f = f := by simpa [hf] using Xsh f
  calc
    _ = f^n * sa hf u := by rw [map_mul, map_pow, xsa]
    _ = _ := by nth_rw 1 [← hx]; rw [mul_pow, mul_assoc]
lemma sadvd {f : S} (hf : constantCoeff f = 0) {n : ℕ} {p : S} (hp : (X : S)^n ∣ p) :
    (X : S)^n ∣ sa hf p := by obtain ⟨u,rfl⟩ := hp; exact ⟨_, safac hf n u⟩
lemma lead {f p : S} (hf : constantCoeff f = 0) (n : ℕ) (hp : (X : S)^n ∣ p) :
    coeff n (sa hf p) = (coeff 1 f)^n * coeff n p := by
  obtain ⟨u,rfl⟩ := hp
  rw [safac, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [mz, csa, sh0]
lemma first {f : S} (hf : constantCoeff f = 0) (p : S) :
    coeff 1 (sa hf p) = coeff 1 f * coeff 1 p := by
  have H : (X : S)^1 ∣ p - C (constantCoeff p) := ⟨sh p, by simpa using (Xsh p).symm⟩
  simpa [map_sub, Csa] using lead hf 1 H
lemma powers {f : S} (hf : constantCoeff f = 0) :
    coeff 2 (f^2) = (coeff 1 f)^2 ∧ coeff 3 (f^2) = 2 * coeff 1 f * coeff 2 f ∧
      coeff 2 (f^3) = 0 ∧ coeff 3 (f^3) = (coeff 1 f)^3 := by
  have H (n i : ℕ) : coeff i (f^n) = coeff i (X^n * sh f ^ n) := by
    rw [← mul_pow]; simp [Xsh, hf]
  constructor
  · rw [H, coeff_X_pow_mul']; simp [mz, sh0]
  constructor
  · rw [H, coeff_X_pow_mul']; norm_num [coeff_one_pow, sh0]
    simp [sh, mul_comm, mul_left_comm]
  constructor
  · rw [H, coeff_X_pow_mul']; norm_num
  · rw [H, coeff_X_pow_mul']; simp [mz, sh0]
lemma jet_map {f : S} (hf : constantCoeff f = 0) (p : S) :
    coeff 2 (sa hf p) = coeff 1 p * coeff 2 f + coeff 2 p * (coeff 1 f)^2 ∧
    coeff 3 (sa hf p) = coeff 1 p * coeff 3 f + coeff 2 p * (2 * coeff 1 f * coeff 2 f) + coeff 3 p * (coeff 1 f)^3 := by
  let q : S := C (constantCoeff p) + C (coeff 1 p) * X + C (coeff 2 p) * X^2 + C (coeff 3 p) * X^3
  have hq : (X : S)^4 ∣ p-q := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    interval_cases n <;> simp [q, mz, coeff_X_pow]
  have h := X_pow_dvd_iff.mp (sadvd hf hq)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [map_sub, map_sub, sub_eq_zero] at h2 h3
  rcases powers hf with ⟨a,b,c,d⟩
  constructor
  · rw [h2]; simp [q, xsa, Csa, a, c]
  · rw [h3]; simp [q, xsa, Csa, b, d]

lemma conjugate {p : S} (hp : constantCoeff p = 0) (h1 : coeff 1 p = 1)
    (h2 : coeff 2 p = 1) (h3 : (X : S)^4 ∣ p - X - X^2) :
    ∃ k : S, constantCoeff k = 0 ∧ coeff 1 k = 1 ∧ sa hp k = k + k^2 := by
  let E := fun k : S => sa hp k - k - k^2
  let K : ℕ → S := fun i => Nat.rec X (fun j k =>
    k + X^(j+3) * C (-(coeff (j+4) (E k)) / ((j : ℂ)+1))) i
  have Ks (i : ℕ) : K (i+1) = K i + X^(i+3) * C (-(coeff (i+4) (E (K i))) / ((i : ℂ)+1)) := rfl
  have step (i : ℕ) : (X : S)^(i+3) ∣ K (i+1) - K i := by
    rw [Ks]; exact ⟨_, add_sub_cancel_left _ _⟩
  have stab (i j : ℕ) (hij : i ≤ j) : (X : S)^(i+3) ∣ K j - K i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have H : (X : S)^(i+3) ∣ K (j+1) - K j := (pow_dvd_pow _ (by omega)).trans (step j)
      convert dvd_add H ih using 1 <;> ring
  have basic (i : ℕ) : constantCoeff (K i) = 0 ∧ coeff 1 (K i) = 1 := by
    have H := (dz _ _).mp (stab 0 i (Nat.zero_le i))
    have H0 : coeff 0 (K i - X) = 0 := H 0 (by decide)
    have H1 : coeff 1 (K i - X) = 0 := H 1 (by decide)
    rw [map_sub, sub_eq_zero, mz, mz, constantCoeff_X] at H0
    rw [map_sub, sub_eq_zero, coeff_one_X] at H1
    exact ⟨H0,H1⟩
  have err (i : ℕ) : (X : S)^(i+4) ∣ E (K i) := by
    induction i with
    | zero => simpa [K, E, xsa] using h3
    | succ i ih =>
      let a := -(coeff (i+4) (E (K i))) / ((i : ℂ)+1)
      let u := sh p ^ (i+3) - 1 - 2 * K i - X^(i+3) * C a
      have hu0 : constantCoeff u = 0 := by
        simp [u, sh0, h1, (basic i).1, zero_pow (show i+3 ≠ 0 by omega)]
      have hu1 : coeff 1 u = (i : ℂ) + 1 := by
        simp [u, map_sub, coeff_one_pow, sh, h1, h2, coeff_one_mul, (basic i).1, (basic i).2, map_ofNat]
        ring
      have formula : E (K (i+1)) = E (K i) + X^(i+3) * (C a * u) := by
        rw [Ks]
        change E (K i + X^(i+3) * C a) = _
        simp only [E, map_add, safac, Csa, u]
        ring
      apply (dz _ _).mpr
      intro n hn
      rw [formula, map_add, coeff_X_pow_mul']
      by_cases h : i+4 ≤ n
      · have H : n = i+4 := by omega
        subst n
        simp [show i+3 ≤ i+4 by omega, show i+4-(i+3)=1 by omega, hu1, a]
        have hnz : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
        field_simp <;> ring
      · rw [(dz _ _).mp ih _ (by omega), zero_add]
        split
        · have H : n-(i+3)=0 := by omega
          simp [H, mz, hu0]
        · rfl
  let k := PowerSeries.mk fun n => coeff n (K n)
  have conv (i : ℕ) : (X : S)^(i+3) ∣ k - K i := by
    apply (dz _ _).mpr
    intro n hn
    rw [map_sub]
    change coeff n (PowerSeries.mk _) - coeff n (K i) = 0
    rw [coeff_mk]
    by_cases hi : i ≤ n
    · simpa [map_sub] using (dz _ _).mp (stab i n hi) n hn
    · have HH := (dz _ _).mp (stab n i (by omega)) n (by omega)
      rw [map_sub, sub_eq_zero] at HH
      exact sub_eq_zero.mpr HH.symm
  refine ⟨k, ?_, ?_, ?_⟩
  · have H := (dz _ _).mp (conv 0) 0 (by decide)
    simpa [map_sub, mz, (basic 0).1] using H
  · have H := (dz _ _).mp (conv 0) 1 (by decide)
    rw [map_sub, (basic 0).2, sub_eq_zero] at H
    exact H
  · have H (i : ℕ) : (X : S)^(i+3) ∣ E k - E (K i) := by
      have Hs := sadvd hp (conv i)
      rw [map_sub] at Hs
      have Hm := dvd_mul_of_dvd_left (conv i) (k + K i)
      have H' := dvd_sub (dvd_sub Hs (conv i)) Hm
      convert H' using 1
      dsimp [E]
      ring
    have Hzero : E k = 0 := by
      ext n
      have H' := (dz _ _).mp (dvd_add (H n) ((pow_dvd_pow _ (by omega)).trans (err n))) n (by omega)
      simpa using H'
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp Hzero) |>.trans (add_comm _ _)

noncomputable abbrev act (h : Substitution) := sa h.2.1
noncomputable def comp (h k : Substitution) : Substitution :=
  ⟨act h k.1, (csa h.2.1 k.1).trans k.2.1, by rw [first]; exact mul_ne_zero h.2.2 k.2.2⟩
lemma cv (h k : Substitution) : (comp h k).1 = act h k.1 := rfl
lemma cf (h k : Substitution) : coeff 1 (comp h k).1 = coeff 1 h.1 * coeff 1 k.1 := first _ _
lemma compAct (h k : Substitution) (p : S) : act (comp h k) p = act h (act k p) := by
  simp only [sae, cv]
  exact (subst_comp_subst_apply (HasSubst.of_constantCoeff_zero k.2.1)
    (HasSubst.of_constantCoeff_zero h.2.1) p).symm
lemma lu (h : Substitution) : (linearUnit h : ℂ) = coeff 1 h.1 := rfl
lemma luComp (h k : Substitution) : linearUnit (comp h k) = linearUnit h * linearUnit k := by
  apply Units.ext; exact cf h k

def Coc (β : Substitution → S) : Prop := ∀ h k, β (comp h k) = β h + act h (β k)
lemma coc_iff (β : Substitution → S) : IsCrossedHomomorphism β ↔ Coc β := by
  constructor
  · intro H h k
    obtain ⟨a,ha,hb⟩ := H h k
    have e : a = comp h k := Subtype.ext (ha.trans (sae _ _).symm)
    subst a
    simpa only [sae] using hb
  · intro H h k
    refine ⟨comp h k, sae _ _, ?_⟩
    simpa only [sae] using H h k
lemma Coc.add {β γ : Substitution → S} (hb : Coc β) (hg : Coc γ) : Coc (fun h => β h + γ h) := by
  intro h k
  simp only [hb h k, hg h k, map_add]
  abel
lemma Coc.sub {β γ : Substitution → S} (hb : Coc β) (hg : Coc γ) : Coc (fun h => β h - γ h) := by
  intro h k
  simp only [hb h k, hg h k, map_sub]
  abel
lemma Coc.smul {β : Substitution → S} (hb : Coc β) (c : ℂ) : Coc (fun h => c • β h) := by
  intro h k
  dsimp only
  rw [hb h k, smul_add]
  simp only [smul_eq_C_mul, map_mul, Csa]
lemma prEq (g : S) (h : Substitution) : principal g h = act h g - g := by rw [principal, sae]
lemma cocPr (g : S) : Coc (principal g) := by
  intro h k
  simp only [prEq, compAct, map_sub]
  abel
lemma cocChi (χ : Additive ℂˣ →+ ℂ) : Coc (fun h => C (χ (Additive.ofMul (linearUnit h)))) := by
  intro h k
  dsimp only
  rw [luComp, Csa, ← map_add, ← map_add]
  rfl
noncomputable def dil (u : ℂˣ) : Substitution := ⟨(u : ℂ) • (X : S), by simp, by simp⟩
lemma luDil (u : ℂˣ) : linearUnit (dil u) = u := by apply Units.ext; simp [lu, dil]
lemma adil (u : ℂˣ) (p : S) : act (dil u) p = rescale (u : ℂ) p := by rw [sae, rescale_eq_subst]; rfl
lemma cdil (h : Substitution) (u : ℂˣ) : (comp h (dil u)).1 = (u : ℂ) • h.1 := by
  simp only [cv, dil, smul_eq_C_mul, map_mul, Csa, xsa]
lemma dilMul (u v : ℂˣ) : comp (dil u) (dil v) = dil (u*v) := by
  apply Subtype.ext
  rw [cdil]
  change (v : ℂ) • ((u : ℂ) • X) = ((u : ℂ)*(v : ℂ)) • X
  rw [smul_smul, mul_comm (v : ℂ)]
lemma twoInj : Function.Injective (fun n : ℕ => (2:ℂ)^n) := by
  intro n m h
  change (2:ℂ)^n = (2:ℂ)^m at h
  have H : (2:ℕ)^n = (2:ℕ)^m := by exact_mod_cast h
  exact pow_right_injective₀ (a := (2:ℕ)) (by decide) (by decide) H
lemma twoNZ (n : ℕ) (h : n ≠ 0) : (2:ℂ)^n - 1 ≠ 0 := by
  intro H
  exact h (twoInj (by simpa using sub_eq_zero.mp H : (2:ℂ)^n = (2:ℂ)^0))
noncomputable def u2 : ℂˣ := Units.mk0 (2:ℂ) (by norm_num)
lemma fixTwo (p : S) (h : rescale (2:ℂ) p = p) : p = C (constantCoeff p) := by
  ext n
  cases n with
  | zero => simp [mz]
  | succ n =>
    have hn := congrArg (coeff (n+1)) h
    rw [coeff_rescale] at hn
    have hh : ((2:ℂ)^(n+1)-1) * coeff (n+1) p = 0 := by rw [sub_mul, one_mul, hn, sub_self]
    simpa using (mul_eq_zero.mp hh).resolve_left (twoNZ _ (by omega))
lemma pr0 (g : S) (h : Substitution) : constantCoeff (principal g h) = 0 := by
  rw [prEq, map_sub, csa, sub_self]
lemma normD (β : Substitution → S) (H : Coc β) : ∃ (χ : Additive ℂˣ →+ ℂ) (g : S),
    ∀ u, β (dil u) = C (χ (Additive.ofMul u)) + principal g (dil u) := by
  let χ : Additive ℂˣ →+ ℂ := {
    toFun := fun u => constantCoeff (β (dil u.toMul))
    map_zero' := by
      have e := congrArg constantCoeff (H (dil 1) (dil 1))
      rw [dilMul, mul_one, map_add, csa] at e
      exact left_eq_add.mp e
    map_add' := by
      intro u v
      have e := congrArg constantCoeff (H (dil u.toMul) (dil v.toMul))
      rw [dilMul, map_add, csa] at e
      exact e }
  let g := PowerSeries.mk fun n => coeff n (β (dil u2)) / ((2:ℂ)^n - 1)
  let γ := fun h => β h - C (χ (Additive.ofMul (linearUnit h))) - principal g h
  have hγ : Coc γ := (H.sub (cocChi χ)).sub (cocPr g)
  have cγ (u : ℂˣ) : constantCoeff (γ (dil u)) = 0 := by simp [γ, χ, pr0, luDil]
  have HD : γ (dil u2) = 0 := by
    ext n
    cases n with
    | zero => simpa [mz] using cγ u2
    | succ n =>
      simp only [γ, map_sub, coeff_C, Nat.succ_ne_zero, if_false, sub_zero, prEq, adil, coeff_rescale, g, coeff_mk,
        show (u2:ℂ)=2 from rfl, map_zero]
      field_simp [twoNZ (n+1) (by omega)] <;> ring
  refine ⟨χ,g,?_⟩
  intro u
  have hfix : rescale (2:ℂ) (γ (dil u)) = γ (dil u) := by
    have e₁ := hγ (dil u2) (dil u)
    have e₂ := hγ (dil u) (dil u2)
    rw [dilMul, HD, zero_add, adil, show (u2:ℂ)=2 from rfl] at e₁
    rw [dilMul, mul_comm u u2, HD, map_zero, add_zero] at e₂
    exact e₁.symm.trans e₂
  have hg0 : γ (dil u) = 0 := by rw [fixTwo _ hfix, cγ, map_zero]
  change β (dil u) - C (χ (Additive.ofMul (linearUnit (dil u)))) - principal g (dil u) = 0 at hg0
  rw [luDil, sub_eq_zero, sub_eq_iff_eq_add] at hg0
  exact hg0.trans (add_comm _ _)
lemma prIt (g f : S) (he : principal g (dil u2) = principal f (dil u2)) (h : Substitution) :
    principal g h = principal f h := by
  have hx : rescale (2:ℂ) (g-f) = g-f := by
    simp only [prEq, adil, show (u2:ℂ)=2 from rfl] at he
    rw [map_sub]
    linear_combination he
  have hp := fixTwo _ hx
  have e := congrArg (act h) hp
  rw [Csa,map_sub] at e
  simp only [prEq]
  linear_combination e - hp

abbrev T := {h : Substitution // coeff 1 h.1 = 1}
noncomputable def tm (h k : T) : T := ⟨comp h.1 k.1, by rw [cf, h.2, k.2, one_mul]⟩
noncomputable def scale (u : ℂˣ) (h : Substitution) : Substitution :=
  ⟨(u : ℂ)⁻¹ • rescale (u:ℂ) h.1, by rw [← mz, map_smul, coeff_rescale]; simp [mz, h.2.1], by
    rw [map_smul, coeff_rescale, pow_one, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero u), one_mul]
    exact h.2.2⟩
lemma scale1 (u : ℂˣ) (h : Substitution) : coeff 1 (scale u h).1 = coeff 1 h.1 := by
  simp [scale, smul_eq_mul, Units.ne_zero u]
noncomputable def ts (u : ℂˣ) (h : T) : T := ⟨scale u h.1, (scale1 u h.1).trans h.2⟩
lemma scaleEq (u : ℂˣ) (h : Substitution) : comp (dil u) h = comp (scale u h) (dil u) := by
  apply Subtype.ext
  rw [cv, adil, cdil]
  simp [scale, smul_smul, Units.ne_zero u]
lemma scCoc {β : Substitution → S} (H : Coc β) (hd : ∀ u, β (dil u) = 0) (u : ℂˣ) (t : T) :
    β (ts u t).1 = rescale (u:ℂ) (β t.1) := by
  have e := H (dil u) t.1
  rw [scaleEq, H, hd, map_zero, add_zero, zero_add, adil] at e
  exact e
noncomputable def normal (h : Substitution) : T := by
  let p := (linearUnit h : ℂ)⁻¹ • h.1
  have h1 : coeff 1 p = 1 := by simp [p, ← lu, smul_eq_mul, Units.ne_zero]
  exact ⟨⟨p, by simp [p, h.2.1], by rw [h1]; exact one_ne_zero⟩, h1⟩
lemma normalEq (h : Substitution) : comp (normal h).1 (dil (linearUnit h)) = h := by
  apply Subtype.ext
  rw [cdil]
  simp [normal, smul_smul, Units.ne_zero]
lemma allzero {β : Substitution → S} (H : Coc β) (hd : ∀ u, β (dil u) = 0) (ht : ∀ t : T, β t.1 = 0) : ∀ h, β h = 0 := by
  intro h
  rw [← normalEq h, H, ht, hd, map_zero, zero_add]

noncomputable def ja (h : T) := coeff 2 h.1.1
noncomputable def jb (h : T) := coeff 3 h.1.1 - ja h ^ 2
noncomputable def jet (a b : ℂ) : S := X + C a * X^2 + C b * X^3
@[simp] lemma jet0 (a b : ℂ) : constantCoeff (jet a b) = 0 := by simp [jet]
@[simp] lemma jet1 (a b : ℂ) : coeff 1 (jet a b) = 1 := by simp [jet, coeff_X_pow]
@[simp] lemma jet2 (a b : ℂ) : coeff 2 (jet a b) = a := by simp [jet, coeff_X_pow, coeff_X]
@[simp] lemma jet3 (a b : ℂ) : coeff 3 (jet a b) = b := by simp [jet, coeff_X_pow, coeff_X]
noncomputable def J (a b : ℂ) : T := ⟨⟨jet a (b+a^2), jet0 _ _, by simp⟩, jet1 _ _⟩
lemma jaJ (a b : ℂ) : ja (J a b) = a := by simp [ja,J]
lemma jbJ (a b : ℂ) : jb (J a b) = b := by rw [jb, jaJ]; simp [J]
lemma jaM (s t : T) : ja (tm s t) = ja s + ja t := by
  simp [ja, tm, cv, (jet_map s.1.2.1 t.1.1).1, s.2,t.2]
lemma jbM (s t : T) : jb (tm s t) = jb s + jb t := by
  rw [jb, jaM]
  simp only [jb, tm, cv, (jet_map s.1.2.1 t.1.1).2, s.2, t.2, one_pow, mul_one, one_mul, ja]
  ring
lemma jaS (u : ℂˣ) (t : T) : ja (ts u t) = (u:ℂ)*ja t := by
  simp only [ja, ts, scale, map_smul, coeff_rescale, smul_eq_mul]
  field_simp [Units.ne_zero u]
lemma jbS (u : ℂˣ) (t : T) : jb (ts u t) = (u:ℂ)^2*jb t := by
  rw [jb, jaS]
  simp only [jb, ja, ts, scale, map_smul, coeff_rescale, smul_eq_mul]
  field_simp [Units.ne_zero u]
lemma killKernel (f : T → ℂ) (hf : ∀ h k, f (tm h k) = f h + f k)
    (h : T) (ha : ja h = 0) (hb : jb h = 0) : f h = 0 := by
  let q := J 1 (-1)
  let r := tm h q
  have qv : q.1.1 = (X:S) + X^2 := by norm_num [q, J, jet]
  have r2 : coeff 2 r.1.1 = 1 := by
    change ja (tm h q) = 1
    rw [jaM, ha, jaJ, zero_add]
  have r3 : coeff 3 r.1.1 = 0 := by
    have Hr : jb r = -1 := by change jb (tm h q) = -1; rw [jbM, hb, jbJ, zero_add]
    rw [jb, show ja r = 1 from r2] at Hr
    linear_combination Hr
  have rv : (X:S)^4 ∣ r.1.1 - X - X^2 := by
    apply (dz _ _).mpr
    intro n hn
    interval_cases n <;> simp [map_sub, mz, r.1.2.1, r.2, r2, r3, coeff_X, coeff_X_pow]
  obtain ⟨p,h0,h1,he⟩ := conjugate r.1.2.1 r.2 r2 rv
  let k : T := ⟨⟨p,h0,h1.trans_ne one_ne_zero⟩,h1⟩
  have eq : tm k q = tm r k := by
    apply Subtype.ext; apply Subtype.ext
    change act k.1 q.1.1 = act r.1 k.1.1
    rw [qv, map_add, map_pow, xsa]
    exact he.symm
  have H := congrArg f eq
  change f (tm k q) = f (tm (tm h q) k) at H
  rw [hf, hf, hf] at H
  linear_combination -H

lemma homClass (f : T → ℂ) (n : ℕ)
    (hf : ∀ s t, f (tm s t) = f s + f t)
    (hw : ∀ u t, f (ts u t) = (u : ℂ)^n * f t) (t : T) :
    f t = (if n=1 then f (J 1 0) else 0)*ja t + (if n=2 then f (J 0 1) else 0)*jb t := by
  have hk := killKernel f hf
  have same (s t : T) (ha : ja s = ja t) (hb : jb s = jb t) : f s = f t := by
    let z := J (-ja t) (-jb t)
    have r (x : T) (hx : ja x = ja t) (hy : jb x = jb t) : f x + f z = 0 := by
      rw [← hf]
      apply hk <;> simp [jaM, jbM, z, jaJ, jbJ, hx, hy]
    exact add_right_cancel ((r s ha hb).trans (r t rfl rfl).symm)
  have dec (t : T) : f t = f (J (ja t) 0) + f (J 0 (jb t)) := by
    rw [← hf]; apply same <;> simp [jaM, jbM, jaJ, jbJ]
  have Aadd (a b : ℂ) : f (J (a+b) 0) = f (J a 0) + f (J b 0) := by
    rw [← hf]; apply same <;> simp [jaJ, jbJ, jaM, jbM]
  have Badd (a b : ℂ) : f (J 0 (a+b)) = f (J 0 a) + f (J 0 b) := by
    rw [← hf]; apply same <;> simp [jaJ, jbJ, jaM, jbM]
  have WA (u : ℂˣ) (a : ℂ) : f (J ((u:ℂ)*a) 0) = (u:ℂ)^n*f (J a 0) := by
    rw [← hw]; apply same <;> simp [jaJ, jbJ, jaS, jbS]
  have WB (u : ℂˣ) (b : ℂ) : f (J 0 ((u:ℂ)^2*b)) = (u:ℂ)^n*f (J 0 b) := by
    rw [← hw]; apply same <;> simp [jaJ, jbJ, jaS, jbS]
  have A (a : ℂ) : f (J a 0) = (if n=1 then f (J 1 0) else 0)*a := by
    by_cases e : n=1
    · subst n
      by_cases ha : a=0
      · subst a; simp [hk _ (jaJ 0 0) (jbJ 0 0)]
      · simpa [mul_comm] using WA (Units.mk0 a ha) 1
    · have h := WA u2 a
      change f (J ((2:ℂ)*a) 0) = (2:ℂ)^n * f (J a 0) at h
      rw [two_mul, Aadd] at h
      have hp : ((2:ℂ)^n - (2:ℂ)^1) * f (J a 0) = 0 := by
        rw [sub_mul, pow_one, two_mul, ← h, sub_self]
      simp [e, (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (fun he => e (twoInj he)))]
  have B (b : ℂ) : f (J 0 b) = (if n=2 then f (J 0 1) else 0)*b := by
    by_cases e : n=2
    · subst n
      by_cases hb : b=0
      · subst b; simp [hk _ (jaJ 0 0) (jbJ 0 0)]
      · obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) (by decide)
        have hzn : z ≠ 0 := by rintro rfl; simp at hz; exact hb hz.symm
        simpa [hz, mul_comm] using WB (Units.mk0 z hzn) 1
    · have h := WB u2 b
      change f (J 0 ((2:ℂ)^2*b)) = (2:ℂ)^n * f (J 0 b) at h
      rw [show (2:ℂ)^2*b = (b+b)+(b+b) by ring, Badd, Badd] at h
      have hp : ((2:ℂ)^n - (2:ℂ)^2) * f (J 0 b) = 0 := by rw [sub_mul, ← h]; ring
      simp [e, (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (fun he => e (twoInj he)))]
  rw [dec, A, B]
lemma grade {β : Substitution → S} (H : Coc β) (hd : ∀ u, β (dil u) = 0)
    (n : ℕ) (hlo : ∀ t : T, ∀ i < n, coeff i (β t.1) = 0) (t : T) :
    coeff n (β t.1) = (if n=1 then coeff n (β (J 1 0).1) else 0)*ja t +
      (if n=2 then coeff n (β (J 0 1).1) else 0)*jb t := by
  refine homClass (fun s => coeff n (β s.1)) n ?_ ?_ t
  · intro s z
    change coeff n (β (comp s.1 z.1)) = _
    rw [H, map_add, lead s.1.2.1 n ((dz _ _).mpr (hlo z)), s.2, one_pow, one_mul]
  · intro u s
    rw [scCoc H hd, coeff_rescale]

noncomputable abbrev D := derivative (R := ℂ)
lemma DL : D (PowerSeries.log ℂ) * (1+X) = 1 := by
  rw [deriv_log, mul_add, mul_one, mul_comm _ X, ← pow_one (X : S)]
  ext n
  rw [map_add, coeff_X_pow_mul', coeff_mk, coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]
lemma DLof {f : S} (hf : constantCoeff f = 1) : D (logOf f) * f = D f := by
  have hz : constantCoeff (f-1) = 0 := by simp [hf]
  have H := congrArg (sa hz) DL
  rw [map_mul, map_add, map_one, sae hz (D _), xsa] at H
  rw [show 1+(f-1)=f by ring] at H
  rw [logOf_eq, derivative_subst (HasSubst.of_constantCoeff_zero hz)]
  simp only [map_sub, derivative_one, sub_zero]
  calc
    _ = (subst (f-1) (D (PowerSeries.log ℂ)) * f) * D f := by ring
    _ = D f := by rw [H, one_mul]
lemma logmul {f g : S} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f*g) = logOf f + logOf g := by
  have hfg : constantCoeff (f*g) = 1 := by simp [hf, hg]
  apply derivative.ext
  · have nz (p : S) (hp : constantCoeff p = 1) : p ≠ 0 := fun h => by simpa [h] using hp
    apply mul_right_cancel₀ (mul_ne_zero (nz f hf) (nz g hg))
    rw [DLof hfg, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    calc
      _ = D (logOf f) * f * g + D (logOf g) * g * f := by rw [DLof hf, DLof hg]; ring
      _ = _ := by ring
  · simp [constantCoeff_logOf hf, constantCoeff_logOf hg, constantCoeff_logOf hfg]
lemma logmap {p f : S} (hp : constantCoeff p = 0) (hf : constantCoeff f = 1) :
    logOf (sa hp f) = sa hp (logOf f) := by
  have hz : constantCoeff (f-1) = 0 := by simp [hf]
  simp only [logOf_eq]
  rw [sae hp (subst _ _), subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hz) (HasSubst.of_constantCoeff_zero hp)]
  rw [← sae hp (f-1), map_sub, map_one]
lemma logone : logOf (1:S) = 0 := by
  apply derivative.ext
  · simpa using DLof (f := (1:S)) (by simp)
  · simp [constantCoeff_logOf (f := (1:S)) (by simp)]
noncomputable def uL (h : Substitution) : S := (linearUnit h : ℂ)⁻¹ • sh h.1
noncomputable def uD (h : Substitution) : S := (linearUnit h : ℂ)⁻¹ • D h.1
lemma L_eq (h : Substitution) : normalizedLog h = logOf (uL h) := by
  unfold normalizedLog
  congr 1
  ext n
  simp [uL, sh, div_eq_mul_inv, mul_comm]
lemma D_eq (h : Substitution) : normalizedDerivativeLog h = logOf (uD h) := rfl
lemma uL0 (h : Substitution) : constantCoeff (uL h) = 1 := by
  simp [uL, smul_eq_C_mul, sh0, ← lu, Units.ne_zero]
lemma uD0 (h : Substitution) : constantCoeff (uD h) = 1 := by
  have e : constantCoeff (D h.1) = coeff 1 h.1 := by rw [← mz, coeff_derivative]; simp
  simp [uD, smul_eq_C_mul, e, ← lu, Units.ne_zero]
lemma LX (h : Substitution) : X * uL h = C ((linearUnit h:ℂ)⁻¹)*h.1 := by
  rw [uL, smul_eq_C_mul, mul_left_comm, Xsh, h.2.1]; simp
lemma CL (h : Substitution) : C (linearUnit h:ℂ) * (X * uL h) = h.1 := by
  rw [LX, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Units.ne_zero (linearUnit h)), map_one, one_mul]
lemma Ldil (u : ℂˣ) : normalizedLog (dil u) = 0 := by
  have e : sh (dil u).1 = C (u:ℂ) := by
    ext n
    cases n <;> simp [sh, dil, coeff_X, smul_eq_mul]
  rw [L_eq, uL, luDil, e, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ (Units.ne_zero u), map_one, logone]
lemma Ddil (u : ℂˣ) : normalizedDerivativeLog (dil u) = 0 := by
  have e : D (dil u).1 = C (u:ℂ) := by
    simp [dil, smul_eq_C_mul, Derivation.leibniz, smul_eq_mul]
  rw [D_eq, uD, luDil, e, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ (Units.ne_zero u), map_one, logone]
lemma uLcomp (h k : Substitution) : uL (comp h k) = uL h * act h (uL k) := by
  apply X_pow_mul_cancel (k := 1)
  rw [pow_one, LX, luComp, Units.val_mul, mul_inv_rev, map_mul, cv]
  have hk := congrArg (act h) (CL k)
  simp only [map_mul, Csa, xsa] at hk
  rw [← hk]
  calc
    _ = (C ((linearUnit k : ℂ)⁻¹) * C (linearUnit k : ℂ)) * (C ((linearUnit h : ℂ)⁻¹) * h.1 * act h (uL k)) := by ring
    _ = _ := by rw [← map_mul, inv_mul_cancel₀ (Units.ne_zero (linearUnit k)), map_one, one_mul, ← LX]; ring
lemma uDcomp (h k : Substitution) : uD (comp h k) = uD h * act h (uD k) := by
  have e : D ((comp h k).1) = act h (D k.1) * D h.1 := by
    rw [cv, sae, sae]
    exact derivative_subst (HasSubst.of_constantCoeff_zero h.2.1)
  simp only [uD, e, luComp, Units.val_mul, smul_eq_C_mul, mul_inv_rev, map_mul, Csa]
  ring
lemma cocL : Coc normalizedLog := by
  intro h k
  simp only [L_eq]
  rw [uLcomp, logmul (uL0 h) ((csa _ _).trans (uL0 k)), logmap h.2.1 (uL0 k)]
lemma cocD : Coc normalizedDerivativeLog := by
  intro h k
  simp only [D_eq]
  rw [uDcomp, logmul (uD0 h) ((csa _ _).trans (uD0 k)), logmap h.2.1 (uD0 k)]
lemma log1 {f : S} (hf : constantCoeff f = 1) : coeff 1 (logOf f) = coeff 1 f := by
  have hz : constantCoeff (f-1) = 0 := by simp [hf]
  rw [logOf_eq, ← sae hz, first]
  simp [coeff_one]
lemma log2 {f : S} (hf : constantCoeff f = 1) (h1 : coeff 1 f = 0) : coeff 2 (logOf f) = coeff 2 f := by
  have hz : constantCoeff (f-1) = 0 := by simp [hf]
  rw [logOf_eq, ← sae hz, (jet_map hz _).1]
  simp [coeff_one, h1]
lemma L1 (t : T) : coeff 1 (normalizedLog t.1) = ja t := by
  rw [L_eq, log1 (uL0 _)]
  simp [uL, lu, t.2, sh, ja]
lemma D1 (t : T) : coeff 1 (normalizedDerivativeLog t.1) = 2 * ja t := by
  rw [D_eq, log1 (uD0 _)]
  simp [uD, lu, t.2, coeff_derivative, ja, mul_comm]
  norm_num
lemma L2B : coeff 2 (normalizedLog (J 0 1).1) = 1 := by
  rw [L_eq, log2 (uL0 _) (by simp [uL, lu, sh, J])]
  simp [uL, lu, sh, J]
lemma D2B : coeff 2 (normalizedDerivativeLog (J 0 1).1) = 3 := by
  rw [D_eq, log2 (uD0 _) (by simp [uD, lu, coeff_derivative, J])]
  norm_num [uD, lu, coeff_derivative, J]

lemma classify (β : Substitution → S) (H : Coc β) : ∃ p : Parameters, HasParameters β p := by
  obtain ⟨χ,g,hd⟩ := normD β H
  let N := fun h => β h - C (χ (Additive.ofMul (linearUnit h))) - principal g h
  have HN : Coc N := (H.sub (cocChi χ)).sub (cocPr g)
  have nd (u) : N (dil u) = 0 := by simp [N, hd, luDil]
  let a := coeff 1 (N (J 1 0).1)
  let b := coeff 2 (N (J 0 1).1) - a
  let R := fun h => normalizedDerivativeLog h - (2:ℂ) • normalizedLog h
  let M := fun h => N h - a • normalizedLog h - b • R h
  have HR : Coc R := cocD.sub (cocL.smul 2)
  have HM : Coc M := (HN.sub (cocL.smul a)).sub (HR.smul b)
  have md (u) : M (dil u) = 0 := by simp [M, R, nd, Ldil, Ddil]
  have m1 : coeff 1 (M (J 1 0).1) = 0 := by simp [M, R, L1, D1, jaJ, a]
  have m2 : coeff 2 (M (J 0 1).1) = 0 := by
    simp only [M, R, b, map_sub, map_smul, smul_eq_mul, L2B, D2B]
    ring
  have mAll (n : ℕ) (t : T) : coeff n (M t.1) = 0 := by
    induction n using Nat.strong_induction_on generalizing t with
    | h n ih =>
      have e := grade HM md n (fun z i hi => ih i hi z) t
      by_cases h1 : n = 1
      · subst n; simpa [m1] using e
      by_cases h2 : n = 2
      · subst n; simpa [m2] using e
      simpa [h1,h2] using e
  refine ⟨(χ,a-2*b,b),g,?_⟩
  intro h
  have Mh := allzero HM md (fun t => PowerSeries.ext (by intro n; simpa using mAll n t)) h
  change β h - C (χ (Additive.ofMul (linearUnit h))) - principal g h - a • normalizedLog h -
    b • (normalizedDerivativeLog h - (2:ℂ) • normalizedLog h) = 0 at Mh
  change β h = C (χ (Additive.ofMul (linearUnit h))) + (a-2*b) • normalizedLog h + b • normalizedDerivativeLog h + principal g h
  simp only [smul_eq_C_mul, map_sub, map_mul] at Mh ⊢
  linear_combination Mh
lemma parUnique (β : Substitution → S) (p q : Parameters) (hp : HasParameters β p) (hq : HasParameters β q) : p=q := by
  obtain ⟨g,hg⟩ := hp
  obtain ⟨f,hf⟩ := hq
  have eq h := (hg h).symm.trans (hf h)
  have hc : p.1 = q.1 := by
    apply AddMonoidHom.ext
    intro x
    have H := congrArg constantCoeff (eq (dil x.toMul))
    simpa [luDil, Ldil, Ddil, pr0] using H
  have hD (u) : principal g (dil u) = principal f (dil u) := by
    have H := eq (dil u)
    simpa [hc, Ldil, Ddil] using H
  have hP := prIt g f (hD u2)
  have E1 : p.2.1 + 2*p.2.2 = q.2.1 + 2*q.2.2 := by
    have H := congrArg (coeff 1) (eq (J 1 0).1)
    simp [hc, hP, L1, D1, jaJ] at H
    linear_combination H
  have E2 : p.2.1 + 3*p.2.2 = q.2.1 + 3*q.2.2 := by
    have H := congrArg (coeff 2) (eq (J 0 1).1)
    simp [hc, hP, L2B, D2B] at H
    linear_combination H
  have deq : p.2.2 = q.2.2 := by linear_combination E2-E1
  have ceq : p.2.1 = q.2.1 := by linear_combination E1-2*deq
  exact Prod.ext hc (Prod.ext ceq deq)
end OMA.S_mo_215207

open OMA.S_mo_215207 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_215207.main := by
  constructor
  · intro β
    refine ⟨?_, parUnique β⟩
    rw [coc_iff]
    constructor
    · exact classify β
    · rintro ⟨p,g,hg⟩
      rw [funext hg]
      exact (((cocChi p.1).add (cocL.smul p.2.1)).add (cocD.smul p.2.2)).add (cocPr g)
  · rintro ⟨L,E,H⟩
    have HC := (coc_iff _).mp H
    have e (u v : ℂˣ) : L (u*v) = L u + L v := by
      have he := congrArg constantCoeff (HC (dil u) (dil v))
      simpa [dilMul, luDil, Ldil, csa] using he
    have e0 : L 1 = 0 := by
      have he := e 1 1
      rw [one_mul] at he
      linear_combination -he
    let u : ℂˣ := -1
    have he := e u u
    rw [show u*u=1 by simp [u], e0] at he
    have hu : L u = 0 := by linear_combination -he/2
    have h := E u
    rw [hu, Complex.exp_zero] at h
    exact (by norm_num : (1:ℂ) ≠ -1) (by simpa [u] using h)
