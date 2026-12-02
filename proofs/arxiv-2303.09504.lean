import OMAStatements.S_arxiv_2303_09504

namespace OMA.ArtinProof
open S_arxiv_2303_09504 CoxeterSystem

lemma roots (L : ℕ) (hL : 1 < L) : ∃ (p : ℕ) (_hp : Fact p.Prime),
    ∀ k : ℕ, k ≠ 0 → k ∣ L → ∃ z : ZMod p, IsPrimitiveRoot z k := by
  obtain ⟨p, hp, hpP, hc⟩ := Nat.forall_exists_prime_gt_and_modEq L (by omega) (Nat.coprime_one_left L)
  have : Fact p.Prime := ⟨hpP⟩
  refine ⟨p, inferInstance, ?_⟩
  have hd : L ∣ p - 1 := Nat.modEq_iff_dvd' (by omega) |>.mp hc.symm
  have hc' : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hpP]
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hroot : IsPrimitiveRoot (u : ZMod p) (p - 1) := by
    rw [← hc', IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
    exact hu
  intro k hk hkL
  obtain ⟨d, hd'⟩ := hkL.trans hd
  have hd0 : d ≠ 0 := by intro hh; simp [hh] at hd'; omega
  refine ⟨(u : ZMod p) ^ d, ?_⟩
  convert hroot.pow_of_dvd hd0 ⟨k, by rw [hd', mul_comm]⟩ using 1
  rw [hd', Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd0)]

lemma reflection_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} {f g : Module.Dual K V} (hx : f x = 2) (hy : g y = 2)
    (hlin : ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0)
    {z : K} {m : ℕ} (hm : 2 ≤ m) (hz : IsPrimitiveRoot z (2 * m))
    (hf : f y = z + z⁻¹) (hg : g x = z + z⁻¹) :
    orderOf (Module.reflection hx * Module.reflection hy) = m := by
  let A := Module.reflection hx * Module.reflection hy
  let c := z + z⁻¹
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have hsq : z ^ 2 ≠ 1 := fun hh => by
    have := Nat.le_of_dvd (by decide : 0 < 2) (hz.dvd_of_pow_eq_one 2 hh)
    omega
  have hc : 4 - c ^ 2 ≠ 0 := by
    intro h
    have he : (z ^ 2 - 1) ^ 2 = 0 := by
      calc
        (z ^ 2 - 1) ^ 2 = (z * z - z * z⁻¹) ^ 2 := by rw [hzz]; ring
        _ = z ^ 2 * ((z + z⁻¹)^2 - 4) + 4 * z^2 * (1 - z * z⁻¹) := by ring
        _ = 0 := by rw [hzz]; change z ^ 2 * (c^2 - 4) + _ = 0
                    rw [show c^2 - 4 = 0 by linear_combination -h]; ring
    apply hsq
    simpa [pow_two, sub_eq_zero] using he
  have eig (a b : K) (hab : a * b = 1) (hac : c = a + b) :
      A (a • x - y) = a ^ 2 • (a • x - y) := by
    rw [show A (a • x - y) = Module.reflection hx (Module.reflection hy (a • x - y)) from rfl]
    simp only [Module.reflection_apply, map_sub, map_smul, hx, hy, hf, hg,
      ← show c = z + z⁻¹ from rfl]
    rw [hac]
    match_scalars
    all_goals first | linear_combination (2*a+b)*hab | linear_combination -hab
  have epow (v : V) (l : K) (he : A v = l • v) (k : ℕ) :
      (A ^ k) v = l ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, LinearEquiv.mul_apply, he, map_smul, ih, smul_smul, pow_succ']
  have hzm : (z ^ 2) ^ m = 1 := by rw [← pow_mul, hz.pow_eq_one]
  have hzim : (z⁻¹ ^ 2) ^ m = 1 := by rw [inv_pow, inv_pow, hzm, inv_one]
  have e₁ := epow _ _ (eig z z⁻¹ hzz rfl) m
  have e₂ := epow _ _ (eig z⁻¹ z (by rw [mul_comm, hzz]) (by simp [c, add_comm])) m
  rw [hzm, one_smul] at e₁
  rw [hzim, one_smul] at e₂
  have hzsub : z - z⁻¹ ≠ 0 := by
    intro hh
    have h' : z = z⁻¹ := sub_eq_zero.mp hh
    exact hsq (by rw [pow_two]; exact (congrArg (z * ·) h').trans hzz)
  have hfixx : (A ^ m) x = x := by
    have aux : (z - z⁻¹) • x = (z • x - y) - (z⁻¹ • x - y) := by module
    have ee := congrArg (fun u => (A ^ m) u) aux
    change (A ^ m) _ = (A ^ m) _ at ee
    rw [map_smul, map_sub, e₁, e₂, ← aux] at ee
    exact (smul_right_injective V hzsub) ee
  have hfixy : (A ^ m) y = y := by
    rw [map_sub, map_smul, hfixx, sub_right_inj] at e₁
    exact e₁
  have hmA : A ^ m = 1 := by
    ext v
    let a := (2 * f v - c * g v) / (4 - c^2)
    let b := (2 * g v - c * f v) / (4 - c^2)
    let d := v - a • x - b • y
    have fd : f d = 0 := by
      simp only [d, map_sub, map_smul, hx, hf, smul_eq_mul]
      change f v - a * 2 - b * c = 0
      dsimp only [a, b]
      field_simp; ring
    have gd : g d = 0 := by
      simp only [d, map_sub, map_smul, hy, hg, smul_eq_mul]
      change g v - a * c - b * 2 = 0
      dsimp only [a, b]
      field_simp; ring
    have hdf : A d = d := by simp [A, LinearEquiv.mul_apply, Module.reflection_apply, fd, gd]
    have ed := epow d 1 (by simpa using hdf) m
    simp only [one_pow, one_smul] at ed
    have hv : v = d + a • x + b • y := by dsimp [d]; abel
    nth_rw 1 [hv]
    simp only [map_add, map_smul, hfixx, hfixy, ed]
    simpa using hv.symm
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hmA) ?_
  have ee := epow _ _ (eig z z⁻¹ hzz rfl) (orderOf A)
  rw [pow_orderOf_eq_one] at ee
  have hvec : z • x - y ≠ 0 := by
    intro hh
    have hh' : z • x + (-1 : K) • y = 0 := by simpa [sub_eq_add_neg] using hh
    exact hz0 (hlin _ _ hh').1
  have hp : (z ^ 2) ^ orderOf A = 1 := by
    apply smul_left_injective K hvec
    simpa using ee.symm
  rw [← pow_mul] at hp
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hz.dvd_of_pow_eq_one _ hp)

lemma fin_reflection_rep {n : ℕ} (M : CoxeterMatrix (Fin n)) :
    ∃ (G : Type) (_g : Group G) (_f : Finite G) (ρ : M.Group →* G),
      ∀ i j, 2 ≤ M i j → orderOf (ρ (M.simple i * M.simple j)) = M i j := by
  classical
  let L := 2 * (∏ i : Fin n, ∏ j : Fin n, (max 1 (M i j)))
  have hL : 1 < L := by
    have : 0 < ∏ i : Fin n, ∏ j : Fin n, (max 1 (M i j)) := by positivity
    dsimp [L]
    omega
  obtain ⟨p, hp, hr⟩ := roots L hL
  let V := Fin n → ZMod p
  let e (i : Fin n) : V := Pi.single i 1
  have root (m : ℕ) (hm : ∃ i j, m = M i j ∧ 2 ≤ m) : ∃ z : ZMod p, IsPrimitiveRoot z (2 * m) := by
    rcases hm with ⟨i, j, rfl, hm⟩
    refine hr _ (by omega) (Nat.mul_dvd_mul_left _ ?_)
    dsimp [L] at *
    have h₁ := Finset.dvd_prod_of_mem (fun j => max 1 (M i j)) (Finset.mem_univ j)
    rw [max_eq_right (by omega : 1 ≤ M i j)] at h₁
    exact h₁.trans (Finset.dvd_prod_of_mem (fun i => ∏ j, max 1 (M i j)) (Finset.mem_univ i))
  let z (m : ℕ) : ZMod p := if h : ∃ i j, m = M i j ∧ 2 ≤ m then (root m h).choose else 1
  have hz (i j : Fin n) (hm : 2 ≤ M i j) : IsPrimitiveRoot (z (M i j)) (2 * M i j) := by
    have h : ∃ i' j', M i j = M i' j' ∧ 2 ≤ M i j := ⟨i, j, rfl, hm⟩
    rw [show z (M i j) = (root (M i j) h).choose by dsimp only [z]; rw [dif_pos h]]
    exact (root (M i j) h).choose_spec
  let c (m : ℕ) : ZMod p := z m + (z m)⁻¹
  let f (i : Fin n) : Module.Dual (ZMod p) V := ∑ j : Fin n,
    (if i = j then 2 else c (M i j)) • LinearMap.proj j
  have fe (i j : Fin n) : f i (e j) = if i = j then 2 else c (M i j) := by
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    change (∑ b : Fin n, (if i = b then 2 else c (M i b)) * e j b) = _
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro b hb hbj
      simp [e, hbj]
    · simp
  have hd (i : Fin n) : f i (e i) = 2 := by simp [fe]
  let r (i : Fin n) : V ≃ₗ[ZMod p] V := Module.reflection (hd i)
  have rh (i j : Fin n) (hm : 2 ≤ M i j) : orderOf (r i * r j) = M i j := by
    have hij : i ≠ j := by intro hh; subst j; simp at hm
    refine reflection_pair (hd i) (hd j) ?_ hm (hz i j hm) ?_ ?_
    · intro a b h
      have h₁ := congrFun h i
      have h₂ := congrFun h j
      change a * e i i + b * e j i = 0 at h₁
      change a * e i j + b * e j j = 0 at h₂
      exact ⟨by simpa [e, Pi.single_apply, hij, Ne.symm hij] using h₁, by simpa [e, Pi.single_apply, hij, Ne.symm hij] using h₂⟩
    · rw [fe, if_neg hij]
    · rw [fe, if_neg hij.symm, M.symmetric j i]
  let cs := M.toCoxeterSystem
  have hr' : M.IsLiftable r := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [M.diagonal, pow_one]
      have he : (r i)⁻¹ = r i := Module.reflection_inv (hd i)
      exact he ▸ inv_mul_cancel (r i)
    by_cases hzero : M i j = 0
    · simp [hzero]
    have hnot := M.off_diagonal i j hij
    have hm : 2 ≤ M i j := by omega
    rw [← rh i j hm, pow_orderOf_eq_one]
  let ρ := cs.lift ⟨r, hr'⟩
  have hfin : Finite (V ≃ₗ[ZMod p] V) := Finite.of_injective (fun A : V ≃ₗ[ZMod p] V => (A : V → V)) DFunLike.coe_injective
  refine ⟨V ≃ₗ[ZMod p] V, inferInstance, hfin, ρ, ?_⟩
  intro i j hm
  change orderOf (cs.lift ⟨r, hr'⟩ (cs.simple i * cs.simple j)) = M i j
  simpa using rh i j hm

lemma infinite_reflections {n : ℕ} (M : CoxeterMatrix (Fin n)) [Infinite M.Group] :
    Infinite {t // M.toCoxeterSystem.IsReflection t} := by
  classical
  let cs := M.toCoxeterSystem
  apply not_finite_iff_infinite.mp
  intro hf
  let R := {t // cs.IsReflection t}
  have : Finite R := hf
  let _ := Fintype.ofFinite R
  let bound := Fintype.card R
  have hb (l : List (Fin n)) (hl : cs.IsReduced l) : l.length ≤ bound := by
    apply le_trans (Nat.le_of_eq (cs.length_leftInvSeq l).symm)
    let f (i : Fin (cs.leftInvSeq l).length) : R :=
      ⟨(cs.leftInvSeq l)[i.val], cs.isReflection_of_mem_leftInvSeq l (List.getElem_mem _)⟩
    have hi : Function.Injective f := by
      intro i j h
      apply Fin.ext
      have hh := congrArg Subtype.val h
      exact (List.Nodup.getElem_inj_iff hl.nodup_leftInvSeq).mp hh
    simpa using Fintype.card_le_of_injective f hi
  let G (x : Σ k : Fin (bound + 1), Fin k.val → Fin n) := cs.wordProd (List.ofFn x.2)
  apply Finite.false (Finite.of_surjective G ?_)
  intro w
  obtain ⟨l, hl, hw⟩ := cs.exists_isReduced w
  refine ⟨⟨⟨l.length, by have := hb l hl; omega⟩, fun i => l[i.val]⟩, ?_⟩
  simpa [G, List.ofFn_getElem] using hw.symm

lemma collision {n : ℕ} (M : CoxeterMatrix (Fin n)) [Infinite M.Group] {G : Type} [Group G] [Finite G]
    (ρ : M.Group →* G) : ∃ (i : Fin n) (t : M.Group),
      M.toCoxeterSystem.IsReflection t ∧ M.simple i ≠ t ∧ ρ (M.simple i) = ρ t := by
  let cs := M.toCoxeterSystem
  let R := {t // cs.IsReflection t}
  have : Infinite R := infinite_reflections M
  let f (x : R) := ρ x.val
  have hn : ¬ Function.Injective f := fun hi => (Finite.of_injective f hi).false
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hn
  obtain ⟨w, i, hw⟩ := a.property
  refine ⟨i, w⁻¹ * b.val * w, ?_, ?_, ?_⟩
  · simpa using b.property.conj w⁻¹
  · intro he
    apply hne
    apply Subtype.ext
    calc
      a.val = w * cs.simple i * w⁻¹ := hw
      _ = b.val := by rw [show cs.simple i = _ from he]; group
  · change ρ a.val = ρ b.val at hab
    have ht : w⁻¹ * a.val * w = cs.simple i := by rw [hw]; group
    calc
      ρ (cs.simple i) = ρ (w⁻¹ * a.val * w) := congrArg ρ ht.symm
      _ = ρ (w⁻¹ * b.val * w) := by simp only [map_mul, hab]

lemma slot {ι : Type*} (i j : ι) (m : ℕ) (he : Even m) :
    (alternatingWord i j (2 * m)).take m = alternatingWord i j m := by
  apply List.ext_getElem
  · simp; omega
  · intro k h₁ h₂
    have hk : k < m := by simpa using h₂
    rw [List.getElem_take, getElem_alternatingWord, getElem_alternatingWord]
    simp [parity_simps, he]
    all_goals omega

lemma slotOdd {ι : Type*} (i j : ι) (m : ℕ) (he : ¬ Even m) :
    (alternatingWord j i (2 * m)).take m = alternatingWord i j m := by
  apply List.ext_getElem
  · simp; omega
  · intro k h₁ h₂
    have hk : k < m := by simpa using h₂
    rw [List.getElem_take, getElem_alternatingWord, getElem_alternatingWord]
    · by_cases hh : Even k <;> simp [parity_simps, he, hh]
    all_goals omega

variable {ι W : Type*} [Group W] {M : CoxeterMatrix ι}

lemma evenSlot (cs : CoxeterSystem M W) (i j : ι) (m k : ℕ) (hk : k < m) :
    (cs.leftInvSeq (alternatingWord i j (2*m))).getD k 1 = (cs.simple i * cs.simple j)^k * cs.simple i := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), getElem_leftInvSeq_alternatingWord cs i j m k (by omega)]
  rw [prod_alternatingWord_eq_mul_pow]
  have he : ¬ Even (2*k+1) := by simp [parity_simps]
  rw [if_neg he, show (2 * k + 1) / 2 = k by omega]
  clear he hk
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ← mul_assoc]; rw [ih]

lemma seq (cs : CoxeterSystem M W) (i j : ι) (m : ℕ) :
    cs.leftInvSeq (alternatingWord i j m) =
      List.ofFn (fun k : Fin m => if Even m then (cs.simple i * cs.simple j)^k.val * cs.simple i
        else (cs.simple j * cs.simple i)^k.val * cs.simple j) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hkm : k < m := by simpa using hk
    rw [List.getElem_ofFn, ← List.getD_eq_getElem _ (1 : W) hk]
    by_cases hm : Even m
    · rw [if_pos hm, ← slot i j m hm, leftInvSeq_take]
      rw [List.getD_eq_getElem _ _ (by simpa [Nat.min_eq_left (by omega : m ≤ 2*m)] using hkm), List.getElem_take, ← List.getD_eq_getElem _ (1 : W)]
      exact evenSlot cs i j m k hkm
    · rw [if_neg hm, ← slotOdd i j m hm, leftInvSeq_take]
      rw [List.getD_eq_getElem _ _ (by simpa [Nat.min_eq_left (by omega : m ≤ 2*m)] using hkm), List.getElem_take, ← List.getD_eq_getElem _ (1 : W)]
      exact evenSlot cs j i m k hkm

lemma seq_rev (cs : CoxeterSystem M W) (i j : ι) :
    cs.leftInvSeq (braidWord M j i) = (cs.leftInvSeq (braidWord M i j)).reverse := by
  unfold braidWord
  rw [M.symmetric j i, seq, seq]
  set m := M i j
  have hmP := cs.simple_mul_simple_pow i j
  have hmP' := cs.simple_mul_simple_pow' i j
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hkm : k < m := by simpa using hk
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    have hp (a b : W) (ha : a * a = 1) (hb : b * b = 1) (hp : (a * b)^m = 1) :
        (b * a)^k * b = (a * b)^(m-1-k) * a := by
      have hi : (b*a) = (a*b)⁻¹ := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]
      have hh : (a*b)^(m-1-k) * (a*b)^(k+1) = 1 := by rw [← pow_add, show m-1-k+(k+1)=m by omega, hp]
      rw [eq_inv_of_mul_eq_one_left hh, pow_succ', mul_inv_rev]
      simp [mul_assoc, ha, ← inv_pow, ← hi]
    by_cases he : Even m
    · simp only [if_pos he]
      exact hp _ _ (cs.simple_mul_simple_self _) (cs.simple_mul_simple_self _) hmP
    · simp only [if_neg he]
      exact hp _ _ (cs.simple_mul_simple_self _) (cs.simple_mul_simple_self _) hmP'

abbrev FG := FreeGroup Bool

def label [DecidableEq W] (r t : W) (w : W) : FG :=
  if w = r then FreeGroup.of false else if w = t then FreeGroup.of true else 1

lemma braid_label_comm {G : Type*} [Group G] [DecidableEq W] (cs : CoxeterSystem M W) (ρ : W →* G)
    (hρ : ∀ i j, 2 ≤ M i j → orderOf (ρ (cs.simple i * cs.simple j)) = M i j)
    (r t : W) (hrt : ρ r = ρ t) (w : W) (i j : ι) (hm : 2 ≤ M i j) :
    ((cs.leftInvSeq (braidWord M i j)).map (fun u => label r t (w*u*w⁻¹))).Pairwise Commute := by
  classical
  have hinj : Set.InjOn ρ {u | u ∈ cs.leftInvSeq (braidWord M i j)} := by
    intro u hu v hv huv
    change u ∈ cs.leftInvSeq (alternatingWord i j (M i j)) at hu
    change v ∈ cs.leftInvSeq (alternatingWord i j (M i j)) at hv
    rw [seq] at hu hv
    have hp (a b : ι) (hord : orderOf (ρ (cs.simple a * cs.simple b)) = M i j) :
        Function.Injective (fun k : Fin (M i j) => ρ ((cs.simple a * cs.simple b)^k.val * cs.simple a)) := by
      intro k l h
      simp only [map_mul, map_pow, mul_left_inj] at h
      have hh := pow_inj_mod.mp h
      rw [← map_mul, hord, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] at hh
      exact Fin.ext hh
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hv
    by_cases he : Even (M i j)
    · simp only [if_pos he] at huv ⊢
      have h := hp i j (hρ i j hm) huv
      rw [h]
    · simp only [if_neg he] at huv ⊢
      have hj := M.symmetric j i
      have h := hp j i ((hρ j i (hj.symm ▸ hm)).trans hj) huv
      rw [h]
  have hc (a b : W) (ha : a ∈ cs.leftInvSeq (braidWord M i j)) (hb : b ∈ cs.leftInvSeq (braidWord M i j)) :
      Commute (label r t (w*a*w⁻¹)) (label r t (w*b*w⁻¹)) := by
    have h (u v : W) (hu : u ∈ cs.leftInvSeq (braidWord M i j))
        (hv : v ∈ cs.leftInvSeq (braidWord M i j)) (h₁ : w*u*w⁻¹ = r) (h₂ : w*v*w⁻¹ = t) : u = v := by
      apply hinj hu hv
      have he : ρ (w*u*w⁻¹) = ρ (w*v*w⁻¹) := by rw [h₁, h₂, hrt]
      simpa only [map_mul, mul_left_inj, mul_right_inj] using he
    by_cases h₁ : w*a*w⁻¹ = r <;> by_cases h₂ : w*b*w⁻¹ = r <;>
      by_cases h₃ : w*a*w⁻¹ = t <;> by_cases h₄ : w*b*w⁻¹ = t <;>
      simp only [label, h₁, h₂, h₃, h₄, if_true, if_false]
    all_goals first | exact Commute.refl _ | exact Commute.one_left _ | exact Commute.one_right _ |
      exact (h₂ ((h a b ha hb h₁ h₄) ▸ h₁)).elim | exact (h₁ ((h b a hb ha h₂ h₃) ▸ h₂)).elim
  rw [List.pairwise_iff_getElem]
  intros
  simp only [List.getElem_map]
  apply hc <;> apply List.getElem_mem

def shift (W F : Type*) [Group W] [Group F] : W →* MulAut (W → F) where
  toFun w :=
    { toFun := fun f u => f (u * w)
      invFun := fun f u => f (u * w⁻¹)
      left_inv := by intro f; funext u; simp [mul_assoc]
      right_inv := by intro f; funext u; simp [mul_assoc]
      map_mul' := by intros; rfl }
  map_one' := by ext f u; change f (u * 1) = f u; simp
  map_mul' w z := by ext f u; change f (u * (w * z)) = f (u * w * z); rw [mul_assoc]

abbrev Track (W F : Type*) [Group W] [Group F] := SemidirectProduct (W → F) W (shift W F)

@[simp] lemma track_mul {W F : Type*} [Group W] [Group F] (a b : Track W F) (w : W) :
    (a * b).left w = a.left w * b.left (w * a.right) := rfl
@[simp] lemma track_inv {W F : Type*} [Group W] [Group F] (a : Track W F) (w : W) :
    a⁻¹.left w = (a.left (w * a.right⁻¹))⁻¹ := rfl

abbrev agen (M : CoxeterMatrix ι) (i : ι) : ArtinGroup M := PresentedGroup.of i

def trackGen {F : Type*} [Group F] (cs : CoxeterSystem M W) (label : W → F) (i : ι) : Track W F :=
  ⟨fun w => label (w * cs.simple i * w⁻¹), cs.simple i⟩

lemma lift_artin {G : Type*} [Group G] (M : CoxeterMatrix ι) (f : ι → G)
    (hf : ∀ i j, 2 ≤ M i j → ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod) :
    ∃ φ : ArtinGroup M →* G, ∀ i, φ (agen M i) = f i := by
  have hr (r : FreeGroup ι) (hh : r ∈ artinRelators M) : FreeGroup.lift f r = 1 := by
    rcases hh with ⟨i, j, hlen, rfl⟩
    simp only [length_alternatingWord] at hlen
    rw [map_mul, map_inv, ← List.prod_hom, ← List.prod_hom]
    simpa [Function.comp_def] using mul_inv_eq_one.mpr (hf i j hlen)
  exact ⟨PresentedGroup.toGroup hr, fun _ => PresentedGroup.toGroup.of hr⟩

lemma track_word {F : Type*} [Group F] (cs : CoxeterSystem M W) (label : W → F) (l : List ι) (w : W) :
    ((l.map (trackGen cs label)).prod).left w =
      ((cs.leftInvSeq l).map (fun x => label (w * x * w⁻¹))).prod := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, track_mul, leftInvSeq, List.map_map, ih]
    change label (w * cs.simple i * w⁻¹) * _ = label (w * cs.simple i * w⁻¹) * _
    congr 1
    apply congrArg List.prod
    apply List.map_congr_left
    intro a ha
    change label ((w * cs.simple i) * a * (w * cs.simple i)⁻¹) =
      label (w * (cs.simple i * a * (cs.simple i)⁻¹) * w⁻¹)
    congr 1
    group

lemma track_word_right {F : Type*} [Group F] (cs : CoxeterSystem M W) (label : W → F) (l : List ι) :
    ((l.map (trackGen cs label)).prod).right = cs.wordProd l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [trackGen, ih, wordProd_cons]

lemma construct_track {G : Type*} [Group G] [DecidableEq W] (cs : CoxeterSystem M W) (ρ : W →* G)
    (hρ : ∀ i j, 2 ≤ M i j → orderOf (ρ (cs.simple i * cs.simple j)) = M i j)
    (r t : W) (hrt : ρ r = ρ t) :
    ∃ φ : ArtinGroup M →* Track W FG, ∀ i, φ (agen M i) = trackGen cs (label r t) i := by
  apply lift_artin
  intro i j h
  apply SemidirectProduct.ext
  · funext w
    rw [track_word, track_word, seq_rev cs i j, List.map_reverse]
    exact (List.reverse_perm _).symm.prod_eq' (braid_label_comm cs ρ hρ r t hrt w i j h)
  · simp only [track_word_right, wordProd_braidWord_eq cs i j]

def Signed (x : FG) (b : Bool) : Prop := ∀ a ∈ x.toWord, a.2 = b

lemma signed_mul {x y : FG} {b : Bool} (hx : Signed x b) (hy : Signed y b) : Signed (x*y) b := by
  intro a ha
  have := (FreeGroup.toWord_mul_sublist x y).subset ha
  rcases List.mem_append.mp this with h | h
  · exact hx a h
  · exact hy a h

lemma signed_inv {x : FG} {b : Bool} (hx : Signed x b) : Signed x⁻¹ (!b) := by
  intro a ha
  rw [FreeGroup.toWord_inv] at ha
  simp only [FreeGroup.invRev, List.mem_map, List.mem_reverse] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  simp [hx c hc]

lemma signed_one (b : Bool) : Signed 1 b := by simp [Signed]
lemma signed_gen (a : Bool) : Signed (FreeGroup.of a) true := by simp [Signed]

lemma signs_bound (l : List FG) (hl : ∀ a ∈ l, ∃ b, Signed a b)
    (s : List Bool) (hs : s.IsChain (· ≠ ·))
    (hsub : s.Sublist (l.prod.toWord.map Prod.snd)) : s.length ≤ l.length := by
  induction l generalizing s with
  | nil => simpa using hsub.length_le
  | cons a l ih =>
    have hh := hsub.trans ((FreeGroup.toWord_mul_sublist a l.prod).map Prod.snd)
    rw [List.map_append] at hh
    obtain ⟨x, y, rfl, hx, hy⟩ := List.sublist_append_iff.mp hh
    obtain ⟨b, hb⟩ := hl a (by simp)
    have hxl (v : Bool) (hv : v ∈ x) : v = b := by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (hx.subset hv)
      exact hb t ht
    have hlen : x.length ≤ 1 := by
      have hxc := hs.left_of_append
      rcases x with _ | ⟨v, _ | ⟨z, t⟩⟩
      · simp
      · simp
      · have hn : v ≠ z := by simpa using hxc.rel
        exact (hn ((hxl v (by simp)).trans (hxl z (by simp)).symm)).elim
    have hh' := ih (fun a ha => hl a (by simp [ha])) y hs.right_of_append hy
    simp only [List.length_append, List.length_cons]
    omega

def zLetters : ℕ → List (Bool × Bool)
  | 0 => []
  | k+1 => (false,true) :: (false,true) :: (true,false) :: (true,false) :: zLetters k

def zSigns : ℕ → List Bool
  | 0 => []
  | k+1 => true :: false :: zSigns k

lemma zLetters_reduce (k : ℕ) : FreeGroup.reduce (zLetters k) = zLetters k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [zLetters]
    simp only [FreeGroup.reduce.cons, ih]
    cases k <;> rfl

lemma zLetters_mk (k : ℕ) : FreeGroup.mk (zLetters k) =
    ((FreeGroup.of false)^2 * ((FreeGroup.of true)^2)⁻¹)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [zLetters, pow_succ', ← ih, show (false,true) :: (false,true) :: (true,false) :: (true,false) :: zLetters k =
      [(false,true),(false,true),(true,false),(true,false)] ++ zLetters k from rfl, ← FreeGroup.mul_mk]
    congr 1

lemma zSigns_len (k : ℕ) : (zSigns k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zSigns, ih]; omega

lemma zSigns_chain (k : ℕ) : (zSigns k).IsChain (· ≠ ·) := by
  induction k with
  | zero => simp [zSigns]
  | succ k ih => cases k <;> simp_all [zSigns, List.isChain_cons_cons]

lemma zSigns_sub (k : ℕ) : (zSigns k).Sublist ((zLetters k).map Prod.snd) := by
  induction k with
  | zero => simp [zSigns]
  | succ k ih =>
    simp only [zSigns, zLetters, List.map_cons]
    exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ ih)))

lemma far_word (k : ℕ) (l : List FG) (hl : ∀ a ∈ l, ∃ b, Signed a b)
    (hp : l.prod = ((FreeGroup.of false)^2 * ((FreeGroup.of true)^2)⁻¹)^k) : 2*k ≤ l.length := by
  rw [← zSigns_len]
  apply signs_bound l hl _ (zSigns_chain k)
  rw [hp, ← zLetters_mk, FreeGroup.toWord_mk, zLetters_reduce]
  exact zSigns_sub k

lemma positive_trace [DecidableEq W] (cs : CoxeterSystem M W) (r t : W)
    (φ : ArtinGroup M →* Track W FG)
    (hφ : ∀ i, φ (agen M i) = trackGen cs (label r t) i)
    (a : ArtinGroup M) (ha : a ∈ positiveMonoid M) (w : W) : Signed ((φ a).left w) true := by
  revert w
  unfold positiveMonoid at ha
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩
    intro w
    rw [hφ]
    change Signed (label r t _) true
    unfold label
    split_ifs <;> first | apply signed_one | apply signed_gen
  | one => intro w; simpa using signed_one true
  | mul a b _ _ ha hb => intro w; rw [map_mul, track_mul]; exact signed_mul (ha _) (hb _)

lemma list_trace [DecidableEq W] (cs : CoxeterSystem M W) (r t : W)
    (φ : ArtinGroup M →* Track W FG) (hφ : ∀ i, φ (agen M i) = trackGen cs (label r t) i)
    (l : List (ArtinGroup M)) (hl : ∀ a ∈ l, a ∈ positiveMonoid M ∨ a⁻¹ ∈ positiveMonoid M) (w : W) :
    ∃ q : List FG, q.length = l.length ∧ q.prod = (φ l.prod).left w ∧ ∀ a ∈ q, ∃ b, Signed a b := by
  induction l generalizing w with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨q, hql, hqp, hq⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (w * (φ a).right)
    refine ⟨(φ a).left w :: q, by simp [hql], by simp [hqp], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases hl a (by simp) with hp | hn
      · exact ⟨true, positive_trace cs r t φ hφ a hp w⟩
      · refine ⟨false, ?_⟩
        have h := positive_trace cs r t φ hφ a⁻¹ hn (w * (φ a).right)
        have hh := signed_inv h
        simpa [map_inv, mul_assoc] using hh
    · exact hq x hx

lemma first_trace (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    ∃ (l : List ι) (i : ι), t ∉ cs.leftInvSeq l ∧ t = cs.wordProd l * cs.simple i * (cs.wordProd l)⁻¹ := by
  classical
  have h : ∃ k, ∃ l : List ι, l.length = k ∧ t ∈ cs.leftInvSeq l := by
    obtain ⟨w, i, hw⟩ := ht
    obtain ⟨l, hl⟩ := cs.wordProd_surjective w
    refine ⟨(l.concat i).length, l.concat i, rfl, ?_⟩
    rw [leftInvSeq_concat, hl, ← hw]
    simp
  obtain ⟨s, hlen, hs⟩ := Nat.find_spec h
  induction s using List.reverseRecOn with
  | nil => simp at hs
  | append_singleton l i ih =>
    rw [← List.concat_eq_append, cs.leftInvSeq_concat, List.concat_eq_append, List.mem_append] at hs
    have hn : t ∉ cs.leftInvSeq l := by
      intro hh
      apply (Nat.find_min h (m := l.length) (by simp at hlen; omega))
      exact ⟨l, rfl, hh⟩
    exact ⟨l, i, hn, (List.mem_singleton.mp (hs.resolve_left hn))⟩

lemma traceWitness [DecidableEq W] (cs : CoxeterSystem M W) (i : ι) (t : W)
    (ht : cs.IsReflection t) (hne : cs.simple i ≠ t)
    (φ : ArtinGroup M →* Track W FG)
    (hφ : ∀ j, φ (agen M j) = trackGen cs (label (cs.simple i) t) j)
    (k : ℕ) : ∃ (g : ArtinGroup M) (b : FG), Signed b true ∧
      b⁻¹ * (φ g).left 1 * b = ((FreeGroup.of false)^2 * ((FreeGroup.of true)^2)⁻¹)^k := by
  let r := cs.simple i
  let x : FG := FreeGroup.of false
  let y : FG := FreeGroup.of true
  obtain ⟨l, j, hnt, hj⟩ := first_trace cs ht
  let c : ArtinGroup M := (l.map (agen M)).prod
  let A := agen M i ^ 2
  let B := c * agen M j ^ 2 * c⁻¹
  have hc : φ c = (l.map (trackGen cs (label r t))).prod := by
    rw [show φ c = (l.map (φ ∘ agen M)).prod by
      simpa only [List.map_map] using (List.prod_hom (l.map (agen M)) φ).symm]
    simp [Function.comp_def, hφ, r]
  let b := (φ c).left 1
  have br : (φ c).right = cs.wordProd l := by rw [hc, track_word_right]
  have bp : b ∈ Submonoid.powers x := by
    change (φ c).left 1 ∈ Submonoid.powers x
    rw [hc, track_word]
    apply list_prod_mem
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    by_cases h : u = r
    · simp [label, h, x]
    · simp [label, h, show u ≠ t from fun hh => hnt (hh ▸ hu)]
  have bpos : Signed b true := by
    obtain ⟨m, hm⟩ := bp
    change x^m = b at hm
    rw [← hm]
    clear hm
    induction m with
    | zero => exact signed_one true
    | succ m ih => rw [pow_succ]; exact signed_mul ih (signed_gen false)
  have bcomm : Commute b (x ^ 2) := by
    obtain ⟨m, hm⟩ := bp
    rw [← hm]
    exact Commute.pow_pow (Commute.refl x) _ _
  have square (j : ι) (w : W) : (φ (agen M j ^ 2)).left w = (label r t (w * cs.simple j * w⁻¹))^2 := by
    rw [map_pow, pow_two, hφ, track_mul, pow_two]
    simp only [trackGen]
    have hh : (w * cs.simple j) * cs.simple j * (w * cs.simple j)⁻¹ = w * cs.simple j * w⁻¹ := by simp [mul_assoc]
    rw [hh]
  have squareR (j : ι) : (φ (agen M j ^ 2)).right = 1 := by
    rw [map_pow, pow_two, hφ, SemidirectProduct.mul_right]
    exact cs.simple_mul_simple_self j
  have aL : (φ A).left 1 = x^2 := by
    change (φ (agen M i ^ 2)).left 1 = _
    rw [square]
    simp [label, r, x]
  have aR : (φ A).right = 1 := squareR i
  have bL : (φ B).left 1 = b * y^2 * b⁻¹ := by
    have hh : label r t (cs.wordProd l * cs.simple j * (cs.wordProd l)⁻¹) = y := by
      rw [← hj]; simp [label, r, hne.symm, y]
    simp only [B, map_mul, map_inv, track_mul, track_inv, SemidirectProduct.mul_right, squareR,
      one_mul, mul_one, square, br, hh, mul_inv_cancel, b]
  have bR : (φ B).right = 1 := by simp only [B, map_mul, map_inv, SemidirectProduct.mul_right, SemidirectProduct.inv_right, squareR, mul_one, mul_inv_cancel]
  have hP (u : Track W FG) (hu : u.right = 1) (m : ℕ) : (u ^ m).left 1 = (u.left 1)^m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', track_mul, hu, mul_one, ih, pow_succ']
  refine ⟨(A * B⁻¹)^k, b, bpos, ?_⟩
  rw [map_pow, hP _ (by simp [aR, bR]), map_mul, map_inv, track_mul, track_inv, aL, aR]
  simp only [bR, inv_one, mul_one, bL, mul_inv_rev, inv_inv]
  change b⁻¹ * (x^2 * (b * ((y^2)⁻¹ * b⁻¹)))^k * b = (x^2 * (y^2)⁻¹)^k
  have hh : x^2 * (b * ((y^2)⁻¹ * b⁻¹)) = b * (x^2 * (y^2)⁻¹) * b⁻¹ := by
    rw [← mul_assoc (x^2) b, bcomm.eq.symm]; simp [mul_assoc]
  rw [hh, conj_pow]
  group

end OMA.ArtinProof

open OMA.ArtinProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09504.main := by
  classical
  intro n M h N
  obtain ⟨G, hg, hf, ρ, hρ⟩ := fin_reflection_rep M
  obtain ⟨i, t, ht, hne, he⟩ := collision M ρ
  let cs := M.toCoxeterSystem
  obtain ⟨φ, hφ⟩ := construct_track cs ρ hρ (cs.simple i) t he
  obtain ⟨g, b, hb, hgb⟩ := traceWitness cs i t ht hne φ hφ (N+2)
  refine ⟨g, ?_⟩
  rintro ⟨l, hl, hs, hlg⟩
  obtain ⟨q, hq, hp, hqsign⟩ := list_trace cs (cs.simple i) t φ hφ l hs 1
  let u := b⁻¹ :: (q ++ [b])
  have hu : u.prod = ((FreeGroup.of false)^2 * ((FreeGroup.of true)^2)⁻¹)^(N+2) := by
    simpa [u, hp, hlg, mul_assoc] using hgb
  have hus : ∀ a ∈ u, ∃ b, Signed a b := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨false, signed_inv hb⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact hqsign a ha
      · obtain rfl := List.mem_singleton.mp ha
        exact ⟨true, hb⟩
  have hL := far_word (N+2) u hus hu
  simp [u, hq] at hL
  omega
