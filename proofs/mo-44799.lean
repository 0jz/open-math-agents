import OMAStatements.S_mo_44799
import Mathlib

namespace OMA.P44799

lemma prod_add {R : Type*} [Ring R] : ∀ (r : ℕ) (f g h : Fin r → R) (p : Fin r),
    (∀ i, i ≠ p → f i = h i ∧ g i = h i) → h p = f p + g p →
    (List.ofFn h).prod = (List.ofFn f).prod + (List.ofFn g).prod := by
  intro r
  induction r with
  | zero => intro f g h p; exact p.elim0
  | succ m ih =>
    intro f g h p hne hp
    simp only [List.ofFn_succ, List.prod_cons]
    cases p using Fin.cases with
    | zero =>
      have e1 : (fun i : Fin m => f i.succ) = fun i => h i.succ :=
        funext fun i => (hne i.succ (Fin.succ_ne_zero i)).1
      have e2 : (fun i : Fin m => g i.succ) = fun i => h i.succ :=
        funext fun i => (hne i.succ (Fin.succ_ne_zero i)).2
      rw [e1, e2, hp, add_mul]
    | succ q =>
      have h0 := hne 0 (Fin.succ_ne_zero q).symm
      rw [h0.1, h0.2, ← mul_add]
      congr 1
      apply ih _ _ _ q
      · intro i hi
        exact hne i.succ (fun h' => hi (Fin.succ_injective _ h'))
      · exact hp

lemma prod_swap {R : Type*} [Ring R] : ∀ (r : ℕ) (f : Fin r → R) (p : ℕ) (hp : p + 1 < r),
    Commute (f ⟨p, by omega⟩) (f ⟨p + 1, hp⟩) →
    (List.ofFn (f ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩)).prod = (List.ofFn f).prod := by
  intro r
  induction r with
  | zero => intro f p hp; omega
  | succ m ih =>
    intro f p hp hc
    cases m with
    | zero => omega
    | succ m =>
      rcases p with _ | p
      · simp only [List.ofFn_succ, List.prod_cons, Function.comp_apply]
        have a0 : Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, hp⟩ 0 = 1 := by
          rw [show (0 : Fin (m + 2)) = ⟨0, by omega⟩ from rfl, Equiv.swap_apply_left]; rfl
        have a1 : Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, hp⟩ (Fin.succ 0) = 0 := by
          rw [show (Fin.succ 0 : Fin (m + 2)) = ⟨0 + 1, hp⟩ from rfl, Equiv.swap_apply_right]; rfl
        have a2 : ∀ i : Fin m, Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, hp⟩
            i.succ.succ = i.succ.succ := by
          intro i
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; have := congrArg Fin.val h; simp at this
          · intro h; have := congrArg Fin.val h; simp at this
        rw [a0, a1]
        simp only [a2]
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        exact hc.eq.symm
      · simp only [List.ofFn_succ (n := m + 1), List.prod_cons, Function.comp_apply]
        have a0 : Equiv.swap (⟨p + 1, by omega⟩ : Fin (m + 2)) ⟨p + 1 + 1, hp⟩ 0 = 0 := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; have := congrArg Fin.val h; simp at this
          · intro h; have := congrArg Fin.val h; simp at this
        rw [a0]
        congr 1
        have hp' : p + 1 < m + 1 := by omega
        have := ih (fun i => f i.succ) p hp' hc
        rw [← this]
        congr 1
        apply List.ofFn_inj.mpr
        funext i
        simp only [Function.comp_apply]
        congr 1
        rw [← Function.Injective.swap_apply (Fin.succ_injective _)]
        rfl

/-- partner position -/
def partner (r : ℕ) (hr : Even r) (p : Fin r) : Fin r :=
  if h : p.val % 2 = 0 then ⟨p.val + 1, by obtain ⟨k, hk⟩ := hr; have := p.isLt; omega⟩
  else ⟨p.val - 1, by have := p.isLt; omega⟩

lemma partner_ne (r : ℕ) (hr : Even r) (p : Fin r) : partner r hr p ≠ p := by
  unfold partner
  split_ifs with h
  · intro e; have := congrArg Fin.val e; simp at this
  · intro e; have := congrArg Fin.val e; simp at this; omega

lemma partner_partner (r : ℕ) (hr : Even r) (p : Fin r) :
    partner r hr (partner r hr p) = p := by
  unfold partner
  split_ifs with h1 h2 h2 <;> (try simp at h2) <;> ext <;> simp <;> omega

lemma prod_swap_partner {R : Type*} [Ring R] (r : ℕ) (hr : Even r) (f : Fin r → R) (p : Fin r)
    (hc : ∀ i, Commute (f p) (f i)) :
    (List.ofFn (f ∘ Equiv.swap p (partner r hr p))).prod = (List.ofFn f).prod := by
  unfold partner
  split_ifs with h
  · have hp : p.val + 1 < r := by obtain ⟨k, hk⟩ := hr; have := p.isLt; omega
    have := prod_swap r f p.val hp (hc _)
    exact this
  · have hp : p.val - 1 + 1 < r := by have := p.isLt; omega
    have e : p = ⟨p.val - 1 + 1, hp⟩ := by ext; simp; omega
    have := prod_swap r f (p.val - 1) hp (by rw [← e]; exact (hc _).symm)
    rw [Equiv.swap_comm]
    convert this using 4
    rw [← e]

lemma sum_zero {R : Type*} [Ring R] (r : ℕ) (hr : Even r) (x : Fin r → R) (j : Fin r)
    (hc : ∀ i, Commute (x j) (x i)) : OMA.S_mo_44799.stdPoly x = 0 := by
  unfold OMA.S_mo_44799.stdPoly
  let g : Equiv.Perm (Fin r) → Equiv.Perm (Fin r) := fun σ =>
    σ * Equiv.swap (σ⁻¹ j) (partner r hr (σ⁻¹ j))
  have ginv : ∀ σ, (g σ)⁻¹ j = partner r hr (σ⁻¹ j) := by
    intro σ
    simp only [g, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply Finset.sum_involution (fun σ _ => g σ)
  · intro σ _
    have hs : Equiv.Perm.sign (g σ) = - Equiv.Perm.sign σ := by
      simp only [g, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (partner_ne r hr _).symm]
      simp
    have hprod : (List.ofFn fun i => x (g σ i)).prod = (List.ofFn fun i => x (σ i)).prod := by
      have := prod_swap_partner r hr (fun i => x (σ i)) (σ⁻¹ j) (by
        intro i; show Commute (x (σ (σ⁻¹ j))) _
        rw [show σ (σ⁻¹ j) = j from by simp]; exact hc _)
      rw [← this]
      rfl
    rw [hs, hprod, Units.val_neg, neg_smul, add_neg_cancel]
  · intro σ _ _ h
    have := congrArg (fun τ => τ⁻¹ j) h
    simp only [ginv] at this
    exact partner_ne r hr _ this
  · intro σ _; exact Finset.mem_univ _
  · intro σ _
    show g (g σ) = σ
    simp only [g]
    rw [show (σ * Equiv.swap (σ⁻¹ j) (partner r hr (σ⁻¹ j)))⁻¹ j = partner r hr (σ⁻¹ j) from
      ginv σ, partner_partner, mul_assoc, Equiv.swap_comm, Equiv.swap_mul_self, mul_one]

lemma add_slot {R : Type*} [Ring R] (r : ℕ) (hr : Even r) (x : Fin r → R) (j : Fin r) (c : R)
    (hc : ∀ y : R, Commute c y) :
    OMA.S_mo_44799.stdPoly (Function.update x j (x j + c)) = OMA.S_mo_44799.stdPoly x := by
  have h0 := sum_zero r hr (Function.update x j c) j (by
    intro i; rw [Function.update_self]; exact hc _)
  suffices H : OMA.S_mo_44799.stdPoly (Function.update x j (x j + c)) =
      OMA.S_mo_44799.stdPoly x + OMA.S_mo_44799.stdPoly (Function.update x j c) by
    rw [H, h0, add_zero]
  unfold OMA.S_mo_44799.stdPoly
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← smul_add]
  congr 1
  apply prod_add r _ _ _ (σ⁻¹ j)
  · intro i hi
    have : σ i ≠ j := by intro e; apply hi; rw [← e]; simp
    simp [Function.update_of_ne this]
  · simp

end OMA.P44799

open OMA.P44799 in
theorem OMA.solution : type_of% @OMA.S_mo_44799.main := by
  intro k _ n r hr A α
  let y : ℕ → Fin r → Matrix (Fin n) (Fin n) k := fun m i =>
    A i + if i.val < m then α i • (1 : Matrix (Fin n) (Fin n) k) else 0
  have hstep : ∀ m, OMA.S_mo_44799.stdPoly (y m) = OMA.S_mo_44799.stdPoly A := by
    intro m
    induction m with
    | zero =>
      congr 1; funext i; simp [y]
    | succ m ih =>
      by_cases hm : m < r
      · have e : y (m + 1) = Function.update (y m) ⟨m, hm⟩
            (y m ⟨m, hm⟩ + α ⟨m, hm⟩ • (1 : Matrix (Fin n) (Fin n) k)) := by
          funext i
          by_cases hi : i = ⟨m, hm⟩
          · subst hi; simp [y]
          · rw [Function.update_of_ne hi]
            have : i.val ≠ m := fun h => hi (Fin.ext h)
            simp only [y]
            congr 1
            by_cases h1 : i.val < m
            · rw [if_pos h1, if_pos (by omega)]
            · rw [if_neg h1, if_neg (by omega)]
        rw [e, add_slot r hr _ _ _ (fun z => by
          exact (Commute.one_left z).smul_left _), ih]
      · have e : y (m + 1) = y m := by
          funext i; simp only [y]
          have := i.isLt
          rw [if_pos (by omega), if_pos (by omega)]
        rw [e, ih]
  have := hstep r
  convert this using 2
  funext i; simp [y, i.isLt]
