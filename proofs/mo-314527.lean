import OMAStatements.S_mo_314527
import Mathlib

namespace OMA.W262g
open OMA.S_mo_314527
open scoped BigOperators

def rl {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pair n) : Pair n :=
  ⟨p.val.map σ, by
    have := p.property
    rwa [Sym2.isDiag_map σ.injective]⟩

lemma rel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : Pair n) :
    rl (σ * τ) p = rl σ (rl τ p) := by
  apply Subtype.ext
  simp only [rl, Sym2.map_map]
  rfl

lemma rel_one {n : ℕ} (p : Pair n) : rl 1 p = p := by
  apply Subtype.ext
  simp [rl]

def relE {n : ℕ} (σ : Equiv.Perm (Fin n)) : Pair n ≃ Pair n where
  toFun := rl σ
  invFun := rl σ⁻¹
  left_inv p := by rw [← rel_mul, inv_mul_cancel, rel_one]
  right_inv p := by rw [← rel_mul, mul_inv_cancel, rel_one]

lemma rel_trans {n : ℕ} (p q : Pair n) : ∃ τ : Equiv.Perm (Fin n), rl τ p = q := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  induction p using Sym2.ind with
  | _ a b =>
  induction q using Sym2.ind with
  | _ a' b' =>
  have hab : a ≠ b := by simpa using hp
  have hab' : a' ≠ b' := by simpa using hq
  refine ⟨Equiv.swap (Equiv.swap a a' b) b' * Equiv.swap a a', ?_⟩
  apply Subtype.ext
  have h1 : Equiv.swap a a' b ≠ a' := by
    intro h
    have := (Equiv.swap a a').injective (h.trans (Equiv.swap_apply_left a a').symm)
    exact hab this.symm
  simp only [rl, Sym2.map_mk, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) hab']

lemma S_const {n : ℕ} (R : Pair n → ℝ) (p q : Pair n) :
    ∑ σ : Equiv.Perm (Fin n), R (rl σ p) = ∑ σ : Equiv.Perm (Fin n), R (rl σ q) := by
  obtain ⟨τ, rfl⟩ := rel_trans p q
  rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ => R (rl σ p))]
  apply Finset.sum_congr rfl
  intro σ _
  simp [rel_mul]

lemma avg {n : ℕ} (F R : Pair n → ℝ) (p₀ : Pair n) :
    expectedRevenue F R = (∑ p, F p) * (∑ p, R p) / (Fintype.card (Pair n) : ℝ) := by
  have hc : (0:ℝ) < Fintype.card (Pair n) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨p₀⟩
  have hf : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨1⟩
  have h1 : (Fintype.card (Pair n) : ℝ) * ∑ σ : Equiv.Perm (Fin n), R (rl σ p₀) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ p, R p := by
    have e1 : ∑ p : Pair n, ∑ σ : Equiv.Perm (Fin n), R (rl σ p) =
        (Fintype.card (Pair n) : ℝ) * ∑ σ : Equiv.Perm (Fin n), R (rl σ p₀) := by
      rw [Finset.sum_congr rfl (fun p _ => S_const R p p₀)]
      simp [Finset.sum_const, Finset.card_univ]
    have e2 : ∑ p : Pair n, ∑ σ : Equiv.Perm (Fin n), R (rl σ p) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ p, R p := by
      have hσ : ∀ σ : Equiv.Perm (Fin n), ∑ p, R (rl σ p) = ∑ p, R p :=
        fun σ => Equiv.sum_comp (relE σ) R
      rw [Finset.sum_comm]
      simp only [hσ]
      simp [Finset.sum_const, Finset.card_univ]
    rw [← e1, e2]
  show (∑ σ : Equiv.Perm (Fin n), ∑ p : Pair n, F p * R (rl σ p)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = _
  have h2 : ∑ σ : Equiv.Perm (Fin n), ∑ p : Pair n, F p * R (rl σ p) =
      (∑ p, F p) * ∑ σ : Equiv.Perm (Fin n), R (rl σ p₀) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.mul_sum, S_const R p p₀]
  rw [h2, div_eq_div_iff hf.ne' hc.ne']
  calc ((∑ p, F p) * ∑ σ : Equiv.Perm (Fin n), R (rl σ p₀)) * (Fintype.card (Pair n) : ℝ)
      = (∑ p, F p) * ((Fintype.card (Pair n) : ℝ) *
          ∑ σ : Equiv.Perm (Fin n), R (rl σ p₀)) := by ring
    _ = _ := by rw [h1]; ring

lemma card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  have h := Sym2.card_subtype_not_diag (α := Fin n)
  rw [Fintype.card_fin] at h
  rw [← h]

lemma sum_edge {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ p : Pair n, edgeIndicator G p = (G.edgeSet.ncard : ℝ) := by
  classical
  have h1 : ∀ p : Pair n, edgeIndicator G p = if p.val ∈ G.edgeSet then 1 else 0 := by
    intro p; unfold edgeIndicator; congr
  simp only [h1]
  rw [Finset.sum_boole]
  congr 1
  have h2 : G.edgeSet = Subtype.val '' {p : Pair n | p.val ∈ G.edgeSet} := by
    ext e
    constructor
    · intro he
      exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp
  have h3 : (Subtype.val '' {p : Pair n | p.val ∈ G.edgeSet}).ncard =
      {p : Pair n | p.val ∈ G.edgeSet}.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  rw [← h2] at h3
  rw [h3, Set.ncard_eq_toFinset_card']
  congr 1
  ext p
  simp

lemma sum_rev {n k : ℕ} (c : Fin n → Fin k) :
    ∑ p : Pair n, edgeRevenue c p =
      2 * (∑ p : Pair n, monoIndicator c p) - (Fintype.card (Pair n) : ℝ) := by
  simp [edgeRevenue, Finset.sum_sub_distrib, Finset.mul_sum, Finset.card_univ]

lemma part1 (n k : ℕ) (hk : 0 < k) (i : Fin k) :
    Fintype.card {x : Fin n // color hk x = i} = n / k + if i.val < n % k then 1 else 0 := by
  have h := Nat.count_modEq_card (b := n) hk i.val
  rw [Nat.mod_eq_of_lt i.isLt] at h
  rw [← h, Nat.count_eq_card_filter_range, Fintype.card_subtype]
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨x.isLt, ?_⟩
    have : x.val % k = i.val := by
      have := congrArg Fin.val hx
      simpa [color] using this
    unfold Nat.ModEq
    rw [this, Nat.mod_eq_of_lt i.isLt]
  · intro x _ y _ hxy
    exact Fin.ext hxy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    have := hy.2
    unfold Nat.ModEq at this
    rw [Nat.mod_eq_of_lt i.isLt] at this
    simpa [color] using this

noncomputable def Ls {n k : ℕ} (c : Fin n → Fin k) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n, (if x < y ∧ c x = c y then (1:ℝ) else 0)

noncomputable def Tc {n k : ℕ} (c : Fin n → Fin k) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n, (if c x = c y then (1:ℝ) else 0)

noncomputable def ac {n k : ℕ} (c : Fin n → Fin k) (i : Fin k) : ℝ :=
  ((Finset.univ.filter (fun x => c x = i)).card : ℝ)

lemma E1 {n k : ℕ} (c : Fin n → Fin k) : ∑ p : Pair n, monoIndicator c p = Ls c := by
  have h0 : ∑ p : Pair n, monoIndicator c p =
      ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag),
        (if (e.map c).IsDiag then (1:ℝ) else 0) := by
    rw [Finset.sum_subtype (p := fun e : Sym2 (Fin n) => ¬ e.IsDiag)
      ((Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag)) (by simp)]
    rfl
  rw [h0, ← Finset.sym2_univ, Finset.sum_sym2_filter_not_isDiag, Finset.sum_filter]
  unfold Ls
  rw [← Finset.sum_product', Finset.univ_product_univ]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ : Finset (Fin n)).offDiag)]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.1 < i.2 <;> simp [h, Sym2.map_mk]
  · intro i _ hi
    have : i.1 = i.2 := by
      by_contra hne
      exact hi (by simp [hne])
    simp [this]

lemma E2 {n k : ℕ} (c : Fin n → Fin k) : Tc c = 2 * Ls c + n := by
  have hp : ∀ x y : Fin n, (if c x = c y then (1:ℝ) else 0) =
      (if x < y ∧ c x = c y then (1:ℝ) else 0) + (if y < x ∧ c y = c x then (1:ℝ) else 0)
        + (if x = y then (1:ℝ) else 0) := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · have h1 : ¬ y < x := not_lt.2 h.le
      have h2 : x ≠ y := ne_of_lt h
      simp [h, h1, h2]
    · subst h; simp
    · have h1 : ¬ x < y := not_lt.2 h.le
      have h2 : x ≠ y := ne_of_gt h
      by_cases hc : c x = c y
      · simp [h, h1, h2, hc]
      · have hc' : ¬ c y = c x := fun e => hc e.symm
        simp [h, h1, h2, hc, hc']
  unfold Tc
  simp only [hp, Finset.sum_add_distrib]
  have hsw : ∑ x : Fin n, ∑ y : Fin n, (if y < x ∧ c y = c x then (1:ℝ) else 0) = Ls c := by
    unfold Ls; rw [Finset.sum_comm]
  have hd : ∑ x : Fin n, ∑ y : Fin n, (if x = y then (1:ℝ) else 0) = n := by
    simp
  rw [hsw, hd]
  unfold Ls
  ring

lemma E3 {n k : ℕ} (c : Fin n → Fin k) : Tc c = ∑ i : Fin k, ac c i ^ 2 := by
  have h1 : ∀ x : Fin n, ∑ y : Fin n, (if c x = c y then (1:ℝ) else 0) = ac c (c x) := by
    intro x
    unfold ac
    rw [Finset.sum_boole]
    congr 2
    ext y
    simp [eq_comm]
  unfold Tc
  simp only [h1]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) c (fun x => ac c (c x))]
  apply Finset.sum_congr rfl
  intro i _
  have h2 : ∀ x ∈ Finset.univ.filter (fun x : Fin n => c x = i), ac c (c x) = ac c i := by
    intro x hx
    rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  unfold ac
  ring

lemma E4 {n k : ℕ} (c : Fin n → Fin k) : ∑ i : Fin k, ac c i = n := by
  unfold ac
  have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin k))) (fun x _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' := congrArg (fun z : ℕ => (z : ℝ)) h
  simp only [Nat.cast_sum] at h'
  exact h'.symm

lemma tang (a q b : ℕ) (hb : b = q ∨ b = q + 1) :
    (b:ℝ) ^ 2 + (2 * (q:ℝ) + 1) * ((a:ℝ) - b) ≤ (a:ℝ) ^ 2 := by
  have hz : (b:ℤ) ^ 2 + (2 * (q:ℤ) + 1) * ((a:ℤ) - b) ≤ (a:ℤ) ^ 2 := by
    rcases hb with rfl | rfl
    · rcases le_or_gt a b with h | h
      · have h' : (a:ℤ) ≤ b := by exact_mod_cast h
        nlinarith
      · have h' : (b:ℤ) + 1 ≤ a := by exact_mod_cast h
        nlinarith
    · rcases le_or_gt a q with h | h
      · have h' : (a:ℤ) ≤ q := by exact_mod_cast h
        push_cast
        nlinarith
      · have h' : (q:ℤ) + 1 ≤ a := by exact_mod_cast h
        push_cast
        nlinarith
  exact_mod_cast hz

lemma mono_min {n k : ℕ} (hk : 0 < k) (c : Fin n → Fin k) :
    ∑ p : Pair n, monoIndicator (color hk) p ≤ ∑ p : Pair n, monoIndicator c p := by
  rw [E1, E1]
  have hT : Tc (color (n := n) hk) ≤ Tc c := by
    rw [E3, E3]
    have hb : ∀ i : Fin k, ∃ b : ℕ, ac (color (n := n) hk) i = b ∧ (b = n / k ∨ b = n / k + 1) := by
      intro i
      refine ⟨Fintype.card {x : Fin n // color hk x = i}, ?_, ?_⟩
      · unfold ac; rw [Fintype.card_subtype]
      · rw [part1]; split_ifs <;> simp
    have ha : ∀ i : Fin k, ∃ a : ℕ, ac c i = a := fun i => ⟨_, rfl⟩
    have hi : ∀ i : Fin k, ac (color (n := n) hk) i ^ 2 +
        (2 * ((n / k : ℕ) : ℝ) + 1) * (ac c i - ac (color (n := n) hk) i) ≤ ac c i ^ 2 := by
      intro i
      obtain ⟨b, hb1, hb2⟩ := hb i
      obtain ⟨a, ha1⟩ := ha i
      rw [hb1, ha1]
      exact tang a (n / k) b hb2
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hi i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, E4, E4] at hs
    linarith
  rw [E2, E2] at hT
  linarith

end OMA.W262g

open OMA.W262g in
theorem OMA.solution : type_of% @OMA.S_mo_314527.main := by
  intro n k m hk hkn hnm
  have hn2 : 2 ≤ n := by omega
  have p₀ : OMA.S_mo_314527.Pair n :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  have hN : (0:ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn2
  refine ⟨part1 n k hk, ?_, ?_⟩
  · intro G hG
    rw [avg _ _ p₀, sum_edge, sum_rev, card_pair, hG]
    unfold OMA.S_mo_314527.gameValue
    field_simp
  · intro G hG c
    rw [avg _ _ p₀, sum_edge, sum_rev, card_pair, hG]
    unfold OMA.S_mo_314527.gameValue
    have hmono := mono_min hk c
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have e : (2 * (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c p)
        - (n.choose 2 : ℝ)) * (m:ℝ) / (n.choose 2 : ℝ) =
        (m:ℝ) * (2 * (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c p)
          / (n.choose 2 : ℝ) - 1) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hm
    have : 2 * (∑ p : OMA.S_mo_314527.Pair n,
        OMA.S_mo_314527.monoIndicator (OMA.S_mo_314527.color hk) p) / (n.choose 2 : ℝ) ≤
        2 * (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c p)
          / (n.choose 2 : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN.le
      linarith
    linarith
