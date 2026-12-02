import OMAStatements.S_mo_439026
import Mathlib

namespace W241B
open FreeGroup

variable {α : Type} [DecidableEq α]

theorem cancel_lemma : ∀ (V U : List (α × Bool)), FreeGroup.IsReduced U → FreeGroup.IsReduced V →
    ∃ s U' V', U = U' ++ s ∧ V = invRev s ++ V' ∧ FreeGroup.IsReduced (U' ++ V') := by
  intro V
  induction V with
  | nil =>
    intro U hU _
    exact ⟨[], U, [], by simp, by simp [invRev], by simpa using hU⟩
  | cons y V0 ih =>
    intro U hU hV
    rcases List.eq_nil_or_concat U with h | ⟨L, x, rfl⟩
    · subst h
      exact ⟨[], [], y :: V0, by simp, by simp [invRev], by simpa using hV⟩
    · by_cases hxy : x.1 = y.1 ∧ x.2 ≠ y.2
      · have hL : FreeGroup.IsReduced L := by
          unfold FreeGroup.IsReduced at hU ⊢
          rw [List.concat_eq_append] at hU
          exact (List.isChain_append.1 hU).1
        have hV0 : FreeGroup.IsReduced V0 := by
          unfold FreeGroup.IsReduced at hV ⊢
          exact (List.isChain_append (l₁ := [y]) (l₂ := V0)).1 hV |>.2.1
        obtain ⟨s0, L', V0', h1, h2, h3⟩ := ih L hL hV0
        refine ⟨s0 ++ [x], L', V0', by simp [h1], ?_, h3⟩
        have hy : y = (x.1, !x.2) := by
          obtain ⟨a, b⟩ := x
          obtain ⟨c, d⟩ := y
          simp only at hxy ⊢
          obtain ⟨rfl, hb⟩ := hxy
          cases b <;> cases d <;> simp_all
        rw [invRev_append, h2, hy]
        simp [invRev]
      · refine ⟨[], L ++ [x], y :: V0, by simp, by simp [invRev], ?_⟩
        unfold FreeGroup.IsReduced at hU hV ⊢
        rw [List.concat_eq_append] at hU
        rw [List.isChain_append]
        refine ⟨hU, hV, ?_⟩
        intro a ha b hb
        simp at ha hb
        subst ha hb
        intro h1
        by_contra h2
        exact hxy ⟨h1, h2⟩

theorem L1 (a b : FreeGroup α) : ∃ t : List (α × Bool), (∃ r, t ++ r = a.toWord) ∧ (∃ r, t ++ r = b.toWord) ∧
    (norm (a⁻¹ * b) : ℤ) + 2 * t.length = norm a + norm b := by
  have hU : FreeGroup.IsReduced (a⁻¹).toWord := isReduced_toWord
  have hV : FreeGroup.IsReduced b.toWord := isReduced_toWord
  obtain ⟨s, U', V', h1, h2, h3⟩ := cancel_lemma _ _ hU hV
  have ha : a.toWord = invRev s ++ invRev U' := by
    rw [← invRev_append, ← h1, toWord_inv, invRev_invRev]
  refine ⟨invRev s, ⟨_, ha.symm⟩, ⟨_, h2.symm⟩, ?_⟩
  have hab : a⁻¹ * b = mk (U' ++ V') := by
    have e : a⁻¹ * b = mk U' * mk s * (mk s)⁻¹ * mk V' := by
      rw [inv_mk, mul_assoc (mk U' * mk s), mul_mk (L₁ := invRev s), ← h2, mul_mk (L₁ := U'), ← h1,
        mk_toWord, mk_toWord]
    rw [e, mul_inv_cancel_right, mul_mk]
  have hn : norm (a⁻¹ * b) = U'.length + V'.length := by
    rw [hab, FreeGroup.norm, toWord_mk, h3.reduce_eq, List.length_append]
  have hna : norm a = U'.length + s.length := by
    rw [FreeGroup.norm, ha]; simp [invRev_length]; omega
  have hnb : norm b = s.length + V'.length := by
    rw [FreeGroup.norm, h2]; simp [invRev_length]
  rw [hn, hna, hnb, invRev_length]; push_cast; ring

theorem L2 (a b : FreeGroup α) (t : List (α × Bool)) (ht1 : ∃ r, t ++ r = a.toWord)
    (ht2 : ∃ r, t ++ r = b.toWord) : (norm (a⁻¹ * b) : ℤ) + 2 * t.length ≤ norm a + norm b := by
  obtain ⟨A, hA⟩ := ht1
  obtain ⟨B, hB⟩ := ht2
  have e : a⁻¹ * b = (mk A)⁻¹ * mk B := by
    have ea : a = mk t * mk A := by rw [mul_mk, hA, mk_toWord]
    have eb : b = mk t * mk B := by rw [mul_mk, hB, mk_toWord]
    rw [ea, eb]
    group
  have h1 := norm_mul_le (mk A)⁻¹ (mk B)
  rw [norm_inv_eq] at h1
  have h2 : norm (mk A) ≤ A.length := norm_mk_le
  have h3 : norm (mk B) ≤ B.length := norm_mk_le
  have h4 : norm a = t.length + A.length := by rw [FreeGroup.norm, ← hA, List.length_append]
  have h5 : norm b = t.length + B.length := by rw [FreeGroup.norm, ← hB, List.length_append]
  rw [e, h4, h5]; push_cast; omega

theorem start_le {β : Type} {t1 t2 W : List β} (h1 : ∃ r, t1 ++ r = W)
    (h2 : ∃ r, t2 ++ r = W) (h : t1.length ≤ t2.length) : ∃ r, t1 ++ r = t2 := by
  obtain ⟨r1, h1⟩ := h1
  obtain ⟨r2, h2⟩ := h2
  rw [← h2] at h1
  rcases List.append_eq_append_iff.1 h1 with ⟨a', hc, -⟩ | ⟨c', ha, -⟩
  · exact ⟨a', hc.symm⟩
  · subst ha
    have : c' = [] := by
      rw [List.length_append] at h
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp [this]⟩

theorem ultra (x y z : FreeGroup α) :
    min ((norm x : ℤ) + norm y - norm (x⁻¹ * y)) ((norm y : ℤ) + norm z - norm (y⁻¹ * z)) ≤
      (norm x : ℤ) + norm z - norm (x⁻¹ * z) := by
  obtain ⟨t1, h11, h12, e1⟩ := L1 x y
  obtain ⟨t2, h21, h22, e2⟩ := L1 y z
  rcases le_total t1.length t2.length with h | h
  · obtain ⟨r, hr⟩ := start_le h12 h21 h
    obtain ⟨r2, hr2⟩ := h22
    have := L2 x z t1 h11 ⟨r ++ r2, by rw [← List.append_assoc, hr, hr2]⟩
    have : min ((norm x : ℤ) + norm y - norm (x⁻¹ * y)) ((norm y : ℤ) + norm z - norm (y⁻¹ * z))
      ≤ (norm x : ℤ) + norm y - norm (x⁻¹ * y) := min_le_left _ _
    omega
  · obtain ⟨r, hr⟩ := start_le h21 h12 h
    obtain ⟨r1, hr1⟩ := h11
    have := L2 x z t2 ⟨r ++ r1, by rw [← List.append_assoc, hr, hr1]⟩ h22
    have : min ((norm x : ℤ) + norm y - norm (x⁻¹ * y)) ((norm y : ℤ) + norm z - norm (y⁻¹ * z))
      ≤ (norm y : ℤ) + norm z - norm (y⁻¹ * z) := min_le_right _ _
    omega

theorem chain (n : ℕ) : ∀ (l : List (FreeGroup α)) (k : FreeGroup α), l ≠ [] →
    List.IsChain (fun x y => n < FreeGroup.norm (x * y)) (k :: l) →
    (∀ x ∈ k :: l, FreeGroup.norm x ≤ n) →
    n < FreeGroup.norm (k :: l).prod ∧ FreeGroup.norm l.prod < FreeGroup.norm (k :: l).prod := by
  intro l
  induction l with
  | nil => intro k h; exact absurd rfl h
  | cons k1 l2 ih =>
    intro k _ hch hK
    have hkk1 : n < FreeGroup.norm (k * k1) := (List.isChain_cons_cons.1 hch).1
    by_cases hl2 : l2 = []
    · subst hl2
      have := hK k1 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      omega
    · obtain ⟨ih1, ih2⟩ := ih k1 hl2 (List.isChain_cons_cons.1 hch).2
        (fun x hx => hK x (List.mem_cons_of_mem _ hx))
      have hk1 := hK k1 (by simp)
      have hk := hK k (by simp)
      simp only [List.prod_cons] at ih1 ih2 ⊢
      set A := l2.prod
      have u := ultra (A⁻¹) ((k1 * A)⁻¹) ((k * (k1 * A))⁻¹)
      have e1 : (A⁻¹)⁻¹ * (k1 * A)⁻¹ = k1⁻¹ := by group
      have e2 : ((k1 * A)⁻¹)⁻¹ * (k * (k1 * A))⁻¹ = k⁻¹ := by group
      have e3 : (A⁻¹)⁻¹ * (k * (k1 * A))⁻¹ = (k * k1)⁻¹ := by group
      rw [e1, e2, e3] at u
      simp only [norm_inv_eq] at u
      omega

end W241B

open W241B in
theorem OMA.solution : type_of% @OMA.S_mo_439026.main := by
  intro α _ n
  refine ⟨by simp, fun g hg => by simpa [FreeGroup.norm_inv_eq] using hg, fun f hf => ?_⟩
  obtain ⟨hf0, hf1, hfi, hft⟩ := hf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 0, ⟨fun _ => le_refl _, rfl, fun _ => rfl, fun _ _ => by simp⟩, ?_⟩
    intro g hg
    have : g = 1 := FreeGroup.norm_eq_zero.1 (Nat.le_zero.1 hg)
    subst this
    exact hf1.symm
  have merge : ∀ m (l : List (FreeGroup α)), l.length = m → (∀ k ∈ l, FreeGroup.norm k ≤ n) →
      FreeGroup.norm l.prod ≤ n → f l.prod ≤ (l.map f).sum := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro l hl hK hP
    by_cases hc : ∃ l1 x y l2, l = l1 ++ x :: y :: l2 ∧ FreeGroup.norm (x * y) ≤ n
    · obtain ⟨l1, x, y, l2, rfl, hxy⟩ := hc
      have hx : FreeGroup.norm x ≤ n := hK x (by simp)
      have hy : FreeGroup.norm y ≤ n := hK y (by simp)
      have hp : (l1 ++ x :: y :: l2).prod = (l1 ++ (x * y) :: l2).prod := by
        simp [List.prod_append, mul_assoc]
      have h1 := ih (l1 ++ (x * y) :: l2).length (by simp at hl ⊢; omega) _ rfl
        (by
          intro k hk
          simp only [List.mem_append, List.mem_cons] at hk
          rcases hk with hk | rfl | hk
          · exact hK k (by simp [hk])
          · exact hxy
          · exact hK k (by simp [hk]))
        (by rw [← hp]; exact hP)
      have t := hft x hx y hy hxy
      rw [hp]
      refine h1.trans ?_
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith
    · simp only [not_exists, not_and, not_le] at hc
      have hch : List.IsChain (fun x y => n < FreeGroup.norm (x * y)) l := by
        rw [List.isChain_iff_forall_rel_of_append_cons_cons]
        intro x y l1 l2 h
        exact hc l1 x y l2 h
      match l, hch, hK, hP with
      | [], _, _, _ => simp [hf1]
      | [k], _, _, _ => simp
      | k :: k1 :: rest, hch, hK, hP =>
        exfalso
        have := (chain n (k1 :: rest) k (by simp) hch hK).1
        omega
  let S : FreeGroup α → Set ℝ := fun g => {r | ∃ l : List (FreeGroup α),
    (∀ k ∈ l, FreeGroup.norm k ≤ n) ∧ l.prod = g ∧ (l.map f).sum = r}
  have Snn : ∀ g, ∀ r ∈ S g, 0 ≤ r := by
    rintro g r ⟨l, hK, -, rfl⟩
    apply List.sum_nonneg
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact hf0 k (hK k hk)
  have Sbdd : ∀ g, BddBelow (S g) := fun g => ⟨0, fun r hr => Snn g r hr⟩
  have mkprod : ∀ L : List (α × Bool), FreeGroup.mk L = (L.map (fun p => FreeGroup.mk [p])).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih => rw [List.map_cons, List.prod_cons, ← ih, FreeGroup.mul_mk]; rfl
  have Sne : ∀ g, (S g).Nonempty := by
    intro g
    refine ⟨_, (g.toWord.map (fun p => FreeGroup.mk [p])), ?_, ?_, rfl⟩
    · intro k hk
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      exact (FreeGroup.norm_mk_le).trans hn
    · rw [← mkprod, FreeGroup.mk_toWord]
  have Sinv : ∀ g, S g ⊆ S g⁻¹ := by
    rintro g r ⟨l, hK, rfl, rfl⟩
    refine ⟨(l.map fun x => x⁻¹).reverse, ?_, (List.prod_inv_reverse l).symm, ?_⟩
    · intro k hk
      simp only [List.mem_reverse, List.mem_map] at hk
      obtain ⟨x, hx, rfl⟩ := hk
      rw [FreeGroup.norm_inv_eq]; exact hK x hx
    · rw [List.map_reverse, List.sum_reverse, List.map_map]
      apply congrArg
      apply List.map_congr_left
      intro x hx
      exact hfi x (hK x hx)
  let N : FreeGroup α → ℝ := fun g => sInf (S g)
  refine ⟨N, ⟨fun g => Real.sInf_nonneg (Snn g), ?_, ?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · exact csInf_le (Sbdd 1) ⟨[], by simp, rfl, rfl⟩
    · exact Real.sInf_nonneg (Snn 1)
  · intro g
    have : S g⁻¹ = S g := le_antisymm (by simpa using Sinv g⁻¹) (Sinv g)
    simp only [N, this]
  · intro g h
    have key : ∀ a ∈ S g, ∀ b ∈ S h, N (g * h) ≤ a + b := by
      rintro a ⟨l1, hK1, rfl, rfl⟩ b ⟨l2, hK2, rfl, rfl⟩
      refine csInf_le (Sbdd _) ⟨l1 ++ l2, ?_, List.prod_append, by simp⟩
      intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact hK1 k hk
      · exact hK2 k hk
    have k2 : ∀ a ∈ S g, N (g * h) - a ≤ N h := by
      intro a ha
      exact le_csInf (Sne h) (fun b hb => by linarith [key a ha b hb])
    have k3 : N (g * h) - N h ≤ N g :=
      le_csInf (Sne g) (fun a ha => by linarith [k2 a ha])
    linarith
  · intro g hg
    apply le_antisymm
    · exact csInf_le (Sbdd g) ⟨[g], by simpa using hg, by simp, by simp⟩
    · refine le_csInf (Sne g) ?_
      rintro r ⟨l, hK, rfl, rfl⟩
      exact merge _ l rfl hK hg
