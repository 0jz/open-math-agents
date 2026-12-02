import OMAStatements.S_arxiv_2001_11372
import Mathlib

namespace W282SYT

def Std {α : Type*} (r : α → α → Prop) (n : ℕ) (t : α → ℕ) : Prop :=
  Set.BijOn t Set.univ (Set.Icc 1 n) ∧ ∀ c d, r c d → t c < t d

lemma swap_lt (k x y : ℕ) (h : x < y) (h2 : ¬ (x = k ∧ y = k + 1)) :
    Equiv.swap k (k + 1) x < Equiv.swap k (k + 1) y := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma mem_of_std {α : Type*} {r : α → α → Prop} {n : ℕ} {t : α → ℕ} (ht : Std r n t) (a : α) :
    1 ≤ t a ∧ t a ≤ n := by
  have h := ht.1.mapsTo (Set.mem_univ a)
  simpa using h

lemma upper {α : Type*} {r : α → α → Prop} {n : ℕ} {t t' : α → ℕ}
    (ht : Std r n t) (ht' : Std r n t')
    (hadj : ∀ a b, t b = t a + 1 → t' a < t' b) : ∀ a, t' a ≤ t a := by
  have key : ∀ m, ∀ a, n - t a = m → t' a ≤ t a := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have h1 := mem_of_std ht' a
      have h2 := mem_of_std ht a
      omega
    | succ m ih =>
      intro a ha
      have h2 := mem_of_std ht a
      obtain ⟨b, -, hb⟩ := ht.1.surjOn (show t a + 1 ∈ Set.Icc 1 n by
        simp only [Set.mem_Icc]; omega)
      have h3 := ih b (by omega)
      have h4 := hadj a b hb
      omega
  intro a
  exact key _ a rfl

lemma lower {α : Type*} {r : α → α → Prop} {n : ℕ} {t t' : α → ℕ}
    (ht : Std r n t) (ht' : Std r n t')
    (hadj : ∀ a b, t b = t a + 1 → t' a < t' b) : ∀ a, t a ≤ t' a := by
  have key : ∀ m, ∀ a, t a = m + 1 → t a ≤ t' a := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have h1 := mem_of_std ht' a
      omega
    | succ m ih =>
      intro a ha
      have h2 := mem_of_std ht a
      obtain ⟨b, -, hb⟩ := ht.1.surjOn (show m + 1 ∈ Set.Icc 1 n by
        simp only [Set.mem_Icc]; omega)
      have h3 := ih b hb
      have h4 := hadj b a (by omega)
      omega
  intro a
  have h2 := mem_of_std ht a
  exact key (t a - 1) a (by omega)

lemma exists_inv {α : Type*} {r : α → α → Prop} {n : ℕ} {t t' : α → ℕ}
    (ht : Std r n t) (ht' : Std r n t') (hne : t ≠ t') :
    ∃ a b, t b = t a + 1 ∧ t' b < t' a := by
  by_contra hcon
  push Not at hcon
  have hadj : ∀ a b, t b = t a + 1 → t' a < t' b := by
    intro a b hab
    have h1 := hcon a b hab
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have : a = b := ht'.1.injOn (Set.mem_univ a) (Set.mem_univ b) h
      subst this
      omega
  apply hne
  funext a
  have := upper ht ht' hadj a
  have := lower ht ht' hadj a
  omega

def M {α : Type*} [Fintype α] (t' t : α → ℕ) : ℕ := ∑ c, t c * t' c

lemma swap_std {α : Type*} {r : α → α → Prop} {n : ℕ} {t t' : α → ℕ}
    (ht : Std r n t) (ht' : Std r n t') (a b : α) (hab : t b = t a + 1) (hinv : t' b < t' a) :
    Std r n (fun c => Equiv.swap (t a) (t a + 1) (t c)) := by
  have ha := mem_of_std ht a
  have hb := mem_of_std ht b
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c _
    have hc := mem_of_std ht c
    simp only [Set.mem_Icc]
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro c _ d _ h
    have h' : t c = t d := (Equiv.swap (t a) (t a + 1)).injective h
    exact ht.1.injOn (Set.mem_univ c) (Set.mem_univ d) h'
  · intro y hy
    obtain ⟨c, -, hc⟩ := ht.1.surjOn (show Equiv.swap (t a) (t a + 1) y ∈ Set.Icc 1 n by
      simp only [Set.mem_Icc] at hy ⊢
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega)
    refine ⟨c, Set.mem_univ c, ?_⟩
    simp only [hc, Equiv.swap_apply_self]
  · intro c d hcd
    apply swap_lt _ _ _ (ht.2 c d hcd)
    rintro ⟨h1, h2⟩
    have e1 : c = a := ht.1.injOn (Set.mem_univ c) (Set.mem_univ a) h1
    have e2 : d = b := ht.1.injOn (Set.mem_univ d) (Set.mem_univ b) (by omega)
    subst e1; subst e2
    have := ht'.2 c d hcd
    omega

lemma M_lt {α : Type*} [Fintype α] [DecidableEq α] {r : α → α → Prop} {n : ℕ} {t t' : α → ℕ}
    (ht : Std r n t) (a b : α) (hab : t b = t a + 1) (hinv : t' b < t' a) :
    M t' t < M t' (fun c => Equiv.swap (t a) (t a + 1) (t c)) := by
  have hne : a ≠ b := by
    intro h; subst h; omega
  unfold M
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
      Equiv.swap (t a) (t a + 1) (t x) * t' x = ∑ x ∈ (Finset.univ.erase a).erase b, t x * t' x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_erase] at hx
    have h1 : t x ≠ t a := fun h => hx.2.1 (ht.1.injOn (Set.mem_univ x) (Set.mem_univ a) h)
    have h2 : t x ≠ t a + 1 := fun h =>
      hx.1 (ht.1.injOn (Set.mem_univ x) (Set.mem_univ b) (by omega))
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  dsimp only
  rw [hrest, hab, Equiv.swap_apply_left, Equiv.swap_apply_right]
  nlinarith

lemma M_le {α : Type*} [Fintype α] {r : α → α → Prop} {n : ℕ} {t t' : α → ℕ}
    (ht : Std r n t) (ht' : Std r n t') : M t' t ≤ Fintype.card α * (n * n) := by
  unfold M
  calc ∑ c, t c * t' c ≤ ∑ _c : α, n * n := by
        apply Finset.sum_le_sum
        intro c _
        have h1 := mem_of_std ht c
        have h2 := mem_of_std ht' c
        exact Nat.mul_le_mul h1.2 h2.2
    _ = Fintype.card α * (n * n) := by simp

theorem conn {α : Type*} [Fintype α] (r : α → α → Prop) (n : ℕ) (t t' : α → ℕ)
    (ht : Std r n t) (ht' : Std r n t') :
    Relation.ReflTransGen (fun u v => Std r n v ∧ ∃ i, 1 ≤ i ∧ i + 1 ≤ n ∧
      ∀ c, v c = Equiv.swap i (i + 1) (u c)) t t' := by
  classical
  have key : ∀ m, ∀ t, Std r n t → Fintype.card α * (n * n) - M t' t = m →
      Relation.ReflTransGen (fun u v => Std r n v ∧ ∃ i, 1 ≤ i ∧ i + 1 ≤ n ∧
        ∀ c, v c = Equiv.swap i (i + 1) (u c)) t t' := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t ht hm
      by_cases he : t = t'
      · subst he; exact Relation.ReflTransGen.refl
      obtain ⟨a, b, hab, hinv⟩ := exists_inv ht ht' he
      have hs := swap_std ht ht' a b hab hinv
      have hlt := M_lt ht a b hab hinv
      have hle := M_le hs ht'
      have ha := mem_of_std ht a
      have hb := mem_of_std ht b
      refine Relation.ReflTransGen.head ⟨hs, t a, ha.1, by omega, fun c => rfl⟩ ?_
      exact ih _ (by omega) _ hs rfl
  exact key _ t ht rfl

end W282SYT

open W282SYT in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_11372.main := by
  intro lam mu _ t t' ht ht'
  let r : OMA.S_arxiv_2001_11372.skewCells lam mu → OMA.S_arxiv_2001_11372.skewCells lam mu → Prop :=
    fun c d => (c.1.1 = d.1.1 ∧ c.1.2 < d.1.2) ∨ (c.1.2 = d.1.2 ∧ c.1.1 < d.1.1)
  have conv : ∀ u, OMA.S_arxiv_2001_11372.IsStandard lam mu u ↔
      Std r (OMA.S_arxiv_2001_11372.skewCells lam mu).card u := by
    intro u
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_⟩
      rintro c d (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact h2 c d e1 e2
      · exact h3 c d e1 e2
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun c d e1 e2 => h2 c d (Or.inl ⟨e1, e2⟩),
        fun c d e1 e2 => h2 c d (Or.inr ⟨e1, e2⟩)⟩
  have hc := conn r _ t t' ((conv t).1 ht) ((conv t').1 ht')
  clear ht'
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail ⟨(conv _).2 hst.1, hst.2⟩
