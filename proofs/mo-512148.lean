import OMAStatements.S_mo_512148
import Mathlib

namespace W274b

abbrev T := Fin 4 × Fin 3 × ℕ

def fam (f : Fin 4) (u v : ℕ) : Set T :=
  {x | (x.1 = f ∧ x.2.1 = 0 ∧ x.2.2 ≠ u) ∨ (x.1 = f ∧ x.2.1 = 1 ∧ x.2.2 ≠ v) ∨
    (x.1 ≠ f ∧ x.1 ≠ 3 ∧ x.2.1 = 1) ∨ (x.1 = f ∧ x.2.1 = 2)}

def AA : Set T := {x | (x.1 ≠ 3 ∧ x.2.1 = 0) ∨ x.1 = 3}

lemma mem_fam (x : T) (f : Fin 4) (u v : ℕ) : x ∈ fam f u v ↔
    ((x.1 = f ∧ x.2.1 = 0 ∧ x.2.2 ≠ u) ∨ (x.1 = f ∧ x.2.1 = 1 ∧ x.2.2 ≠ v) ∨
    (x.1 ≠ f ∧ x.1 ≠ 3 ∧ x.2.1 = 1) ∨ (x.1 = f ∧ x.2.1 = 2)) := Iff.rfl

lemma mem_AA (x : T) : x ∈ AA ↔ ((x.1 ≠ 3 ∧ x.2.1 = 0) ∨ x.1 = 3) := Iff.rfl

lemma marker_mem (f g : Fin 4) (u v : ℕ) : ((f, 2, 0) : T) ∈ fam g u v ↔ f = g := by
  rw [mem_fam]; simp

lemma fam_ne (f g : Fin 4) (h : f ≠ g) (u v u' v' : ℕ) : ¬ fam f u v ⊆ fam g u' v' := by
  intro hs
  have := hs ((marker_mem f f u v).2 rfl)
  exact h ((marker_mem f g u' v').1 this)

lemma fam_inj (f : Fin 4) (u v u' v' : ℕ) (h : fam f u v = fam f u' v') : u = u' ∧ v = v' := by
  constructor
  · by_contra hne
    have h1 : ((f, 0, u') : T) ∈ fam f u v := by rw [mem_fam]; simp [Ne.symm hne]
    rw [h, mem_fam] at h1; simp at h1
  · by_contra hne
    have h1 : ((f, 1, v') : T) ∈ fam f u v := by rw [mem_fam]; simp [Ne.symm hne]
    rw [h, mem_fam] at h1; simp at h1

lemma AA_not_sub (f : Fin 4) (hf : f ≠ 3) (u v : ℕ) : ¬ AA ⊆ fam f u v := by
  intro hs
  have := hs (show ((3, 0, 0) : T) ∈ AA by rw [mem_AA]; simp)
  rw [mem_fam] at this
  rcases this with h | h | h | h
  · simp at h; exact hf h.1.symm
  · simp at h
  · simp at h
  · simp at h

lemma fam_not_sub_AA (f : Fin 4) (hf : f ≠ 3) (u v : ℕ) : ¬ fam f u v ⊆ AA := by
  intro hs
  have := hs ((marker_mem f f u v).2 rfl)
  rw [mem_AA] at this
  simp at this
  exact hf this

lemma disj (f g : Fin 4) (hfg : f ≠ g) (u v u' v' : ℕ) : AA ∩ fam f u v ∩ fam g u' v' = ∅ := by
  ext ⟨a, k, n⟩
  simp only [Set.mem_inter_iff, mem_AA, mem_fam, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h1, h2⟩, h3⟩
  rcases h1 with ⟨h1, h1'⟩ | h1
  · subst h1'
    rcases h2 with h2 | h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 | h3 <;>
      simp_all
  · subst h1
    rcases h2 with h2 | h2 | h2 | h2 <;> simp_all

lemma Aunion (f : Fin 4) (u v : ℕ) : AA ∪ fam f u v = AA ∪ fam f 0 v := by
  ext ⟨a, k, n⟩
  simp only [Set.mem_union, mem_AA, mem_fam]
  by_cases ha : a = 3
  · subst ha; simp
  · by_cases hk : k = 0
    · subst hk; simp [ha]
    · constructor <;> intro h <;> rcases h with h | h | h | h | h <;> simp_all

lemma union2 (f g : Fin 4) (hfg : f ≠ g) (hf : f ≠ 3) (hg : g ≠ 3) (u v u' v' : ℕ) :
    fam f u v ∪ fam g u' v' = fam f u 0 ∪ fam g u' 0 := by
  ext ⟨a, k, n⟩
  simp only [Set.mem_union, mem_fam]
  by_cases hk : k = 1
  · subst hk
    by_cases ha : a = 3
    · subst ha; simp_all [Ne.symm hf, Ne.symm hg]
    · by_cases haf : a = f
      · subst haf; simp [hfg, ha]
      · by_cases hag : a = g
        · subst hag; simp [haf, ha]
        · simp [haf, hag, ha]
  · simp [hk]

lemma union_ne (f g f' g' : Fin 4) (h1 : f ≠ f') (h2 : f ≠ g') (u v u' v' r s r' s' : ℕ) :
    fam f u v ∪ fam g u' v' ≠ fam f' r s ∪ fam g' r' s' := by
  intro h
  have : ((f, 2, 0) : T) ∈ fam f u v ∪ fam g u' v' := Or.inl ((marker_mem f f u v).2 rfl)
  rw [h] at this
  rcases this with h3 | h3
  · exact h1 ((marker_mem _ _ _ _).1 h3)
  · exact h2 ((marker_mem _ _ _ _).1 h3)

lemma rpow_bound : (37 : ℝ) < (245 : ℝ) ^ ((2 : ℝ) / 3) := by
  set y := (245 : ℝ) ^ ((2 : ℝ) / 3) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by norm_num) _
  have hy3 : y ^ (3 : ℕ) = 245 ^ (2 : ℕ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hc
  push Not at hc
  have : y ^ (3 : ℕ) ≤ 37 ^ (3 : ℕ) := pow_le_pow_left₀ hy0 hc 3
  rw [hy3] at this
  norm_num at this

def g1 (p : Fin 3 × Fin 49) : Set T := AA ∪ fam (Fin.castSucc p.1) 0 p.2.val

def pr (c : Fin 3) : Fin 4 × Fin 4 := ![(0, 1), (0, 2), (1, 2)] c

def g2 (p : Fin 3 × Fin 5 × Fin 5) : Set T :=
  fam (pr p.1).1 p.2.1.val 0 ∪ fam (pr p.1).2 p.2.2.val 0

def gg : (Fin 3 × Fin 49) ⊕ (Fin 3 × Fin 5 × Fin 5) → Set T := Sum.elim g1 g2

end W274b

open OMA.S_mo_512148 W274b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512148.main) := by
  intro hmain
  let B : Fin 245 → Set T := fun i => fam 0 (i.val / 49) (i.val % 49)
  let C : Fin 245 → Set T := fun i => fam 1 (i.val / 49) (i.val % 49)
  let D : Fin 245 → Set T := fun i => fam 2 (i.val / 49) (i.val % 49)
  have inj : ∀ f : Fin 4, Function.Injective (fun i : Fin 245 => fam f (i.val / 49) (i.val % 49)) := by
    intro f i j h
    obtain ⟨h1, h2⟩ := fam_inj f _ _ _ _ h
    apply Fin.ext
    rw [← Nat.div_add_mod i.val 49, ← Nat.div_add_mod j.val 49, h1, h2]
  have hb := hmain T 245 AA B C D (inj 0) (inj 1) (inj 2)
    (fun i => ⟨fun h => AA_not_sub 0 (by decide) _ _ h.le, fun h => AA_not_sub 1 (by decide) _ _ h.le,
      fun h => AA_not_sub 2 (by decide) _ _ h.le⟩)
    (fun i j => ⟨disj 0 1 (by decide) _ _ _ _, disj 0 2 (by decide) _ _ _ _,
      disj 1 2 (by decide) _ _ _ _⟩)
    (fun i => ⟨⟨AA_not_sub 0 (by decide) _ _, fam_not_sub_AA 0 (by decide) _ _⟩,
      ⟨AA_not_sub 1 (by decide) _ _, fam_not_sub_AA 1 (by decide) _ _⟩,
      ⟨AA_not_sub 2 (by decide) _ _, fam_not_sub_AA 2 (by decide) _ _⟩⟩)
    (fun i j => ⟨fun _ => ⟨fam_ne 0 1 (by decide) _ _ _ _, fam_ne 1 0 (by decide) _ _ _ _⟩,
      fun _ => ⟨fam_ne 0 2 (by decide) _ _ _ _, fam_ne 2 0 (by decide) _ _ _ _⟩,
      fun _ => ⟨fam_ne 1 2 (by decide) _ _ _ _, fam_ne 2 1 (by decide) _ _ _ _⟩⟩)
    (by
      have e : Set.range B ∩ Set.range C = ∅ := by
        ext X
        simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
        exact fam_ne 1 0 (by decide) _ _ _ _ hj.le
      have e2 : Set.range B ∩ Set.range D = ∅ := by
        ext X
        simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
        exact fam_ne 2 0 (by decide) _ _ _ _ hj.le
      have e3 : Set.range C ∩ Set.range D = ∅ := by
        ext X
        simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
        exact fam_ne 2 1 (by decide) _ _ _ _ hj.le
      simp [e, e2, e3])
    (fun i j r s => ⟨fun h => absurd h (union_ne 0 1 1 2 (by decide) (by decide) _ _ _ _ _ _ _ _),
      fun h => absurd h (union_ne 0 2 1 2 (by decide) (by decide) _ _ _ _ _ _ _ _),
      fun h => absurd ((Set.union_comm _ _).trans h) (union_ne 2 0 0 1 (by decide) (by decide) _ _ _ _ _ _ _ _)⟩)
  have hsub : genFamily AA B C D ⊆ Set.range gg := by
    rintro X (⟨i, hX | hX | hX⟩ | ⟨i, j, hX | hX | hX⟩) <;> subst hX
    · refine ⟨Sum.inl (0, ⟨i.val % 49, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
      exact (Aunion 0 _ _).symm
    · refine ⟨Sum.inl (1, ⟨i.val % 49, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
      exact (Aunion 1 _ _).symm
    · refine ⟨Sum.inl (2, ⟨i.val % 49, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
      exact (Aunion 2 _ _).symm
    · refine ⟨Sum.inr (0, ⟨i.val / 49, by omega⟩, ⟨j.val / 49, by omega⟩), ?_⟩
      exact (union2 0 1 (by decide) (by decide) (by decide) _ _ _ _).symm
    · refine ⟨Sum.inr (1, ⟨i.val / 49, by omega⟩, ⟨j.val / 49, by omega⟩), ?_⟩
      exact (union2 0 2 (by decide) (by decide) (by decide) _ _ _ _).symm
    · refine ⟨Sum.inr (2, ⟨i.val / 49, by omega⟩, ⟨j.val / 49, by omega⟩), ?_⟩
      exact (union2 1 2 (by decide) (by decide) (by decide) _ _ _ _).symm
  have hcard : (genFamily AA B C D).ncard ≤ 222 := by
    classical
    have h1 : Set.range gg = ↑(Finset.univ.image gg) := by simp
    calc (genFamily AA B C D).ncard ≤ (Set.range gg).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_range gg)
      _ = (Finset.univ.image gg).card := by rw [h1, Set.ncard_coe_finset]
      _ ≤ (Finset.univ : Finset ((Fin 3 × Fin 49) ⊕ (Fin 3 × Fin 5 × Fin 5))).card :=
          Finset.card_image_le
      _ = 222 := by simp
  have hr := rpow_bound
  have hc : ((genFamily AA B C D).ncard : ℝ) ≤ 222 := by exact_mod_cast hcard
  have : min ((245 : ℕ) : ℝ) (6 * ((245 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) > 222 := by
    rw [gt_iff_lt, lt_min_iff]
    push_cast
    constructor <;> linarith
  linarith
