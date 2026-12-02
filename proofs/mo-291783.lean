import OMAStatements.S_mo_291783
import Mathlib

namespace OMA.W260b

def P : Set (ℝ × ℝ) := {p | p.2 < 0}
def Tn (n : ℕ) : Set (ℝ × ℝ) := {p | p.1 = 1 / (2 * n + 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / 2}
def E : Set (ℝ × ℝ) := {p | 1 ≤ p.2} ∪ {p | p.1 = 0 ∧ 0 < p.2 ∧ p.2 ≤ 1}
def D : Set (ℝ × ℝ) := ⋃ n : ℕ, (P ∪ Tn n)
def Xs : Set (ℝ × ℝ) := D ∪ E

lemma star_PT (n : ℕ) : StarConvex ℝ ((1 / (2 * n + 1) : ℝ), (0 : ℝ)) (P ∪ Tn n) := by
  rintro ⟨y1, y2⟩ hy a b ha hb hab
  simp only [P, Tn, Set.mem_union, Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hy ⊢
  rcases hy with hy | ⟨h1, h2, h3⟩
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0
      right
      refine ⟨by rw [show a = 1 by linarith]; simp, by simp, by simp⟩
    · left; nlinarith
  · right
    refine ⟨by rw [h1, ← add_mul, hab, one_mul], by nlinarith, by nlinarith⟩

lemma star_E : StarConvex ℝ ((0 : ℝ), (1 : ℝ)) E := by
  rintro ⟨y1, y2⟩ hy a b ha hb hab
  simp only [E, Set.mem_union, Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hy ⊢
  rcases hy with hy | ⟨h1, h2, h3⟩
  · left; nlinarith
  · right
    refine ⟨by rw [h1]; ring, ?_, by nlinarith⟩
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · subst ha0; nlinarith
    · nlinarith

lemma conn : IsConnected Xs := by
  have hD : IsPreconnected D := by
    apply isPreconnected_iUnion
    · exact ⟨((0 : ℝ), (-1 : ℝ)), Set.mem_iInter.2 fun n => Or.inl (by simp [P])⟩
    · intro n
      exact ((star_PT n).isPathConnected (Or.inr ⟨rfl, le_refl _, by norm_num⟩)).isConnected.isPreconnected
  have hE : IsPreconnected E :=
    (star_E.isPathConnected (Or.inl (show (1:ℝ) ≤ 1 from le_refl _))).isConnected.isPreconnected
  have pt : ((0 : ℝ), (1 / 2 : ℝ)) ∈ closure D := by
    have ht : Filter.Tendsto (fun n : ℕ => ((1 / (2 * n + 1) : ℝ), (1 / 2 : ℝ))) Filter.atTop
        (nhds ((0 : ℝ), (1 / 2 : ℝ))) := by
      apply Filter.Tendsto.prodMk_nhds _ tendsto_const_nhds
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 * n + 1)) Filter.atTop (nhds 0) := by
        apply squeeze_zero (fun n => by positivity) (fun n => ?_) this
        apply one_div_le_one_div_of_le (by positivity)
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact h2
    apply mem_closure_of_tendsto ht
    exact Filter.Eventually.of_forall fun n =>
      Set.mem_iUnion.2 ⟨n, Or.inr ⟨rfl, by norm_num, le_refl _⟩⟩
  have hD' : IsPreconnected (insert ((0 : ℝ), (1 / 2 : ℝ)) D) :=
    hD.subset_closure (Set.subset_insert _ _) (Set.insert_subset pt subset_closure)
  have hU := hD'.union' ⟨((0 : ℝ), (1 / 2 : ℝ)), Set.mem_insert _ _,
    Or.inr ⟨rfl, by norm_num, by norm_num⟩⟩ hE
  have heq : insert ((0 : ℝ), (1 / 2 : ℝ)) D ∪ E = Xs := by
    ext p
    simp only [Xs, Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro ((rfl | h) | h)
      · right; right; exact ⟨rfl, by norm_num, by norm_num⟩
      · left; exact h
      · right; exact h
    · rintro (h | h)
      · left; right; exact h
      · right; exact h
  rw [heq] at hU
  exact ⟨⟨((0 : ℝ), (-1 : ℝ)), Or.inl (Set.mem_iUnion.2 ⟨0, Or.inl (by simp [P])⟩)⟩, hU⟩

instance : ConnectedSpace Xs := Subtype.connectedSpace conn

def UU : Set Xs := {x | x.1.2 < 0 ∨ 1 < x.1.2}

lemma UU_open : IsOpen UU := by
  apply IsOpen.union
  · exact isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)

lemma closure_sub (x : Xs) (hx : x ∈ closure UU) : x.1.2 ≤ 0 ∨ 1 ≤ x.1.2 := by
  have hc : IsClosed {x : Xs | x.1.2 ≤ 0 ∨ 1 ≤ x.1.2} := by
    apply IsClosed.union
    · exact isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const
    · exact isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
  have : closure UU ⊆ {x : Xs | x.1.2 ≤ 0 ∨ 1 ≤ x.1.2} := by
    apply closure_minimal _ hc
    rintro y (hy | hy)
    · left; exact hy.le
    · right; exact hy.le
  exact this hx

lemma mem_Xs (p : ℝ × ℝ) (hp : p ∈ Xs) : p.2 < 0 ∨ 1 ≤ p.2 ∨ (p.1 = 0 ∧ 0 < p.2) ∨
    ((∃ n : ℕ, p.1 = 1 / (2 * n + 1)) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / 2) := by
  rcases hp with hp | hp
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hp
    rcases hn with h | h
    · left; exact h
    · right; right; right; exact ⟨⟨n, h.1⟩, h.2⟩
  · rcases hp with h | h
    · right; left; exact h
    · right; right; left; exact ⟨h.1, h.2.1⟩

end OMA.W260b

open OMA.W260b in
theorem OMA.solution : type_of% @OMA.S_mo_291783.main := by
  intro h
  set A : Set (OMA.S_mo_291783.layers UU) :=
    {z | z.1.2.1.2 < 3 / 4 ∧ (z.1.2.1.2 < 0 ∨ z.1.1 < 2 * z.1.2.1.1)} with hA
  have c2 : Continuous fun z : OMA.S_mo_291783.layers UU => z.1.2.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have c1 : Continuous fun z : OMA.S_mo_291783.layers UU => z.1.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have ch : Continuous fun z : OMA.S_mo_291783.layers UU => z.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hopen : IsOpen A :=
    (isOpen_lt c2 continuous_const).inter ((isOpen_lt c2 continuous_const).union
      (isOpen_lt ch (continuous_const.mul c1)))
  have hB : A = {z | z.1.2.1.2 ≤ 1 / 2 ∧ ((z.1.1 ≤ 0 ∧ z.1.2.1.2 ≤ 0) ∨ z.1.1 ≤ 2 * z.1.2.1.1)} := by
    ext ⟨⟨hgt, x⟩, hz⟩
    simp only [hA, Set.mem_setOf_eq]
    have hx := mem_Xs x.1 x.2
    rcases hz with ⟨h0, hcl⟩ | ⟨⟨k, hk⟩, hnot⟩
    · have hc := closure_sub x hcl
      simp only at h0 hc ⊢
      subst h0
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨by linarith, Or.inl ⟨le_refl _, h2.le⟩⟩
        · refine ⟨?_, Or.inr h2.le⟩
          rcases hc with hc | hc <;> linarith
      · rintro ⟨h1, ⟨-, h2⟩ | h2⟩
        · refine ⟨by linarith, ?_⟩
          rcases eq_or_lt_of_le h2 with h3 | h3
          · right
            rcases hx with hx | hx | hx | ⟨⟨n, hn⟩, -⟩
            · linarith
            · linarith
            · linarith [hx.2]
            · rw [hn]; positivity
          · left; exact h3
        · refine ⟨by linarith, ?_⟩
          rcases hc with hc | hc
          · rcases eq_or_lt_of_le hc with h3 | h3
            · right
              rcases hx with hx | hx | hx | ⟨⟨n, hn⟩, -⟩
              · linarith
              · linarith
              · linarith [hx.2]
              · rw [hn]; positivity
            · left; exact h3
          · linarith
    · simp only [UU, Set.mem_setOf_eq, not_or, not_lt] at hnot hk ⊢
      have hpos : 0 < hgt := by rw [hk]; positivity
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · linarith [hnot.1]
        · rcases hx with hx | hx | hx | ⟨⟨n, hn⟩, hn2⟩
          · linarith [hnot.1]
          · linarith
          · rw [hx.1] at h2; linarith
          · exact ⟨hn2.2, Or.inr h2.le⟩
      · rintro ⟨h1, ⟨h2, -⟩ | h2⟩
        · linarith
        · refine ⟨by linarith, Or.inr ?_⟩
          rcases eq_or_lt_of_le h2 with h3 | h3
          · exfalso
            rcases hx with hx | hx | hx | ⟨⟨n, hn⟩, hn2⟩
            · linarith [hnot.1]
            · linarith
            · rw [hx.1] at h3; linarith
            · rw [hk, hn] at h3
              field_simp at h3
              have : ((2 * n + 1 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) := by push_cast; linarith
              have := Nat.cast_injective this
              omega
          · exact h3
  have hclosed : IsClosed A := by
    rw [hB]
    exact (isClosed_le c2 continuous_const).inter
      (((isClosed_le ch continuous_const).inter (isClosed_le c2 continuous_const)).union
        (isClosed_le ch (continuous_const.mul c1)))
  have x1 : ((0 : ℝ), (-1 : ℝ)) ∈ Xs := Or.inl (Set.mem_iUnion.2 ⟨0, Or.inl (by simp [P])⟩)
  have x2 : ((0 : ℝ), (2 : ℝ)) ∈ Xs := Or.inr (Or.inl (by norm_num))
  have m1 : ((0 : ℝ), (⟨_, x1⟩ : Xs)) ∈ OMA.S_mo_291783.layers UU :=
    Or.inl ⟨rfl, subset_closure (Or.inl (by norm_num))⟩
  have m2 : ((0 : ℝ), (⟨_, x2⟩ : Xs)) ∈ OMA.S_mo_291783.layers UU :=
    Or.inl ⟨rfl, subset_closure (Or.inr (by norm_num))⟩
  have := h Xs UU UU_open A ⟨hclosed, hopen⟩ ⟨⟨_, m1⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, rfl⟩
    (show (⟨_, m2⟩ : OMA.S_mo_291783.layers UU) ∈ OMA.S_mo_291783.base UU from rfl)
  norm_num [hA] at this
