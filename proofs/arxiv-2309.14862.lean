import OMAStatements.S_arxiv_2309_14862

open OMA.S_arxiv_2309_14862
open scoped BigOperators

namespace OMA.Steiner

abbrev E := EuclideanSpace ℝ (Fin 56)
abbrev L := E →L[ℝ] ℝ
abbrev Block {n : ℕ} (B : Finset (Finset (Fin n))) := ↥B
abbrev Word {n : ℕ} (B : Finset (Finset (Fin n))) := ↥(steinerTripleCode B)

lemma uniqueBlock {n : ℕ} {B : Finset (Finset (Fin n))} (h : IsSteinerTripleSystem B)
    {c b : Finset (Fin n)} (hb : b ∈ B) (hc : c ∈ steinerTripleCode B) {i j : Fin n}
    (hij : i ≠ j) (hi : i ∈ b) (hj : j ∈ b) (hi' : i ∈ c) (hj' : j ∈ c) : c = b := by
  obtain ⟨a, ha, hu⟩ := h.2 i j hij
  rw [hu b ⟨hb, hi, hj⟩]
  apply hu
  refine ⟨?_, hi', hj'⟩
  simp only [steinerTripleCode, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hc
  rcases hc with rfl | hc | ⟨k, rfl⟩
  · simp at hi'
  · exact hc
  · simp_all

lemma codeBlock {n : ℕ} {B : Finset (Finset (Fin n))} {b : Finset (Fin n)}
    (hb : b ∈ B) : b ∈ steinerTripleCode B := by
  simp [steinerTripleCode, hb]

lemma codeSingle {n : ℕ} {B : Finset (Finset (Fin n))} (i : Fin n) :
    {i} ∈ steinerTripleCode B := by
  simp [steinerTripleCode]

lemma someUpper {α : Type} [Finite α] (f : α → ℝ) : ∃ L : ℝ, 0 < L ∧ ∀ a, f a < L := by
  obtain ⟨L, hL⟩ : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  exact ⟨max L 0 + 1, by positivity, fun a => by linarith [hL (Set.mem_range_self a), le_max_left L 0]⟩

def Good (S : Set E) : Prop := IsOpen S ∧ Convex ℝ S

lemma goodCut (f : L) (v : ℝ) : Good {x | f x < v} :=
  ⟨isOpen_lt f.continuous continuous_const, (convex_Iio v).linear_preimage f.toLinearMap⟩

lemma goodInter {S T : Set E} (hs : Good S) (ht : Good T) : Good (S ∩ T) :=
  ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩

lemma goodAll {α : Type} [Finite α] (F : α → Set E) (hF : ∀ a, Good (F a)) :
    Good {x | ∀ a, x ∈ F a} := by
  have he : {x | ∀ a, x ∈ F a} = ⋂ a, F a := by ext x; simp
  rw [he]
  exact ⟨isOpen_iInter_of_finite (fun a => (hF a).1), convex_iInter (fun a => (hF a).2)⟩

lemma goodSome {α : Type} [Finite α] (P : α → Prop) (F : α → Set E)
    (hF : ∀ a, Good (F a)) : Good {x | ∀ a, P a → x ∈ F a} := by
  have he : {x | ∀ a, P a → x ∈ F a} = {x | ∀ a : Subtype P, x ∈ F a.val} := by
    ext x
    exact ⟨fun h a => h a.val a.property, fun h a ha => h ⟨a, ha⟩⟩
  rw [he]
  exact goodAll (fun a : Subtype P => F a.val) (fun a => hF a.val)

lemma goodCutPlus (f s : L) (v m : ℝ) : Good {x | f x < v + m * s x} := by
  have he : {x | f x < v + m * s x} = {x | (f - m • s) x < v} := by
    ext x
    simp
    constructor <;> intro h <;> linarith
  rw [he]
  exact goodCut _ _

set_option maxHeartbeats 800000 in
lemma fromCuts {n : ℕ} {B : Finset (Finset (Fin n))} (hs : IsSteinerTripleSystem B)
    (p : Word B → E) (e : Fin n → L) (S : Block B → L) (H : (b : Block B) → ↥b.val → L)
    (he₀ : ∀ c i, i ∈ c.val → e i (p c) = 0)
    (he₁ : ∀ c i, i ∉ c.val → 1 ≤ e i (p c))
    (hS : ∀ b c, c.val ≠ b.val → 1 ≤ S b (p c))
    (hS₀ : ∀ b c, c.val = b.val → S b (p c) = 0)
    (hH₀ : ∀ b a c, c.val = b.val → H b a (p c) = 0)
    (hH : ∀ b a c (i : Fin n), c.val ≠ b.val → i ∈ c.val → i ∈ b.val → a.val ≠ i →
      H b a (p c) ≤ -1)
    (hsum : ∀ (b : Block B) (x : E), ∑ a : ↥b.val, H b a x = S b x) :
    HasOpenConvexRealization (steinerTripleCode B) 56 := by
  classical
  obtain ⟨l, hl, hle⟩ := someUpper (fun z : Word B × Fin n => e z.2 (p z.1))
  obtain ⟨m, hm, hlH⟩ := someUpper (fun z : (Σ b : Block B, ↥b.val) × Word B => H z.1.1 z.1.2 (p z.2))
  let M : ℝ := l + m + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := 1 / (12 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδM : M * (3 * δ) = 1/4 := by
    dsimp [δ]
    field_simp [ne_of_gt hM]
    norm_num
  let P (b d : Block B) (a : ↥d.val) : Prop :=
    d ≠ b ∧ (∃ i ∈ b.val, i ∈ d.val) ∧ a.val ∉ b.val
  let g (b : Block B) (i : Fin n) : L := if i ∈ b.val then e i else -e i
  let v (b : Block B) (i : Fin n) : ℝ := if i ∈ b.val then 1/4 else -3/4
  let W₁ : Set E := {x | ∀ (b : Block B) (i : Fin n), g b i x < v b i + M * S b x}
  let W₂ : Set E := {x | ∀ (b d : Block B) (a : ↥d.val), P b d a → H d a x < -1/2 + M * S b x}
  let W := W₁ ∩ W₂
  have hW : Good W := by
    apply goodInter
    · exact goodAll (fun b : Block B => {x | ∀ i : Fin n, g b i x < v b i + M * S b x})
        (fun b => goodAll (fun i : Fin n => {x | g b i x < v b i + M * S b x})
          (fun i => goodCutPlus _ _ _ _))
    · exact goodAll (fun b : Block B => {x | ∀ (d : Block B) (a : ↥d.val), P b d a → H d a x < -1/2 + M * S b x})
        (fun b => goodAll (fun d : Block B => {x | ∀ a : ↥d.val, P b d a → H d a x < -1/2 + M * S b x})
          (fun d => goodSome (P b d) (fun a : ↥d.val => {x | H d a x < -1/2 + M * S b x})
            (fun a => goodCutPlus _ _ _ _)))
  have hepos (c : Word B) (i : Fin n) : 0 ≤ e i (p c) := by
    by_cases hi : i ∈ c.val
    · rw [he₀ c i hi]
    · linarith [he₁ c i hi]
  have hWp (c : Word B) : p c ∈ W := by
    constructor
    · intro b i
      by_cases h : c.val = b.val
      · rw [hS₀ b c h, mul_zero, add_zero]
        by_cases hi : i ∈ b.val
        · simp [g, v, hi, he₀ c i (by rwa [h])]
        · simp only [g, v, hi, if_false, neg_apply]
          linarith [he₁ c i (by rwa [h])]
      · have hh := hle (c, i)
        have ht := mul_le_mul_of_nonneg_left (hS b c h) hM.le
        dsimp at hh
        rw [mul_one] at ht
        dsimp [M] at ht
        by_cases hi : i ∈ b.val
        · simp only [g, v, hi, if_true]
          linarith
        · simp only [g, v, hi, if_false, neg_apply]
          linarith [hepos c i]
    · intro b d a hd
      rcases hd with ⟨hdb, ⟨i, hib, hid⟩, hab⟩
      by_cases h : c.val = b.val
      · have hcd : c.val ≠ d.val := by
          intro h'
          exact hdb (Subtype.ext (h'.symm.trans h))
        have hai : a.val ≠ i := fun eq => hab (by rwa [eq])
        have hh := hH d a c i hcd (by rwa [h]) hid hai
        rw [hS₀ b c h, mul_zero, add_zero]
        linarith
      · have hh := hlH (⟨d, a⟩, c)
        have ht := mul_le_mul_of_nonneg_left (hS b c h) hM.le
        dsimp at hh
        rw [mul_one] at ht
        dsimp [M] at ht
        linarith
  let U (i : Fin n) : Set E := W ∩ {x | e i x < 1/2} ∩
    {x | ∀ b : Block B, i ∈ b.val → ∀ a : ↥b.val, a.val ≠ i → H b a x < δ}
  have hU (i : Fin n) : Good (U i) := by
    apply goodInter (goodInter hW (goodCut _ _))
    exact goodSome (fun b : Block B => i ∈ b.val)
      (fun b : Block B => {x | ∀ a : ↥b.val, a.val ≠ i → H b a x < δ})
      (fun b => goodSome (fun a : ↥b.val => a.val ≠ i)
        (fun a => {x | H b a x < δ}) (fun a => goodCut _ _))
  have hn (c : Word B) (i : Fin n) : p c ∈ U i ↔ i ∈ c.val := by
    constructor
    · rintro ⟨⟨_, hi⟩, _⟩
      by_contra hni
      change e i (p c) < 1/2 at hi
      linarith [he₁ c i hni]
    · intro hi
      refine ⟨⟨hWp c, ?_⟩, ?_⟩
      · change e i (p c) < 1/2
        rw [he₀ c i hi]
        norm_num
      · intro b hib a hai
        by_cases hf : c.val = b.val
        · rw [hH₀ b a c hf]
          exact hδ
        · linarith [hH b a c i hf hi hib hai]
  have hpair (x : E) (b : Block B) (i j : Fin n) (hij : i ≠ j)
      (hi : i ∈ b.val) (hj : j ∈ b.val) (hui : x ∈ U i) (huj : x ∈ U j) :
      ∀ k, x ∈ U k ↔ k ∈ b.val := by
    have hHlt (a : ↥b.val) : H b a x < δ := by
      by_cases ha : a.val = i
      · exact huj.2 b hj a (fun e => hij (ha.symm.trans e))
      · exact hui.2 b hi a ha
    have hSlt : S b x < 3 * δ := by
      rw [← hsum b x]
      have ha : Nonempty ↥b.val := ⟨⟨i, hi⟩⟩
      have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset ↥b.val))
        Finset.univ_nonempty (fun a _ => hHlt a)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hs.1 b.val b.property, nsmul_eq_mul] using hlt
    have hbound : M * S b x < 1/4 := by
      rw [← hδM]
      exact mul_lt_mul_of_pos_left hSlt hM
    have hw : x ∈ W := hui.1.1
    intro k
    have hh : g b k x < v b k + M * S b x := hw.1 b k
    constructor
    · intro huk
      by_contra hk
      have he : e k x < 1/2 := huk.1.2
      simp only [g, v, hk, if_false, neg_apply] at hh
      linarith
    · intro hk
      refine ⟨⟨hw, ?_⟩, ?_⟩
      · change e k x < 1/2
        simp only [g, v, hk, if_true] at hh
        linarith
      · intro d hkd a hak
        by_cases hdb : d = b
        · subst d
          exact hHlt a
        · have ha : a.val ∉ b.val := by
            intro ha
            have hEq := uniqueBlock hs b.property (codeBlock d.property) hak ha hk a.property hkd
            exact hdb (Subtype.ext hEq)
          have hdd : H d a x < -1/2 + M * S b x := hw.2 b d a ⟨hdb, ⟨k, hk, hkd⟩, ha⟩
          linarith
  refine ⟨U, hU, ?_⟩
  ext c
  change (∃ x : E, ∀ i, x ∈ U i ↔ i ∈ c) ↔ c ∈ steinerTripleCode B
  refine ⟨?_, fun hc => ⟨p ⟨c, hc⟩, hn ⟨c, hc⟩⟩⟩
  rintro ⟨x, hx⟩
  by_cases hbig : 2 ≤ c.card
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < c.card by omega)
    obtain ⟨b, hb, _⟩ := hs.2 i j hij
    have heq : c = b := by
      ext k
      exact (hx k).symm.trans (hpair x ⟨b, hb.1⟩ i j hij hb.2.1 hb.2.2 ((hx i).2 hi) ((hx j).2 hj) k)
    rw [heq]
    exact codeBlock hb.1
  · rcases Nat.eq_zero_or_pos c.card with h0 | hp
    · rw [Finset.card_eq_zero.mp h0]
      simp [steinerTripleCode]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : c.card = 1)
      exact codeSingle i

set_option maxHeartbeats 800000 in
lemma cutsExist {n : ℕ} {B : Finset (Finset (Fin n))} (hs : IsSteinerTripleSystem B)
    (p : Word B → E) (e : Fin n → L) (q : Fin n → Fin n → L)
    (he₀ : ∀ c i, i ∈ c.val → e i (p c) = 0)
    (he₁ : ∀ c i, i ∉ c.val → 1 ≤ e i (p c))
    (hq : ∀ c j k, q j k (p c) = e j (p c) * e k (p c)) :
    HasOpenConvexRealization (steinerTripleCode B) 56 := by
  classical
  have hpair (b : Block B) (a : ↥b.val) : ∃ j k : Fin n, j ≠ k ∧ b.val.erase a.val = {j,k} := by
    apply Finset.card_eq_two.mp
    rw [Finset.card_erase_of_mem a.property, hs.1 b.val b.property]
  choose j k hjk hpair using hpair
  let F (b : Block B) (a : ↥b.val) : L := q (j b a) (k b a)
  let S (b : Block B) : L := ∑ a : ↥b.val, F b a
  let H (b : Block B) (a : ↥b.val) : L := (4 : ℝ) • F b a - S b
  have hSval (b : Block B) (x : E) : S b x = ∑ a : ↥b.val, F b a x := by
    simp [S]
  have hHval (b : Block B) (a : ↥b.val) (x : E) : H b a x = 4 * F b a x - S b x := by
    simp [H]
  have hFval (b : Block B) (a : ↥b.val) (c : Word B) : F b a (p c) = e (j b a) (p c) * e (k b a) (p c) :=
    hq c (j b a) (k b a)
  have hjmem (b : Block B) (a : ↥b.val) : j b a ∈ b.val.erase a.val := by rw [hpair]; simp
  have hkmem (b : Block B) (a : ↥b.val) : k b a ∈ b.val.erase a.val := by rw [hpair]; simp
  have hepos (c : Word B) (i : Fin n) : 0 ≤ e i (p c) := by
    by_cases hi : i ∈ c.val
    · rw [he₀ c i hi]
    · linarith [he₁ c i hi]
  have hFpos (b : Block B) (a : ↥b.val) (c : Word B) : 0 ≤ F b a (p c) := by
    rw [hFval]
    exact mul_nonneg (hepos _ _) (hepos _ _)
  have hFzero (b : Block B) (a : ↥b.val) (c : Word B) (i : Fin n)
      (hi : i ∈ b.val.erase a.val) (hic : i ∈ c.val) : F b a (p c) = 0 := by
    rw [hFval]
    rw [hpair] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h
    · rw [← h, he₀ c i hic, zero_mul]
    · rw [← h, he₀ c i hic, mul_zero]
  have hS₀ (b : Block B) (c : Word B) (h : c.val = b.val) : S b (p c) = 0 := by
    rw [hSval]
    apply Finset.sum_eq_zero
    intro a ha
    exact hFzero b a c _ (hjmem b a) (by rw [h]; exact Finset.mem_of_mem_erase (hjmem b a))
  have hS₁ (b : Block B) (c : Word B) (h : c.val ≠ b.val) : 1 ≤ S b (p c) := by
    have ha : ∃ a : ↥b.val, ∀ i ∈ b.val.erase a.val, i ∉ c.val := by
      by_cases hbc : ∃ i ∈ b.val, i ∈ c.val
      · obtain ⟨a, hab, hac⟩ := hbc
        refine ⟨⟨a, hab⟩, fun i hi hic => h ?_⟩
        rcases Finset.mem_erase.mp hi with ⟨hia, hib⟩
        exact uniqueBlock hs b.property c.property hia hib hab hic hac
      · have hne : b.val.Nonempty := Finset.card_pos.mp (by rw [hs.1 b.val b.property]; decide)
        obtain ⟨a, hab⟩ := hne
        exact ⟨⟨a, hab⟩, fun i hi hic => hbc ⟨i, Finset.mem_of_mem_erase hi, hic⟩⟩
    obtain ⟨a, ha⟩ := ha
    have hf : 1 ≤ F b a (p c) := by
      rw [hFval, ← one_mul (1 : ℝ)]
      exact mul_le_mul (he₁ c _ (ha _ (hjmem b a))) (he₁ c _ (ha _ (hkmem b a))) zero_le_one (hepos _ _)
    rw [hSval]
    exact hf.trans (Finset.single_le_sum (fun z _ => hFpos b z c) (Finset.mem_univ a))
  refine fromCuts hs p e S H he₀ he₁ hS₁ hS₀ ?_ ?_ ?_
  · intro b a c h
    rw [hHval, hS₀ b c h, hFzero b a c _ (hjmem b a) (by rw [h]; exact Finset.mem_of_mem_erase (hjmem b a))]
    ring
  · intro b a c i h hic hib hai
    rw [hHval, hFzero b a c i (Finset.mem_erase.mpr ⟨Ne.symm hai, hib⟩) hic]
    linarith [hS₁ b c h]
  · intro b x
    simp only [hHval, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, hs.1 b.val b.property, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← hSval]
    ring

lemma codeCard {n : ℕ} {B : Finset (Finset (Fin n))} (h : IsSteinerTripleSystem B)
    {c : Finset (Fin n)} (hc : c ∈ steinerTripleCode B) : c.card ≤ 3 := by
  simp only [steinerTripleCode, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hc
  rcases hc with rfl | hc | ⟨i, rfl⟩
  · simp
  · rw [h.1 c hc]
  · simp

noncomputable def coord (i : Fin 8 × Fin 7) : L :=
  PiLp.proj 2 (fun _ : Fin 56 => ℝ) (finProdFinEquiv i)

noncomputable def node (p : Polynomial ℝ) : E :=
  WithLp.toLp 2 (fun z => let (a,b) := (finProdFinEquiv.symm z : Fin 8 × Fin 7)
    (if a.val < 7 then p.coeff a.val else 1) * p.coeff b.val)

lemma coord_node (p : Polynomial ℝ) (a : Fin 8) (b : Fin 7) :
    coord (a,b) (node p) = (if a.val < 7 then p.coeff a.val else 1) * p.coeff b.val := by
  change (let (a,b) := finProdFinEquiv.symm (finProdFinEquiv (a,b));
    (if (a : Fin 8).val < 7 then p.coeff a.val else 1) * p.coeff (b : Fin 7).val) = _
  rw [Equiv.symm_apply_apply]

noncomputable def ev (t : ℝ) : L := ∑ b : Fin 7, t ^ b.val • coord (7,b)

noncomputable def ev₂ (s t : ℝ) : L := ∑ a : Fin 7, ∑ b : Fin 7,
  (s ^ a.val * t ^ b.val) • coord (a.castSucc,b)

lemma eval_sum (p : Polynomial ℝ) (hp : p.natDegree < 7) (t : ℝ) :
    p.eval t = ∑ b : Fin 7, t ^ b.val * p.coeff b.val := by
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => t ^ b * p.coeff b) 7]
  rw [Polynomial.eval_eq_sum_range' hp]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma ev_node (p : Polynomial ℝ) (hp : p.natDegree < 7) (t : ℝ) : ev t (node p) = p.eval t := by
  rw [eval_sum p hp]
  simp [ev, coord_node]

lemma ev₂_node (p : Polynomial ℝ) (hp : p.natDegree < 7) (s t : ℝ) :
    ev₂ s t (node p) = p.eval s * p.eval t := by
  rw [eval_sum p hp s, eval_sum p hp t, Finset.sum_mul]
  simp only [ev₂, sum_apply, smul_apply, coord_node, Fin.val_castSucc, Fin.is_lt, if_true,
    smul_eq_mul, Finset.mul_sum]
  congr 1
  ext a
  congr 1
  ext b
  ring

noncomputable def poly {n : ℕ} (c : Finset (Fin n)) : Polynomial ℝ :=
  ∏ i ∈ c, (Polynomial.X - Polynomial.C (i.val : ℝ)) ^ 2

lemma polyDegree {n : ℕ} (c : Finset (Fin n)) (hc : c.card ≤ 3) : (poly c).natDegree < 7 := by
  have h := Polynomial.natDegree_prod_le c (fun i : Fin n => (Polynomial.X - Polynomial.C (i.val : ℝ)) ^ 2)
  rw [Finset.sum_congr rfl (fun i hi => show ((Polynomial.X - Polynomial.C (i.val : ℝ)) ^ 2).natDegree = 2 by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C])] at h
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
  unfold poly
  omega

lemma sqDiff {n : ℕ} (i j : Fin n) (h : i ≠ j) : 1 ≤ ((i.val : ℝ) - j.val)^2 := by
  have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    nlinarith [mul_nonneg (show 0 ≤ (j.val : ℝ) - i.val - 1 by linarith) (show 0 ≤ (j.val : ℝ) - i.val + 1 by linarith)]
  · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
    nlinarith [mul_nonneg (show 0 ≤ (i.val : ℝ) - j.val - 1 by linarith) (show 0 ≤ (i.val : ℝ) - j.val + 1 by linarith)]

lemma polyValue {n : ℕ} (c : Finset (Fin n)) (i : Fin n) :
    (i ∈ c → (poly c).eval (i.val : ℝ) = 0) ∧ (i ∉ c → 1 ≤ (poly c).eval (i.val : ℝ)) := by
  have h : (poly c).eval (i.val : ℝ) = ∏ j ∈ c, ((i.val : ℝ) - j.val)^2 := by
    simp [poly, Polynomial.eval_prod]
  rw [h]
  constructor
  · intro hi
    exact Finset.prod_eq_zero hi (by simp)
  · clear h
    induction c using Finset.induction_on with
    | empty => simp
    | insert a c ha ih =>
      intro hni
      have h₁ := sqDiff i a (fun he => hni (he.symm ▸ Finset.mem_insert_self a c))
      have h₂ := ih (fun hc => hni (Finset.mem_insert_of_mem hc))
      rw [Finset.prod_insert ha, ← one_mul (1 : ℝ)]
      exact mul_le_mul h₁ h₂ zero_le_one (by linarith)

lemma universalBound {n : ℕ} {B : Finset (Finset (Fin n))} (hs : IsSteinerTripleSystem B) :
    HasOpenConvexRealization (steinerTripleCode B) 56 := by
  have hd (c : Word B) := polyDegree c.val (codeCard hs c.property)
  refine cutsExist hs (fun c => node (poly c.val)) (fun i => ev i.val) (fun j k => ev₂ j.val k.val) ?_ ?_ ?_
  · intro c i hi
    rw [ev_node _ (hd c)]
    exact (polyValue _ i).1 hi
  · intro c i hi
    rw [ev_node _ (hd c)]
    exact (polyValue _ i).2 hi
  · intro c j k
    rw [ev₂_node _ (hd c), ev_node _ (hd c), ev_node _ (hd c)]

end OMA.Steiner

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_14862.main) := by
  intro h
  obtain ⟨n, B, hB, hn⟩ := h 57 (by omega)
  exact hn 56 (by omega) (OMA.Steiner.universalBound hB)
