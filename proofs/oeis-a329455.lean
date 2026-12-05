import OMAStatements.S_oeis_a329455

namespace OMA.S_oeis_a329455

lemma not_prime_of_factor {q m : ℕ} (hq : q.Prime) (hm : q < m) (hd : q ∣ m) : ¬m.Prime := by
  intro h
  rcases (Nat.dvd_prime h).mp hd with h1 | h2
  · exact hq.ne_one h1
  · omega

lemma coprime_of_modeq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) : a.Coprime m := by
  rw [← ZMod.coprime_mod_iff_coprime, show a % m = b % m from h, ZMod.coprime_mod_iff_coprime]
  exact hb

lemma family_modulus (t : ℕ) (s : Finset ℕ) (hs : t ∉ s) :
    ∃ m r : ℕ, 0 < m ∧ r.Coprime m ∧ ∀ p : ℕ, m + t < p → p ≡ r [MOD m] →
      ∀ u ∈ s, ¬Nat.Prime (p - t + u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by decide, by decide, by simp⟩
  | @insert u s hu ih =>
    have hut : u ≠ t := by
      intro h
      exact hs (h ▸ Finset.mem_insert_self u s)
    have hts : t ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    obtain ⟨m, r, hm, hr, hold⟩ := ih hts
    obtain ⟨q, hq', hq⟩ := Nat.exists_infinite_primes (m + u + t + 1)
    have hcm : q.Coprime m := hq.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd hm h
      omega
    let c := Nat.chineseRemainder hcm (q + t - u) r
    have hqc : (q + t - u).Coprime q := hq.coprime_iff_not_dvd.mpr (by
      intro h
      obtain ⟨k, hk⟩ := h
      rcases k with _ | _ | k
      · simp at hk
        omega
      · simp at hk
        omega
      · simp [Nat.mul_add] at hk
        omega) |>.symm
    have hc : c.val.Coprime (m * q) := by
      exact (coprime_of_modeq c.property.2 hr).mul_right (coprime_of_modeq c.property.1 hqc)
    refine ⟨m * q, c.val, Nat.mul_pos hm hq.pos, hc, ?_⟩
    intro p hp hpc v hv
    have hml : m ≤ m * q := by simpa using Nat.mul_le_mul_left m hq.one_lt.le
    have hql : q ≤ m * q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ m by omega)
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · apply not_prime_of_factor hq (by omega)
      apply Nat.modEq_zero_iff_dvd.mp
      have hh : p ≡ q + t - v [MOD q] := (hpc.of_dvd (dvd_mul_left q m)).trans c.property.1
      have ht : (p - t + v) + t ≡ q + t [MOD q] := by
        convert hh.add (Nat.ModEq.refl v) using 1 <;> omega
      have hh' : p - t + v ≡ q [MOD q] := Nat.ModEq.add_right_cancel' t ht
      exact hh'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))
    · exact hold p (by omega) ((hpc.of_dvd (dvd_mul_right m q)).trans c.property.2) v hvs

lemma choose_entry (t B : ℕ) (s : Finset ℕ) (hs : t ∉ s) :
    ∃ x > B, Nat.Prime (x + t) ∧ ∀ u ∈ s, ¬Nat.Prime (x + u) := by
  obtain ⟨m, r, hm, hr, hh⟩ := family_modulus t s hs
  obtain ⟨p, hp, hprime, hc⟩ := Nat.forall_exists_prime_gt_and_modEq (m + t + B) (Nat.ne_of_gt hm) hr
  refine ⟨p - t, by omega, ?_, hh p (by omega) hc⟩
  rwa [Nat.sub_add_cancel (by omega : t ≤ p)]

def PatternPrefix (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i j, i < j → j < n → f i < f j ∧
    (Nat.Prime (f i + f j) ↔ j = i + 1 ∧ j % 4 ≠ 0)

lemma pattern_step (n : ℕ) (f : ℕ → ℕ) (hf : PatternPrefix n f) :
    ∃ g, PatternPrefix (n+1) g ∧ ∀ i < n, g i = f i := by
  let B := (Finset.range n).sup f
  have hB (i : ℕ) (hi : i < n) : f i ≤ B := Finset.le_sup (f := f) (Finset.mem_range.mpr hi)
  let t := if n % 4 = 0 then B+1 else f (n-1)
  have t_spec (i : ℕ) (hi : i < n) : f i = t ↔ n = i + 1 ∧ n % 4 ≠ 0 := by
    by_cases h : n % 4 = 0
    · simp only [t, if_pos h, h, ne_eq, not_true_eq_false, and_false, iff_false]
      have := hB i hi
      omega
    · simp only [t, if_neg h, h, and_true, ne_eq, not_false_eq_true]
      constructor
      · intro he
        by_contra! hn
        have hh := (hf i (n-1) (by omega) (by omega)).1
        omega
      · intro hn
        rw [show n-1 = i by omega]
  let s := ((Finset.range n).image f).erase t
  obtain ⟨x, hx, hp, hcomp⟩ := choose_entry t B s (Finset.notMem_erase t _)
  let g := Function.update f n x
  have he (i : ℕ) (hi : i < n) : g i = f i :=
    Function.update_of_ne (by omega : i ≠ n) x f
  refine ⟨g, ?_, he⟩
  intro i j hij hj
  by_cases h : j < n
  · rw [he i (hij.trans h), he j h]
    exact hf i j hij h
  · have hjn : j = n := by omega
    subst j
    have hg : g n = x := Function.update_self n x f
    rw [he i hij, hg]
    refine ⟨(hB i hij).trans_lt hx, ?_⟩
    rw [← t_spec i hij, Nat.add_comm (f i)]
    by_cases ht : f i = t
    · simp [ht, hp]
    · have hs : f i ∈ s := Finset.mem_erase.mpr
        ⟨ht, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, rfl⟩⟩
      simp [ht, hcomp _ hs]

lemma window_count (n : ℕ) :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun p => p.1 < p.2 ∧ p.2.val = p.1.val + 1 ∧ (n + p.2.val) % 4 ≠ 0)).card = 3 := by
  have h : ∀ m : Fin 4, ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun p => p.1 < p.2 ∧ p.2.val = p.1.val + 1 ∧ (m.val + p.2.val) % 4 ≠ 0)).card = 3 := by decide
  convert h ⟨n % 4, by omega⟩ using 1
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show (n % 4 + p.2.val) % 4 = (n + p.2.val) % 4 by omega]

lemma existence_from_pattern (a : ℕ → ℕ) (ha : StrictMono a)
    (hp : ∀ i j : ℕ, i < j → (Nat.Prime (a i + a j) ↔ j = i+1 ∧ j % 4 ≠ 0)) :
    Admissible a := by
  refine ⟨ha.injective, fun n => ?_⟩
  convert window_count n using 1
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : p.1 < p.2
  · have hlt : n + p.1.val < n + p.2.val := by exact Nat.add_lt_add_left h n
    simp only [h, true_and, hp _ _ hlt, Nat.add_assoc, Nat.add_right_inj]
  · simp [h]

lemma prefix_chain (P : ℕ → (ℕ → ℕ) → Prop) (f₀ : ℕ → ℕ) (h₀ : P 0 f₀)
    (step : ∀ n f, P n f → ∃ g, P (n+1) g ∧ ∀ i < n, g i = f i) :
    ∃ a : ℕ → ℕ, ∀ n, ∃ f, P n f ∧ ∀ i < n, a i = f i := by
  classical
  let next (n : ℕ) (f : { f // P n f }) := step n f.val f.property
  let F (n : ℕ) : { f // P n f } := Nat.rec ⟨f₀, h₀⟩
    (fun n f => ⟨(next n f).choose, (next n f).choose_spec.1⟩) n
  have eqstep (n i : ℕ) (hi : i < n) : (F (n+1)).val i = (F n).val i :=
    (next n (F n)).choose_spec.2 i hi
  refine ⟨fun i => (F (i+1)).val i, fun n => ⟨(F n).val, (F n).property, ?_⟩⟩
  intro i hi
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [eqstep n i h, ← ih h]
    · have he : i = n := by omega
      subst i
      rfl

lemma admissible_exists : ∃ a, Admissible a := by
  have h₀ : PatternPrefix 0 (fun _ => 0) := by
    intro i j hij hj
    omega
  obtain ⟨a, ha⟩ := prefix_chain PatternPrefix (fun _ => 0) h₀ pattern_step
  have hh (i j : ℕ) (hij : i < j) : a i < a j ∧
      (Nat.Prime (a i + a j) ↔ j = i+1 ∧ j % 4 ≠ 0) := by
    obtain ⟨f, hf, he⟩ := ha (j+1)
    rw [he i (by omega), he j (by omega)]
    exact hf i j hij (by omega)
  exact ⟨a, existence_from_pattern a (fun _ _ h => (hh _ _ h).1) (fun _ _ h => (hh _ _ h).2)⟩

def Extendible (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ b, Admissible b ∧ ∀ i < n, f i = b i

def BestPrefix (n : ℕ) (f : ℕ → ℕ) : Prop :=
  Extendible n f ∧ ∀ b, Admissible b → ∀ j < n, (∀ i < j, f i = b i) → f j ≤ b j

lemma least_from_nonempty (hne : ∃ b, Admissible b) :
    ∃ a : ℕ → ℕ, Admissible a ∧ ∀ b : ℕ → ℕ, Admissible b →
      a = b ∨ Pi.Lex (β := fun _ : ℕ => ℕ) Nat.lt (fun {_i} x y => x < y) a b := by
  classical
  have h₀ : BestPrefix 0 (fun _ => 0) := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨⟨b, hb, fun i hi => by omega⟩, fun b hb j hj => by omega⟩
  have step (n : ℕ) (f : ℕ → ℕ) (hf : BestPrefix n f) :
      ∃ g, BestPrefix (n+1) g ∧ ∀ i < n, g i = f i := by
    let Q (k : ℕ) := ∃ b, Admissible b ∧ (∀ i < n, f i = b i) ∧ b n = k
    have hQ : ∃ k, Q k := by
      obtain ⟨b, hb, hbf⟩ := hf.1
      exact ⟨b n, b, hb, hbf, rfl⟩
    obtain ⟨g, hg, hgf, hgn⟩ := Nat.find_spec hQ
    refine ⟨g, ⟨⟨g, hg, fun _ _ => rfl⟩, ?_⟩, fun i hi => (hgf i hi).symm⟩
    intro b hb j hj he
    by_cases h : j < n
    · rw [← hgf j h]
      exact hf.2 b hb j h (fun i hi => (hgf i (hi.trans h)).trans (he i hi))
    · have e : j = n := by omega
      subst j
      rw [hgn]
      exact Nat.find_min' hQ ⟨b, hb, fun i hi => (hgf i hi).trans (he i hi), rfl⟩
  obtain ⟨a, ha⟩ := prefix_chain BestPrefix (fun _ => 0) h₀ step
  have approx (n : ℕ) : ∃ b, Admissible b ∧ ∀ i < n, a i = b i := by
    obtain ⟨f, hf, he⟩ := ha n
    obtain ⟨b, hb, hh⟩ := hf.1
    exact ⟨b, hb, fun i hi => (he i hi).trans (hh i hi)⟩
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    obtain ⟨b, hb, he⟩ := approx (max i j + 1)
    apply hb.1
    rw [← he i (by omega), ← he j (by omega), hij]
  · intro n
    obtain ⟨b, hb, he⟩ := approx (n+5)
    convert hb.2 n using 1
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he (n + p.1.val) (by have := p.1.isLt; omega),
        he (n + p.2.val) (by have := p.2.isLt; omega)]
  · intro b hb
    by_cases h : a = b
    · exact Or.inl h
    · have hx : ∃ i, a i ≠ b i := by
        by_contra! hc
        exact h (funext hc)
      let j := Nat.find hx
      have he : ∀ i < j, a i = b i := fun i hi => not_not.mp (Nat.find_min hx hi)
      obtain ⟨f, hf, hh⟩ := ha (j+1)
      have hj : j < j+1 := by omega
      have hl : a j ≤ b j := by
        rw [hh j hj]
        exact hf.2 b hb j hj (fun i hi => (hh i (hi.trans hj)).symm.trans (he i hi))
      exact Or.inr ⟨j, he, lt_of_le_of_ne hl (Nat.find_spec hx)⟩

end OMA.S_oeis_a329455

theorem OMA.solution : type_of% @OMA.S_oeis_a329455.main := by
  exact OMA.S_oeis_a329455.least_from_nonempty OMA.S_oeis_a329455.admissible_exists