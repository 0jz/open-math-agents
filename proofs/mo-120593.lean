import OMAStatements.S_mo_120593

namespace DigitRAM
open OMA.S_mo_120593 Function

abbrev Reg := ℕ → ℕ
abbrev State := ℕ × Reg
def load (a v : ℕ) : Instruction := .inl (.inl a, v)
def ar (op : Fin 5) (a x y : ℕ) : Instruction := .inr (.inl (op,.inl a,.inl x,.inl y))
def br (x y k : ℕ) : Instruction := .inr (.inr (.inl x,.inl y,k))

-- Initialization, candidate generation, digit counting, selection, and termination.
def prog : List Instruction := [
  load 2 1, load 3 2, load 4 3, ar 1 5 0 1, ar 0 6 0 1, ar 0 6 6 3, load 7 0, load 8 0,
  ar 3 9 8 4, ar 0 9 9 2, ar 2 10 9 9, br 10 0 13, br 2 2 38,
  ar 4 10 8 4, br 10 14 20, br 10 2 18, ar 3 9 5 9, br 2 2 20,
  ar 3 9 0 9, br 2 2 20,
  br 9 2 36, br 9 1 36, ar 0 11 0 14, load 12 0,
  br 11 14 33, ar 4 13 11 9, ar 3 11 11 9, br 13 1 29, br 2 2 24,
  br 1 13 31, br 2 2 24, ar 0 12 12 2, br 2 2 24,
  br 12 7 36, ar 0 6 9 14, ar 0 7 12 14,
  ar 0 8 8 2, br 2 2 8, ar 0 0 6 14]

abbrev tick := step prog

def initial (n d : ℕ) : State := (0, fun i => if i = 0 then n else if i = 1 then d else 0)

structure Core (n d j b c : ℕ) (r : Reg) : Prop where
  h0 : r 0 = n
  h1 : r 1 = d
  h2 : r 2 = 1
  h3 : r 3 = 2
  h4 : r 4 = 3
  h5 : r 5 = n-d
  h6 : r 6 = b
  h7 : r 7 = c
  h8 : r 8 = j
  hz : r 14 = 0

lemma init_core (n d : ℕ) : Core n d 0 (n+d+2) 0 ((tick^[8]) (initial n d)).2 := by
  constructor <;> rfl

def idx (j : ℕ) := j / 3 + 1

def candidate (n d j : ℕ) :=
  if j % 3 = 0 then idx j else if j % 3 ≤ 1 then n / idx j else (n - d) / idx j

lemma candidate_index {n i m : ℕ} (hi : 0 < i) (hs : i ≤ n.sqrt) (hm : m < 3) :
    3 * (i - 1) + m < 3 * n.sqrt ∧
      idx (3 * (i - 1) + m) = i ∧ (3 * (i - 1) + m) % 3 = m := by
  unfold idx
  omega

lemma two_digits {n a : ℕ} (ha : 2 ≤ a) (has : n.sqrt < a) (han : a ≤ n) :
    0 < n / a ∧ n / a ≤ n.sqrt ∧
      ∀ d, digitCount n d a = ([n % a, n / a] : List ℕ).count d := by
  have hap : 0 < a := by omega
  have hn : 0 < n := by omega
  have hq : 0 < n / a := Nat.div_pos han hap
  have hqa : n / a < a := (Nat.div_lt_iff_lt_mul hap).2 (Nat.sqrt_lt.1 has)
  have hle : n / a ≤ n.sqrt := Nat.le_sqrt.2 <|
    (Nat.mul_le_mul_left (n / a) hqa.le).trans (Nat.div_mul_le_self n a)
  have hd : Nat.digits a n = [n % a, n / a] := by
    rw [Nat.digits_of_two_le_of_pos ha hn, Nat.digits_of_lt a _ (ne_of_gt hq) hqa]
  exact ⟨hq, hle, fun d => by simp [digitCount, ne_of_gt hn, hd]⟩

def bump (m d : ℕ) : ℕ := if m = d then 1 else 0

lemma count_digit (m d : ℕ) (l : List ℕ) : (m::l).count d = bump m d + l.count d := by
  by_cases h : m = d <;> simp [bump, h] <;> omega

lemma count_pair (u v d : ℕ) : ([u,v] : List ℕ).count d = bump u d + bump v d := by
  rw [count_digit, count_digit]
  simp

-- Every positive count in a base at most n is matched by a scanned candidate.
lemma cover {n d a : ℕ} (ha : 2 ≤ a) (hda : d < a) (han : a ≤ n) (hp : 0 < digitCount n d a) :
    ∃ j < 3 * n.sqrt, 2 ≤ candidate n d j ∧ d < candidate n d j ∧
      digitCount n d a ≤ digitCount n d (candidate n d j) := by
  by_cases hs : a ≤ n.sqrt
  · obtain ⟨hj, hi, hm⟩ := candidate_index (by omega : 0 < a) hs (by decide : 0 < 3)
    have hc : candidate n d (3 * (a - 1) + 0) = a := by
      unfold candidate
      rw [hi, hm, if_pos rfl]
    refine ⟨3 * (a - 1) + 0, hj, ?_⟩
    rw [hc]
    exact ⟨ha,hda,le_rfl⟩
  have hsa : n.sqrt < a := by omega
  obtain ⟨hq, hqs, hdigits⟩ := two_digits ha hsa han
  by_cases hr : n % a = d
  · obtain ⟨hj, hi, hm⟩ := candidate_index hq hqs (by decide : 2 < 3)
    have hn : n - d = (n / a) * a := by have := Nat.mod_add_div n a; rw [hr, Nat.mul_comm a] at this; omega
    have hc : candidate n d (3 * (n / a - 1) + 2) = a := by
      simp [candidate, hi, hm, hn, Nat.mul_comm (n / a) a, Nat.mul_div_cancel _ hq]
    exact ⟨_, hj, by simpa [hc] using And.intro ha hda⟩
  · have hqd : n / a = d := by
      rw [hdigits, count_pair, bump, if_neg hr, zero_add, bump] at hp
      split at hp <;> omega
    have hd : 0 < d := hqd ▸ hq
    let b := n / d
    have hab : a ≤ b := (Nat.le_div_iff_mul_le hd).2 (by
      rw [← hqd, Nat.mul_comm]; exact Nat.div_mul_le_self n a)
    have hbn : b ≤ n := Nat.div_le_self ..
    have hb : 2 ≤ b := ha.trans hab
    have hbs : n.sqrt < b := hsa.trans_le hab
    have hqb : n / b = d := by
      have hbp : 0 < b := by omega
      apply le_antisymm
      · apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul hbp).2
        have h : n < (d + 1) * a := (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).1 (by omega)
        exact h.trans_le (Nat.mul_le_mul_left _ hab)
      · apply (Nat.le_div_iff_mul_le hbp).2
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self n d
    obtain ⟨hj, hi, hm⟩ := candidate_index hd (by omega : d ≤ n.sqrt) (by decide : 1 < 3)
    have hc : candidate n d (3 * (d - 1) + 1) = b := by simp [candidate, hi, hm, b]
    refine ⟨_, hj, ?_⟩
    rw [hc]
    refine ⟨hb, hda.trans_le hab, ?_⟩
    obtain ⟨_, _, hbdigits⟩ := two_digits hb hbs hbn
    rw [hdigits, hbdigits, count_pair, count_pair]
    simp [bump, hr, hqd, hqb]

lemma length_bound {n b : ℕ} (hb : 2 ≤ b) :
    (Nat.digits b n).length ≤ 4 * ((n.sqrt).sqrt + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.length_digits b n hb hn]
  have hm : Nat.log b n ≤ Nat.log 2 n := Nat.log_anti_left (by decide) hb
  let k := Nat.log 2 n / 4
  have hk : 4 * k ≤ Nat.log 2 n := by dsimp [k]; omega
  have h₁ : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  have h₂ : k ^ 4 ≤ n := calc
    k ^ 4 ≤ (2 ^ k : ℕ) ^ 4 := Nat.pow_le_pow_left h₁ _
    _ = 2 ^ (4 * k) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hk
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h₃ : k ≤ (n.sqrt).sqrt := by
    apply Nat.le_sqrt.2
    apply Nat.le_sqrt.2
    calc k * k * (k * k) = k ^ 4 := by ring
         _ ≤ n := h₂
  dsimp [k] at h₃
  omega

def reach (k : ℕ) (s t : State) : Prop := ∃ l ≤ k, (tick^[l]) s = t

lemma reach_trans {k l : ℕ} {s t u : State} (h : reach k s t) (h' : reach l t u) :
    reach (k+l) s u := by
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := h'
  exact ⟨j+i, by omega, by rw [iterate_add_apply]⟩

lemma reach_up {k l : ℕ} {s t : State} (h : reach k s t) (hk : k ≤ l) : reach l s t := by
  obtain ⟨i, hi, h'⟩ := h
  exact ⟨i, hi.trans hk, h'⟩

lemma reach_one {s t : State} (h : tick s = t) : reach 1 s t := ⟨1, le_rfl, h⟩

lemma square_prep {n d j b c : ℕ} {r : Reg} (h : Core n d j b c r) :
    (tick^[3]) (8,r) = (11,update (update r 9 (idx j)) 10 (idx j * idx j)) := by
  change (11, update (update (update r 9 (r 8 / r 4)) 9 (r 8 / r 4 + r 2)) 10
    ((r 8 / r 4 + r 2) * (r 8 / r 4 + r 2))) = _
  simp [h.h8, h.h4, h.h2, idx]

lemma prep {n d j b c : ℕ} {r : Reg} (h : Core n d j b c r) (hj : idx j * idx j ≤ n) :
    ∃ r', reach 10 (8,r) (20,r') ∧ Core n d j b c r' ∧ r' 9 = candidate n d j := by
  let rr := update (update r 9 (idx j)) 10 (idx j * idx j)
  have hpre : (tick^[4]) (8,r) = (13,rr) := by
    rw [iterate_succ_apply', square_prep h]
    change ((if rr 10 ≤ rr 0 then 13 else 12), rr) = _
    simp [rr, h.h0, hj]
  let rm := update rr 10 (j % 3)
  have hmod : tick (13,rr) = (14,rm) := by
    change (14, update rr 10 (rr 8 % rr 4)) = _
    simp [rm, rr, h.h8,h.h4]
  have h5 : (tick^[5]) (8,r) = (14,rm) := by rw [iterate_succ_apply', hpre, hmod]
  by_cases he : j % 3 = 0
  · refine ⟨rm, ⟨6, by decide, ?_⟩, ?_, by simp [candidate, he, rm, rr]⟩
    · rw [iterate_succ_apply', h5]
      change ((if rm 10 ≤ rm 14 then 20 else 15), rm) = _
      simp [rm, rr, h.hz, he]
    · constructor <;> simp [rm, rr, h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.hz]
  · have hbr : tick (14,rm) = (15,rm) := by
      change ((if rm 10 ≤ rm 14 then 20 else 15), rm) = _
      simp [rm, rr, h.hz, he]
    have h6 : (tick^[6]) (8,r) = (15,rm) := by rw [iterate_succ_apply', h5, hbr]
    by_cases hle : j % 3 ≤ 1
    · let r' := update rm 9 (n / idx j)
      refine ⟨r', ⟨9, by decide, ?_⟩, ?_, by simp [r',candidate,he,hle]⟩
      · rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', h6]
        have hstep : tick (15,rm) = (18,rm) := by
          change ((if rm 10 ≤ rm 2 then 18 else 16), rm) = _
          simp [rm, rr, h.h2, hle]
        rw [hstep]
        have hstep' : tick (18,rm) = (19,r') := by
          change (19, update rm 9 (rm 0 / rm 9)) = _
          simp [r', rm, rr, h.h0]
        rw [hstep']
        change ((if r' 2 ≤ r' 2 then 20 else 20), r') = _
        simp
      · constructor <;> simp [r', rm, rr, h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.hz]
    · let r' := update rm 9 ((n-d) / idx j)
      refine ⟨r', ⟨9, by decide, ?_⟩, ?_, by simp [r',candidate,he,hle]⟩
      · rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', h6]
        have hstep : tick (15,rm) = (16,rm) := by
          change ((if rm 10 ≤ rm 2 then 18 else 16), rm) = _
          simp [rm, rr, h.h2, hle]
        rw [hstep]
        have hstep' : tick (16,rm) = (17,r') := by
          change (17, update rm 9 (rm 5 / rm 9)) = _
          simp [r', rm, rr, h.h5]
        rw [hstep']
        change ((if r' 2 ≤ r' 2 then 20 else 18), r') = _
        simp
      · constructor <;> simp [r', rm, rr, h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.hz]

def frame (s r : Reg) : Prop := ∀ i : ℕ, i ≠ 11 → i ≠ 12 → i ≠ 13 → s i = r i

lemma Core.of_frame {n d j b c : ℕ} {r s : Reg} (h : Core n d j b c r) (hf : frame s r) :
    Core n d j b c s := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hz⟩ := h
  constructor <;> rw [hf _ (by decide) (by decide) (by decide)] <;> assumption

lemma dig_step {a d x c : ℕ} {r : Reg} (hp : 0 < x) (ha : r 9 = a) (hd : r 1 = d)
    (hx : r 11 = x) (hc : r 12 = c) (hz : r 14 = 0) (ho : r 2 = 1) :
    ∃ s, reach 8 (24,r) (24,s) ∧ s 11 = x / a ∧ s 12 = c + bump (x % a) d ∧ frame s r := by
  let v := update (update r 13 (x % a)) 11 (x / a)
  have h24 : tick (24,r) = (25,r) := by
    change ((if r 11 ≤ r 14 then 33 else 25), r) = _
    rw [hx, hz, if_neg (by omega)]
  have h3 : (tick^[3]) (24,r) = (27,v) := by
    rw [iterate_succ_apply, h24]
    change (27, update (update r 13 (r 11 % r 9)) 11 (r 11 / r 9)) = _
    rw [hx, ha]
  by_cases hm : x % a ≤ d
  · have h27 : tick (27,v) = (29,v) := by
      change ((if v 13 ≤ v 1 then 29 else 28), v) = _
      simp [v, hd, hm]
    have h4 : (tick^[4]) (24,r) = (29,v) := by rw [iterate_succ_apply', h3, h27]
    by_cases hdm : d ≤ x % a
    · let s := update v 12 (c+1)
      have h29 : tick (29,v) = (31,v) := by
        change ((if v 1 ≤ v 13 then 31 else 30), v) = _
        simp [v, hd, hdm]
      have h31 : tick (31,v) = (32,s) := by
        change (32, update v 12 (v 12 + v 2)) = _
        simp [s, v, hc, ho]
      have he : x % a = d := by omega
      refine ⟨s, ⟨7, by decide, ?_⟩, by simp [s, v], by simp [s, bump, he], ?_⟩
      · rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', h4, h29, h31]
        change ((if s 2 ≤ s 2 then 24 else 33), s) = _
        simp
      · intro i h₁ h₂ h₃
        simp [s, v, h₁, h₂, h₃]
    · have h29 : tick (29,v) = (30,v) := by
        change ((if v 1 ≤ v 13 then 31 else 30), v) = _
        simp [v, hd, hdm]
      have hne : x % a ≠ d := by omega
      refine ⟨v, ⟨6, by decide, ?_⟩, by simp [v], by simp [v, hc, bump, hne], ?_⟩
      · rw [iterate_succ_apply', iterate_succ_apply', h4, h29]
        change ((if v 2 ≤ v 2 then 24 else 31), v) = _
        simp
      · intro i h₁ h₂ h₃
        simp [v, h₁, h₃]
  · have h27 : tick (27,v) = (28,v) := by
      change ((if v 13 ≤ v 1 then 29 else 28), v) = _
      simp [v, hd, hm]
    have hne : x % a ≠ d := by omega
    refine ⟨v, ⟨5, by decide, ?_⟩, by simp [v], by simp [v, hc, bump, hne], ?_⟩
    · rw [iterate_succ_apply', iterate_succ_apply', h3, h27]
      change ((if v 2 ≤ v 2 then 24 else 29), v) = _
      simp
    · intro i h₁ h₂ h₃
      simp [v, h₁, h₃]

lemma dig_loop {a d : ℕ} (hb : 2 ≤ a) (x : ℕ) {c : ℕ} {r : Reg}
    (ha : r 9 = a) (hd : r 1 = d) (hx : r 11 = x) (hc : r 12 = c) (hz : r 14 = 0) (ho : r 2 = 1) :
    ∃ s, reach (8 * (Nat.digits a x).length + 1) (24,r) (33,s) ∧
      s 12 = c + (Nat.digits a x).count d ∧ frame s r := by
  induction x using Nat.strong_induction_on generalizing r c with
  | h x ih =>
    by_cases hx0 : x = 0
    · refine ⟨r, ⟨1, by omega, ?_⟩, by simp [hc,hx0], fun _ _ _ _ => rfl⟩
      change ((if r 11 ≤ r 14 then 33 else 25), r) = _
      simp [hx, hx0, hz]
    · have hp : 0 < x := by omega
      obtain ⟨v, hv, hvx, hvc, hf⟩ := dig_step hp ha hd hx hc hz ho
      obtain ⟨s, hs, hsc, hsf⟩ := ih (x/a) (Nat.div_lt_self hp (by omega))
        ((hf 9 (by decide) (by decide) (by decide)).trans ha)
        ((hf 1 (by decide) (by decide) (by decide)).trans hd)
        hvx hvc
        ((hf 14 (by decide) (by decide) (by decide)).trans hz)
        ((hf 2 (by decide) (by decide) (by decide)).trans ho)
      rw [Nat.digits_of_two_le_of_pos hb hp]
      refine ⟨s, reach_up (reach_trans hv hs) (by simp; omega), ?_, ?_⟩
      · rw [hsc, count_digit, Nat.add_assoc]
      · intro i h₁ h₂ h₃
        exact (hsf i h₁ h₂ h₃).trans (hf i h₁ h₂ h₃)

def pick (n d a b c : ℕ) : ℕ × ℕ :=
  if (2 ≤ a ∧ d < a) ∧ c < digitCount n d a then (a,digitCount n d a) else (b,c)

def cost (n : ℕ) := 20 + 32 * ((n.sqrt).sqrt + 1)

lemma process {n d j b c a : ℕ} {r : Reg} (h : Core n d j b c r) (ha : r 9 = a) (hn : n ≠ 0) :
    ∃ s, reach (8 + 32*((n.sqrt).sqrt+1)) (20,r) (36,s) ∧
      Core n d j (pick n d a b c).1 (pick n d a b c).2 s := by
  by_cases hlow : a ≤ 1
  · have h20 : tick (20,r) = (36,r) := by
      change ((if r 9 ≤ r 2 then 36 else 21), r) = _
      simp [ha,h.h2,hlow]
    have hna : ¬ 2 ≤ a := by omega
    exact ⟨r, reach_up (reach_one h20) (by omega), by simpa [pick,hna] using h⟩
  have h20 : tick (20,r) = (21,r) := by
    change ((if r 9 ≤ r 2 then 36 else 21), r) = _
    simp [ha,h.h2,hlow]
  by_cases hsmall : a ≤ d
  · have h21 : tick (21,r) = (36,r) := by
      change ((if r 9 ≤ r 1 then 36 else 22), r) = _
      simp [ha,h.h1,hsmall]
    have hna : ¬ d < a := by omega
    exact ⟨r, reach_up (reach_trans (reach_one h20) (reach_one h21)) (by omega), by simpa [pick,hna] using h⟩
  have h21 : tick (21,r) = (22,r) := by
    change ((if r 9 ≤ r 1 then 36 else 22), r) = _
    simp [ha,h.h1,hsmall]
  let v := update (update r 11 n) 12 0
  have h22 : (tick^[2]) (22,r) = (24,v) := by
    change (24, update (update r 11 (r 0 + r 14)) 12 0) = _
    simp [v,h.h0,h.hz]
  have hv : reach 4 (20,r) (24,v) :=
    reach_trans (reach_one h20) (reach_trans (reach_one h21) ⟨2, le_rfl, h22⟩)
  have hvf : frame v r := by intro i hi hj hk; simp [v,hi,hj]
  have hvc := h.of_frame hvf
  have hab : 2 ≤ a := by omega
  have hda : d < a := by omega
  obtain ⟨w, hw, hwc, hwf⟩ := dig_loop hab n (c := 0) (by simpa [v] using ha) hvc.h1
    (by simp [v]) (by simp [v]) hvc.hz hvc.h2
  have hcore := hvc.of_frame hwf
  have hwa : w 9 = a := (hwf 9 (by decide) (by decide) (by decide)).trans (by simpa [v] using ha)
  have hcount : w 12 = digitCount n d a := by simpa [digitCount,hn] using hwc
  have hlen := length_bound (n := n) hab
  by_cases hcmp : digitCount n d a ≤ c
  · have h33 : tick (33,w) = (36,w) := by
      change ((if w 12 ≤ w 7 then 36 else 34), w) = _
      simp [hcount,hcore.h7,hcmp]
    have hnlt : ¬ c < digitCount n d a := by omega
    exact ⟨w, reach_up (reach_trans hv (reach_trans hw (reach_one h33))) (by omega), by simpa [pick,hnlt] using hcore⟩
  · have h33 : tick (33,w) = (34,w) := by
      change ((if w 12 ≤ w 7 then 36 else 34), w) = _
      simp [hcount,hcore.h7,hcmp]
    let s := update (update w 6 a) 7 (digitCount n d a)
    have h34 : (tick^[2]) (34,w) = (36,s) := by
      change (36, update (update w 6 (w 9 + w 14)) 7 (w 12 + w 14)) = _
      simp [s,hwa,hcount,hcore.hz]
    have hlt : c < digitCount n d a := by omega
    refine ⟨s, reach_up (reach_trans hv (reach_trans hw (reach_trans (reach_one h33) ⟨2,le_rfl,h34⟩))) (by omega), ?_⟩
    have hpick : pick n d a b c = (a, digitCount n d a) := by simp [pick,hab,hda,hlt]
    rw [hpick]
    constructor <;> simp [s,hcore.h0,hcore.h1,hcore.h2,hcore.h3,hcore.h4,hcore.h5,hcore.h8,hcore.hz]

lemma advance {n d j b c : ℕ} {r : Reg} (h : Core n d j b c r) :
    ∃ s, reach 2 (36,r) (8,s) ∧ Core n d (j+1) b c s := by
  let s := update r 8 (j+1)
  have h36 : tick (36,r) = (37,s) := by
    change (37,update r 8 (r 8 + r 2)) = _
    simp [s,h.h8,h.h2]
  refine ⟨s, ⟨2,le_rfl,?_⟩, ?_⟩
  · rw [iterate_succ_apply, h36]
    change ((if s 2 ≤ s 2 then 8 else 38), s) = _
    simp
  · constructor <;> simp [s,h.h0,h.h1,h.h2,h.h3,h.h4,h.h5,h.h6,h.h7,h.hz]

lemma visit {n d j b c : ℕ} {r : Reg} (h : Core n d j b c r) (hj : j < 3*n.sqrt) :
    ∃ s, reach (cost n) (8,r) (8,s) ∧
      Core n d (j+1) (pick n d (candidate n d j) b c).1 (pick n d (candidate n d j) b c).2 s := by
  have hidx : idx j ≤ n.sqrt := by unfold idx; omega
  have hn : n ≠ 0 := by intro hz; simp [hz] at hj
  obtain ⟨v,hv,hcv,hva⟩ := prep h (Nat.le_sqrt.1 hidx)
  obtain ⟨w,hw,hcw⟩ := process hcv hva hn
  obtain ⟨s,hs,hcs⟩ := advance hcw
  exact ⟨s, reach_up (reach_trans hv (reach_trans hw hs)) (by unfold cost; omega), hcs⟩

lemma exit_loop {n d j b c : ℕ} {r : Reg} (h : Core n d j b c r) (hj : 3*n.sqrt ≤ j) :
    ∃ s, reach 6 (8,r) (39,s) ∧ s 0 = b := by
  have hidx : n.sqrt < idx j := by unfold idx; omega
  have hnot : ¬ idx j * idx j ≤ n := by have := Nat.sqrt_lt.1 hidx; omega
  let w := update (update r 9 (idx j)) 10 (idx j * idx j)
  have h11 : tick (11,w) = (12,w) := by
    change ((if w 10 ≤ w 0 then 13 else 12), w) = _
    simp [w,h.h0,hnot]
  have h12 : tick (12,w) = (38,w) := by
    change ((if w 2 ≤ w 2 then 38 else 13), w) = _
    simp
  refine ⟨update w 0 b, ⟨6,le_rfl,?_⟩, by simp⟩
  rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', square_prep h, h11, h12]
  change (39,update w 0 (w 6+w 14)) = _
  simp [w,h.h6,h.hz]

structure Good (n d j b c : ℕ) : Prop where
  base : 2 ≤ b
  digit : d < b
  lower : c ≤ digitCount n d b
  seen : ∀ i < j, 2 ≤ candidate n d i → d < candidate n d i → digitCount n d (candidate n d i) ≤ c

lemma good_pick {n d j b c : ℕ} (h : Good n d j b c) :
    Good n d (j+1) (pick n d (candidate n d j) b c).1 (pick n d (candidate n d j) b c).2 := by
  unfold pick
  split
  · rename_i hp
    refine ⟨hp.1.1,hp.1.2,le_rfl,?_⟩
    intro i hi ha hd
    by_cases he : i = j
    · simp [he]
    · exact (h.seen i (by omega) ha hd).trans hp.2.le
  · rename_i hp
    refine ⟨h.base,h.digit,h.lower,?_⟩
    intro i hi ha hd
    by_cases he : i = j
    · subst i
      exact le_of_not_gt (fun hh => hp ⟨⟨ha,hd⟩,hh⟩)
    · exact h.seen i (by omega) ha hd

lemma scan (n d j : ℕ) (hj : j ≤ 3*n.sqrt) :
    ∃ r b c, reach (8 + j * cost n) (initial n d) (8,r) ∧ Core n d j b c r ∧ Good n d j b c := by
  induction j with
  | zero =>
    refine ⟨((tick^[8]) (initial n d)).2, n+d+2, 0, ⟨8, by omega, ?_⟩, init_core n d, ?_⟩
    · rfl
    · exact ⟨by omega,by omega,Nat.zero_le _,by intro i hi; omega⟩
  | succ j ih =>
    obtain ⟨r,b,c,hr,hc,hg⟩ := ih (by omega)
    obtain ⟨s,hs,hsc⟩ := visit hc (by omega)
    exact ⟨s,_,_,reach_up (reach_trans hr hs) (by rw [Nat.succ_mul]; omega),hsc,good_pick hg⟩

lemma good_max {n d b c : ℕ} (h : Good n d (3*n.sqrt) b c)
    (a : ℕ) (ha : 2 ≤ a) (hd : d < a) : digitCount n d a ≤ digitCount n d b := by
  by_cases hn : n = 0
  · simp [digitCount,hn]
  by_cases han : a ≤ n
  · by_cases hz : 0 < digitCount n d a
    · obtain ⟨j,hj,hb,hdj,hc⟩ := cover ha hd han hz
      exact hc.trans ((h.seen j hj hb hdj).trans h.lower)
    · omega
  have hna : n < a := by omega
  by_cases he : n = d
  · have hnb : n < b := he.symm ▸ h.digit
    simp [digitCount,hn,Nat.digits_of_lt a n hn hna,Nat.digits_of_lt b n hn hnb]
  · simp [digitCount,hn,Nat.digits_of_lt a n hn hna,he]

def budget (n : ℕ) := 500 * (n.sqrt + 1) * ((n.sqrt).sqrt + 1)

lemma time_bound (n : ℕ) : 8 + 3*n.sqrt * cost n + 6 ≤ budget n := by
  let s := n.sqrt
  let t := s.sqrt
  change 8 + 3*s * (20 + 32*(t+1)) + 6 ≤ 500*(s+1)*(t+1)
  nlinarith

lemma budget_small : Asymptotics.IsLittleO Filter.atTop (fun n => (budget n : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2000 / ε : ℝ)
  have hMc : 2000 < (M : ℝ) * ε := (div_lt_iff₀ hε).1 hM
  have hMp : 0 < M := by
    by_contra! hn
    have : M = 0 := by omega
    norm_num [this] at hMc
  filter_upwards [Filter.eventually_ge_atTop (M ^ 4)] with n hn
  let s := n.sqrt
  let t := s.sqrt
  have hst : t * t ≤ s := Nat.sqrt_le s
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have hMt : M ≤ t := by
    apply Nat.le_sqrt.2
    apply Nat.le_sqrt.2
    calc M * M * (M * M) = M ^ 4 := by ring
         _ ≤ n := hn
  have htp : 1 ≤ t := by omega
  have hsp : 1 ≤ s := (Nat.mul_pos htp htp).trans_le hst
  have hB : budget n ≤ 2000 * (s * t) := calc
    500 * (s + 1) * (t + 1) ≤ 500 * (2*s) * (2*t) := by gcongr <;> omega
    _ = _ := by ring
  have hT : M * (s * t) ≤ n := calc
    M * (s * t) = s * (M * t) := by ring
    _ ≤ s * (t * t) := by gcongr
    _ ≤ s * s := by gcongr
    _ ≤ n := hsn
  have hbR : (budget n : ℝ) ≤ 2000 * ((s : ℝ) * (t : ℝ)) := by exact_mod_cast hB
  have htR : (M : ℝ) * ((s : ℝ) * (t : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hT
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    (budget n : ℝ) ≤ 2000 * ((s : ℝ) * (t : ℝ)) := hbR
    _ ≤ ((M : ℝ) * ε) * ((s : ℝ) * (t : ℝ)) := by gcongr
    _ = ε * ((M : ℝ) * ((s : ℝ) * (t : ℝ))) := by ring
    _ ≤ ε * (n : ℝ) := by gcongr

end DigitRAM

open DigitRAM Function OMA.S_mo_120593

set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_120593.main := by
  refine ⟨prog,budget,budget_small,?_⟩
  intro n d
  obtain ⟨r,b,c,hr,hc,hg⟩ := scan n d (3*n.sqrt) le_rfl
  obtain ⟨s,hs,hs0⟩ := exit_loop hc le_rfl
  obtain ⟨k,hk,he⟩ := reach_up (reach_trans hr hs) (time_bound n)
  have hfix : tick (39,s) = (39,s) := rfl
  have hf : (tick^[budget n]) (initial n d) = (39,s) := by
    rw [← Nat.sub_add_cancel hk, iterate_add_apply, he, iterate_fixed hfix]
  let z := (tick^[budget n]) (initial n d)
  change prog.length ≤ z.1 ∧ 2 ≤ z.2 0 ∧ d < z.2 0 ∧
    ∀ a, 2 ≤ a → d < a → digitCount n d a ≤ digitCount n d (z.2 0)
  have hz : z = (39,s) := hf
  rw [hz]
  change prog.length ≤ 39 ∧ 2 ≤ s 0 ∧ d < s 0 ∧
    ∀ a, 2 ≤ a → d < a → digitCount n d a ≤ digitCount n d (s 0)
  rw [hs0]
  exact ⟨by decide,hg.base,hg.digit,good_max hg⟩
