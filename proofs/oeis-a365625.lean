import OMAStatements.S_oeis_a365625

/-! David James Sycamore described the terminating sequence at
https://oeis.org/A365625. The replay checks Michael De Vlieger's published
table at https://oeis.org/A365625/b365625.txt. -/

namespace A365625Replay

open OMA.S_oeis_a365625

private theorem forbidden_terminal
    (history : List ℕ) (hasZero : 0 ∈ history) :
    {k : ℕ | Adm (18592 :: 23674 :: history) k} = ∅ := by
  have shared : (dig 23674 ∩ dig 18592).Nonempty := by decide
  have cover : ∀ d ∈ Finset.Icc 1 9, d ∈ dig 23674 ∪ dig 18592 := by decide
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro k admissible
  change Adm (18592 :: 23674 :: history) k at admissible
  change k ∉ (18592 :: 23674 :: history) ∧
    (if (dig 23674 ∩ dig 18592).Nonempty then
      Disjoint (dig k) (dig 23674 ∪ dig 18592)
    else ¬ Disjoint (dig k) (dig 23674 ∪ dig 18592)) at admissible
  rw [if_pos shared] at admissible
  have nonzero : k ≠ 0 := by
    intro hk
    exact admissible.1 (hk.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hasZero))
  let digits := Nat.digits 10 k
  have nonempty : digits ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr nonzero
  let top := digits.getLast nonempty
  have digitMem : top ∈ digits := List.getLast_mem nonempty
  have topMem : top ∈ dig k := by
    simpa [dig, nonzero, digits] using digitMem
  have topPos : 0 < top := Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 nonzero)
  have topLt : top < 10 := Nat.digits_lt_base (by norm_num) digitMem
  exact (Finset.disjoint_left.mp admissible.2) topMem
    (cover top (Finset.mem_Icc.mpr ⟨topPos, by omega⟩))

private theorem next_eq_of_adm_min
    {history : List ℕ} {candidate : ℕ} (valid : Adm history candidate)
    (minimal : ∀ k < candidate, ¬ Adm history k) : next history = candidate := by
  refine IsLeast.csInf_eq ⟨valid, ?_⟩
  intro k hk
  by_contra! before
  exact minimal k before hk



/-- A digit read at a place at or below the leading digit occurs in the decimal expansion. -/
private theorem digit_at_mem {n i : ℕ} (h : 0 < n / 10 ^ i) :
    n / 10 ^ i % 10 ∈ dig n := by
  have raw : ∀ (j x : ℕ), 0 < x / 10 ^ j → x / 10 ^ j % 10 ∈ Nat.digits 10 x := by
    intro j
    induction j with
    | zero =>
      intro x hx
      simp only [pow_zero, Nat.div_one] at hx ⊢
      rw [Nat.digits_eq_cons_digits_div (by decide) hx.ne']
      exact List.mem_cons_self
    | succ j ih =>
      intro x hx
      have nz : x ≠ 0 := by
        rintro rfl
        simp at hx
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hx ⊢
      rw [Nat.digits_eq_cons_digits_div (by decide) nz]
      exact List.mem_cons_of_mem _ (ih _ hx)
  have nz : n ≠ 0 := by
    rintro rfl
    simp at h
  simp only [dig, if_neg nz, List.mem_toFinset]
  exact raw i n h



/-- Check a finite interval with a certificate of every rejected point. -/
private def scan (reject : ℕ → Bool) (jump : ℕ → ℕ) (stop : ℕ) : ℕ → ℕ → Bool
  | 0, start => decide (stop ≤ start)
  | fuel + 1, start =>
    if stop ≤ start then true
    else reject start && scan reject jump stop fuel (jump start)

private theorem scan_sound (reject : ℕ → Bool) (jump : ℕ → ℕ)
    (gap : ∀ start x, start < x → x < jump start → reject x = true)
    {stop fuel start : ℕ} (checked : scan reject jump stop fuel start = true) :
    ∀ x, start ≤ x → x < stop → reject x = true := by
  induction fuel generalizing start with
  | zero =>
    intro x low high
    have := of_decide_eq_true checked
    omega
  | succ fuel ih =>
    intro x low high
    by_cases done : stop ≤ start
    · omega
    rw [scan, if_neg done, Bool.and_eq_true] at checked
    rcases eq_or_lt_of_le low with eq | strict
    · simpa [← eq] using checked.1
    · by_cases skip : x < jump start
      · exact gap start x strict skip
      · exact ih checked.2 x (Nat.le_of_not_gt skip) high


/-- A row records the value, the least unused value after the row, and a previous
row with the same avoidance rule. The verifier checks both hints. -/
private structure CertificateRow where
  value : ℕ
  frontier : ℕ
  anchor : ℕ
  deriving Inhabited

private structure Certificate where
  row : ℕ → CertificateRow
  position : ℕ → Option ℕ

private def Certificate.history (c : Certificate) (n : ℕ) : List ℕ :=
  (List.ofFn fun i : Fin n => (c.row i).value).reverse

private theorem Certificate.history_succ (c : Certificate) (n : ℕ) :
    c.history (n + 1) = (c.row n).value :: c.history n := by
  unfold Certificate.history
  rw [List.ofFn_succ_last, List.reverse_append]
  rfl

private theorem Certificate.mem_history {c : Certificate} {x n : ℕ} :
    x ∈ c.history n ↔ ∃ j < n, (c.row j).value = x := by
  rw [Certificate.history, List.mem_reverse, List.mem_ofFn]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, j.isLt, hj⟩, fun ⟨j, hj, eq⟩ => ⟨⟨j, hj⟩, eq⟩⟩

private def Certificate.seen (c : Certificate) (n x : ℕ) : Bool :=
  match c.position x with
  | none => false
  | some j => decide (j < n ∧ (c.row j).value = x)

private theorem Certificate.seen_sound {c : Certificate} {n x : ℕ}
    (ok : c.seen n x = true) : x ∈ c.history n := by
  unfold Certificate.seen at ok
  split at ok
  · contradiction
  next j _ =>
    exact Certificate.mem_history.mpr ⟨j, (of_decide_eq_true ok).1, (of_decide_eq_true ok).2⟩

private def rawDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else (2 ^ (x % 10)) ||| rawDigits fuel (x / 10)

private theorem rawDigits_test {fuel x d : ℕ} (h : x < 10 ^ fuel) :
    (rawDigits fuel x).testBit d = true ↔ d ∈ Nat.digits 10 x := by
  induction fuel generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    subst x
    simp [rawDigits]
  | succ fuel ih =>
    by_cases hz : x = 0
    · subst x
      simp [rawDigits]
    have small : x / 10 < 10 ^ fuel :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using h)
    rw [Nat.digits_eq_cons_digits_div (by decide) hz]
    simp only [rawDigits, if_neg hz, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih small, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def digitSignature (x : ℕ) : ℕ :=
  if x = 0 then 1 else rawDigits (if x < 1000000 then 6 else Nat.log 10 x + 1) x

private theorem digitSignature_test {x d : ℕ} :
    (digitSignature x).testBit d = true ↔ d ∈ dig x := by
  by_cases hz : x = 0
  · subst x
    simp [digitSignature, dig, Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp only [digitSignature, dig, if_neg hz, List.mem_toFinset]
  apply rawDigits_test
  split
  · assumption
  · exact Nat.lt_pow_succ_log_self (by decide) x

private theorem and_zero_iff (a b : ℕ) :
    a &&& b = 0 ↔ ∀ d, a.testBit d = true → b.testBit d = false := by
  constructor
  · intro h d bit
    simpa [Nat.testBit_and, bit] using congrArg (fun m : ℕ => m.testBit d) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro d
    by_cases bit : a.testBit d = true
    · simp [Nat.testBit_and, bit, h d bit]
    · simp [Nat.testBit_and, Bool.eq_false_of_not_eq_true bit]

private theorem signature_disjoint {a b : Finset ℕ} {m n : ℕ}
    (ha : ∀ d, m.testBit d = true ↔ d ∈ a)
    (hb : ∀ d, n.testBit d = true ↔ d ∈ b) : m &&& n = 0 ↔ Disjoint a b := by
  rw [and_zero_iff, Finset.disjoint_left]
  constructor
  · intro h d hd hm
    have := h d ((ha d).mpr hd)
    rw [(hb d).mpr hm] at this
    contradiction
  · intro h d hd
    exact Bool.eq_false_of_not_eq_true fun yes => h ((ha d).mp hd) ((hb d).mp yes)

private structure DigitRule where
  avoids : Bool
  forbidden : ℕ

private def Certificate.rule (c : Certificate) (n : ℕ) : DigitRule :=
  let a := digitSignature (c.row n).value
  let b := digitSignature (c.row (n + 1)).value
  ⟨decide (a &&& b ≠ 0), a ||| b⟩

private def DigitRule.matches (r : DigitRule) (x : ℕ) : Prop :=
  if r.avoids then digitSignature x &&& r.forbidden = 0 else digitSignature x &&& r.forbidden ≠ 0

private def DigitRule.test (r : DigitRule) (x : ℕ) : Bool :=
  if r.avoids then decide (digitSignature x &&& r.forbidden = 0)
  else decide (digitSignature x &&& r.forbidden ≠ 0)

private theorem DigitRule.test_true (r : DigitRule) (x : ℕ) :
    r.test x = true ↔ r.matches x := by
  by_cases h : r.avoids = true <;> simp [DigitRule.test, DigitRule.matches, h]

private def DigitRule.same (a b : DigitRule) : Bool :=
  (a.avoids == b.avoids) && (a.forbidden == b.forbidden)

private theorem DigitRule.same_sound {a b : DigitRule} (same : a.same b = true) :
    a = b := by
  simp only [DigitRule.same, Bool.and_eq_true, beq_iff_eq] at same
  cases a
  cases b
  congr
  · exact same.1
  · exact same.2

private theorem Certificate.adm_iff (c : Certificate) (n x : ℕ) :
    Adm (c.history (n + 2)) x ↔ x ∉ c.history (n + 2) ∧ (c.rule n).matches x := by
  have heads : c.history (n + 2) =
      (c.row (n + 1)).value :: (c.row n).value :: c.history n := by
    simp only [show n + 2 = (n + 1) + 1 by omega, c.history_succ]
  rw [heads]
  let a := (c.row n).value
  let b := (c.row (n + 1)).value
  have overlap : digitSignature a &&& digitSignature b ≠ 0 ↔ (dig a ∩ dig b).Nonempty := by
    have rel : digitSignature a &&& digitSignature b = 0 ↔ Disjoint (dig a) (dig b) :=
      signature_disjoint (fun _ => digitSignature_test) (fun _ => digitSignature_test)
    change ¬ (digitSignature a &&& digitSignature b = 0) ↔ _
    rw [rel]
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty]
  have cover : digitSignature x &&& (digitSignature a ||| digitSignature b) = 0 ↔
      Disjoint (dig x) (dig a ∪ dig b) := by
    apply signature_disjoint (fun _ => digitSignature_test)
    intro d
    simp [Nat.testBit_or, digitSignature_test, Finset.mem_union]
  simp only [Adm, List.tail_cons, List.headD_cons, Certificate.rule, DigitRule.matches,
    decide_eq_true_eq]
  change _ ∧ (if (dig a ∩ dig b).Nonempty then Disjoint (dig x) (dig a ∪ dig b)
    else ¬ Disjoint (dig x) (dig a ∪ dig b)) ↔
    _ ∧ (if digitSignature a &&& digitSignature b ≠ 0
      then digitSignature x &&& (digitSignature a ||| digitSignature b) = 0
      else digitSignature x &&& (digitSignature a ||| digitSignature b) ≠ 0)
  simp [overlap, cover]

private def Certificate.base (c : Certificate) (n : ℕ) : ℕ :=
  let anchor := (c.row (n + 2)).anchor
  if anchor = 0 then (c.row (n + 1)).frontier
  else max (c.row (n + 1)).frontier ((c.row (anchor + 2)).value + 1)

private def Certificate.anchorOK (c : Certificate) (n : ℕ) : Bool :=
  let a := (c.row (n + 2)).anchor
  if a = 0 then true else decide (a < n) && (c.rule a).same (c.rule n)

private def Certificate.checkFloor (c : Certificate) (n : ℕ) : Bool :=
  let old := (c.row (n + 1)).frontier
  let new := (c.row (n + 2)).frontier
  scan (c.seen (n + 3)) (· + 1) new 16 old

private def decimalPlaces (x : ℕ) : ℕ :=
  if x < 100 then if x < 10 then 1 else 2
  else if x < 10000 then if x < 1000 then 3 else 4
  else if x < 1000000 then if x < 100000 then 5 else 6
  else Nat.log 10 x + 1

private def jumpForbidden (forbidden : ℕ) (x : ℕ) : ℕ → Option ℕ
  | 0 => none
  | i + 1 =>
    let q := x / 10 ^ i
    if 0 < q ∧ forbidden.testBit (q % 10) then some ((q + 1) * 10 ^ i)
    else jumpForbidden forbidden x i

private theorem jumpForbidden_sound (forbidden fuel : ℕ)
    {x stop : ℕ} (jump : jumpForbidden forbidden x fuel = some stop) :
    ∀ y, x ≤ y → y < stop → digitSignature y &&& forbidden ≠ 0 := by
  induction fuel with
  | zero => simp [jumpForbidden] at jump
  | succ i ih =>
    rw [jumpForbidden] at jump
    split at jump
    next bad =>
      obtain rfl := Option.some.inj jump
      intro y low high
      have pos : 0 < (10 : ℕ) ^ i := by positivity
      have le : x / 10 ^ i ≤ y / 10 ^ i := Nat.div_le_div_right low
      have lt := (Nat.div_lt_iff_lt_mul pos).mpr high
      have eq : y / 10 ^ i = x / 10 ^ i := by omega
      have mem := digit_at_mem (n := y) (i := i) (eq ▸ bad.1)
      intro empty
      have hasBit := (and_zero_iff _ _).mp empty _ (digitSignature_test.mpr mem)
      rw [eq, bad.2] at hasBit
      contradiction
    next => exact ih jump

/-- The decimal place used for a jump proves the entire skipped block invalid,
so only unskipped values require a lookup in the transcript. -/
private def scanAvoidance (forbidden : ℕ) (seen : ℕ → Bool) (stop : ℕ) :
    ℕ → ℕ → Bool
  | 0, start => decide (stop ≤ start)
  | fuel + 1, start =>
    if stop ≤ start then true
    else
      match jumpForbidden forbidden start (decimalPlaces start) with
      | some next => scanAvoidance forbidden seen stop fuel next
      | none => seen start && scanAvoidance forbidden seen stop fuel (start + 1)

private theorem scanAvoidance_sound (forbidden : ℕ) (seen : ℕ → Bool)
    {stop fuel start : ℕ}
    (checked : scanAvoidance forbidden seen stop fuel start = true) :
    ∀ x, start ≤ x → x < stop → digitSignature x &&& forbidden ≠ 0 ∨ seen x = true := by
  induction fuel generalizing start with
  | zero =>
    intro x lo hi
    have := of_decide_eq_true checked
    omega
  | succ fuel ih =>
    intro x lo hi
    by_cases done : stop ≤ start
    · omega
    rw [scanAvoidance, if_neg done] at checked
    split at checked
    next next jump =>
      by_cases inBlock : x < next
      · exact Or.inl (jumpForbidden_sound forbidden _ jump x lo inBlock)
      · exact ih checked x (Nat.le_of_not_lt inBlock) hi
    next =>
      rw [Bool.and_eq_true] at checked
      rcases eq_or_lt_of_le lo with rfl | later
      · exact Or.inr checked.1
      · exact ih checked.2 x (Nat.succ_le_of_lt later) hi

private def Certificate.checkRange (c : Certificate) (n : ℕ) : Bool :=
  let r := c.rule n
  let stop := (c.row (n + 2)).value
  let seen := c.seen (n + 2)
  if r.avoids then scanAvoidance r.forbidden seen stop 800 (c.base n)
  else scan (fun x => !r.test x || seen x) (· + 1) stop 10 (c.base n)

private def Certificate.check (c : Certificate) (n : ℕ) : Bool :=
  let k := (c.row (n + 2)).value
  decide (c.position k = some (n + 2)) && (c.rule n).test k &&
    c.anchorOK n && c.checkFloor n && c.checkRange n

private theorem Certificate.checkRange_sound {c : Certificate} {n x : ℕ}
    (ok : c.checkRange n = true) (low : c.base n ≤ x) (high : x < (c.row (n + 2)).value) :
    ¬ (c.rule n).matches x ∨ x ∈ c.history (n + 2) := by
  by_cases h : (c.rule n).avoids = true
  · simp only [Certificate.checkRange, h, if_true] at ok
    exact (scanAvoidance_sound _ _ ok x low high).imp
      (by simp [DigitRule.matches, h]) Certificate.seen_sound
  · simp only [Certificate.checkRange, h] at ok
    have verified := scan_sound _ _ (fun a b h₁ h₂ => by
      change b < a + 1 at h₂
      omega) ok x low high
    simp only [Bool.or_eq_true] at verified
    exact verified.imp (fun h hm => by rw [(c.rule n).test_true x |>.mpr hm] at h; contradiction)
      Certificate.seen_sound

private structure Certificate.Correct (c : Certificate) (n : ℕ) : Prop where
  exactTerms : terms n = c.history (n + 2)
  minimal : ∀ i < n, ∀ x < (c.row (i + 2)).value, ¬ Adm (c.history (i + 2)) x
  positions : ∀ i < n + 2, c.position (c.row i).value = some i
  frontier : ∀ x < (c.row (n + 1)).frontier, x ∈ c.history (n + 2)

private theorem Certificate.correct_initial {c : Certificate}
    (zero : (c.row 0).value = 0) (one : (c.row 1).value = 1)
    (pos0 : c.position 0 = some 0) (pos1 : c.position 1 = some 1)
    (front : (c.row 1).frontier = 2) : c.Correct 0 := by
  have hist : c.history 2 = [1, 0] := by
    rw [show (2 : ℕ) = 1 + 1 by decide, c.history_succ,
      show (1 : ℕ) = 0 + 1 by decide, c.history_succ, one, zero]
    rfl
  refine ⟨hist.symm, by omega, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp_all
  · intro x hx
    rw [hist]
    rw [front] at hx
    interval_cases x <;> decide

private theorem Certificate.advance_correct {c : Certificate} {n : ℕ}
    (past : c.Correct n) (checked : c.check n = true) : c.Correct (n + 1) := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
  obtain ⟨index, matched, anchorOK, floorOK, rangeOK⟩ := checked
  let k := (c.row (n + 2)).value
  have valid : Adm (c.history (n + 2)) k := by
    apply (c.adm_iff n k).mpr
    refine ⟨?_, ((c.rule n).test_true k).mp matched⟩
    intro hx
    obtain ⟨j, jlt, h⟩ := Certificate.mem_history.mp hx
    have p := past.positions j jlt
    rw [h, index] at p
    exact (Nat.ne_of_lt jlt) (Option.some.inj p).symm
  have minimal : ∀ x < k, ¬ Adm (c.history (n + 2)) x := by
    intro x lt hx
    obtain ⟨unseen, matchNow⟩ := (c.adm_iff n x).mp hx
    have aboveFrontier : (c.row (n + 1)).frontier ≤ x := by
      by_contra! early
      exact unseen (past.frontier x early)
    have aboveBase : c.base n ≤ x := by
      let a := (c.row (n + 2)).anchor
      by_cases ha : a = 0
      · simpa [Certificate.base, a, ha] using aboveFrontier
      have anchor : a < n ∧ c.rule a = c.rule n := by
        change (if a = 0 then true else decide (a < n) && (c.rule a).same (c.rule n)) =
          true at anchorOK
        rw [if_neg ha, Bool.and_eq_true] at anchorOK
        exact ⟨of_decide_eq_true anchorOK.1, DigitRule.same_sound anchorOK.2⟩
      have aboveOld : (c.row (a + 2)).value + 1 ≤ x := by
        by_contra! before
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ before) with atOld | early
        · exact unseen (Certificate.mem_history.mpr ⟨a + 2, by omega, atOld.symm⟩)
        · apply past.minimal a anchor.1 x early
          apply (c.adm_iff a x).mpr
          refine ⟨?_, anchor.2 ▸ matchNow⟩
          intro beforeOld
          obtain ⟨j, hj, eq⟩ := Certificate.mem_history.mp beforeOld
          exact unseen (Certificate.mem_history.mpr ⟨j, by omega, eq⟩)
      simpa [Certificate.base, a, ha] using max_le aboveFrontier aboveOld
    exact (Certificate.checkRange_sound rangeOK aboveBase lt).elim
      (fun invalid => invalid matchNow) unseen
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [terms, past.exactTerms, next_eq_of_adm_min valid minimal]
    exact (c.history_succ (n + 2)).symm
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | old
    · exact minimal
    · exact past.minimal i old
  · intro i hi
    by_cases old : i < n + 2
    · exact past.positions i old
    · obtain rfl : i = n + 2 := by omega
      exact index
  · intro x hx
    by_cases old : x < (c.row (n + 1)).frontier
    · rw [show n + 1 + 2 = (n + 2) + 1 by omega, c.history_succ]
      exact List.mem_cons_of_mem _ (past.frontier x old)
    · have got := scan_sound _ _
        (fun a b h₁ h₂ => False.elim (by
          change b < a + 1 at h₂
          omega)) floorOK x (Nat.le_of_not_lt old) hx
      exact Certificate.seen_sound got

private theorem Certificate.correct_through {c : Certificate} {n : ℕ}
    (initial : c.Correct 0) (rows : ∀ i < n, c.check i = true) : c.Correct n := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    exact Certificate.advance_correct
      (ih fun i hi => rows i (Nat.lt_succ_of_lt hi)) (rows n (Nat.lt_succ_self n))

private theorem all_range_sound {c : Certificate} {first length i : ℕ}
    (checked : (List.range' first length).all c.check = true)
    (low : first ≤ i) (high : i < first + length) : c.check i = true := by
  exact List.all_eq_true.mp checked i (List.mem_range'_1.mpr ⟨low, high⟩)



/-- Static lookup trees keep each kernel check independent of all previous checks. -/
private inductive Lookup (α : Type) where
  | empty
  | node (key : ℕ) (value : α) (left right : Lookup α)

private def Lookup.at [Inhabited α] : Lookup α → ℕ → α
  | .empty, _ => default
  | .node k value l r, x => if x < k then l.at x else if x = k then value else r.at x


private def orderedLLLL : Lookup ℕ := (.node 11 0xfd7580ce77dce0337017400b8805ca03e80171bdb84071002df416f00cd8070fbf35019980cc8070c032f017300cb515b8ab2a016e80cd05595659555956699aaa9a6aaaaeaaaeea9492952a495292a75102b3 (.node 5 0x3f3c9d000fab1f23938e01f400dcbc718027c01a200b20068402b401556ee1004f402de019f00e08052c0278016600d000578033d18ca3294a5194a329464b60c010842008421104210842108421084211042108821104210882210841549294a92529495484a812f (.node 2 0x37126880e50268038c0a780d0c99e0390099814d019c03300df80cd032006f8098813002643ef529781bc0197fefefefffffedaff24a4a4a5252492a56488097 (.node 1 0x1940c807104b01c20e006f83780cc06503201740b805b02d01480a2049028612008f18c6318c6308c6318c6308c6118c2308358d6b1ac635094a12842508294a5294a528020084210842024a49212524522a444a805f (.node 0 0xfa33c66d1eb258a94a23c7d421244480f1c3460b159b5ad6bdad6b5a539ca729ce727bdee7bdcf6a96a52d4a5a96a52d4a5002008421104411084318c622912a4924a42aab403a801e .empty .empty) .empty) (.node 4 0x5640276013a16cd99d8c033401b8009c804dc026c016e00c8805ac025b276800ff87e6402b0015400cc00585db2e015763a9893da18a28628a18a18628628a28a18a28a28a28a18a28628a28a28608208206db69b4ca2c924924924928928924a2492810809254a49525492a4a84b00e7 (.node 3 0x1ea0152007e0065a11dce6f400ca803b4f2a200f000a8003cc01d601940076003e8029c00ea0074803a0029400f2009a8070001cc4a5a5afedefedaff4a5252a494a492a584880bf .empty .empty) .empty)) (.node 8 0x9b2b66b00afc026d009980322009a4026a00af8026800860021700990022b00854021400994020f00988f2273497c021300838021000986082182086082082182086086085f69b5d738e141041041041041041041040041001041041041041041041041041041041494a95252495252585301fb (.node 7 0x83402600082c02010084802c87389801f700b1c025b2482402080082802595781c025ec0818020500af00204006e802030073002000072acb2db2cb6cb6cb2db2cb6cb6bb2baabaeb92492571969965965a65969965965a65969955530d0c00400000010010400404a4a95494949495285301a8 (.node 6 0x1ab24d4807f8035401fdc6e5806a0034c01a4012d6370c03f801a500ce00c834b920192012c1374803ec02631cfd807e803478c6718ce318c6719ce338c6718ce318c6318ce318c6718ce2d6b5eb5b52738c2108bdef7c16218020495249294949294a7528168 .empty .empty) .empty) (.node 10 0xb6d038500b6002d900cb802da00b5c02d500ca53ed300b2c02c100b50032544b900328adb3c027a009d802d100a5002ce009e002cd139d618a18218618608618618a18618618618a186186186186185f8208208208165ce38518000000100004000000100004004094a92924a4a9494a853026c (.node 9 0x3846e9cc02c6009e402d0009dc027011c90032c00a00025c00cac02d200c8402c513b10032300b2802c3009d002c06e9c802bd009be7e6e00b256699aaeaaaaaaaeabaeaaaeabbf9a80052a92529492954a58510243 .empty .empty) .empty))) (.node 17 0x119203470046380d230118a04578045f80d1b0118c03464046200d0b01186022ed345f00d0a011840342408ae808bc022b8022f5046b01a0a011759a2e41155659966aabaeaaaaabaeebbeebbee554a5549254a52526690437 (.node 14 0x7f2011701be98045a00fa426eb4022ca0bc0007ee00eac01d4803f85574f66fd801d4223f43574c00e9401f9daba41174600e8401f90039d007de00fb000001154555555996699a6aaaaa9aad52554a52a529524a98590379 (.node 13 0xe7c073c03ee01ce00fb40736039501c58116c075803a2022c00fac08ae035c01f500d2c069403e94dcd00e640730039403e878e5e79e89e7a279e79e89e89e69e69a79a69e496392365a45120004100104104004104104104104204108104104104108108149524a9494a5492a65b032b (.node 12 0xd10039323d18039100d20034200d0c039262d04039051d48038e00d02f73f00e29073d00c99678d00ce8033000e24033c00e3c033e34ce29aaaaaaaaaaa9aaaaaaaaaaa9aaaaaaaeaaaaaabaaaaeaaeaaabaabaeaaeaaabaaaaeaaeaaabaabaebaa9aa28994101c0a4a4a94a524a54a485302db .empty .empty) .empty) (.node 16 0x1170008b500ad98022c801168008b3006840022c001a0e66404002048022c40082800bbd552320910215480e008af00208803e82a48c68a4060068300100a38e48e39238a28a082082081f82081c4d32800410410410410420410810810420410810410420410810810420410810814924a4a54a494a4a86b03ee (.node 15 0x118802eec0341401004010007d00c01f60011b401f5c00ffc00ff8022b80104002ee00118400ff400fe800fc00117801f54011ae1df500117598ff000fd669a79a79e69e69e79a79e69e69a79a79e79e59a69669a59a59a69669a69a59a69669a59a59669668e369a452200040000529254929492554986303a1 .empty .empty) .empty)) (.node 20 0x2f7400d29003e9422d2887b49c0116729b4b588d260045e920d253e3468427f3004598007f400238c00bda6fd6d0007f2001fc4007f000236c00bd90045867a7ee001fb45154514451555554555555955555559594929524a529252996904b9 (.node 19 0x3f60011ba005eb001a48003f4801a2a003f58017827147100178000470800fd00068a048fd46f46e00177e008b0470fce003f3000fc89c47000177c6c68fbe0fac00084ada5adedade25294a92529492949688492 (.node 18 0x1f6401f4e0c8d9007d20e234c01778013885b689805dc201a22268d100689002349422be008d7004680034404919e008ce0068780236801a3c008d80068eafa3200119a468cccddcdddddcdbccbcbccccd88800001010110111101101101011112121221221219552a92a9492aa9286a045e .empty .empty) .empty) (.node 22 0x152be82c45f0f0bef002fb800fc895b4bc00fa90034b8015bd2bafa401184102ff4015d1542f98015b7002f9c00be5002ff8415b654af900116b0030200117f09aff0b717d09afe85154515555555595659965956599aaee949525294a494aaa9690505 (.node 21 0x27a0c53af8c3b175002fb452bf70056d400bf494e82d4cbea7e34dc01173004e462d174004e3c35172004e3442fa60045a800be009af7c00bde5645a400bdc3a45c124bdb0945a011445155559566aabbeebaeaaaeebbee5295295552492a5296904df .empty .empty) .empty))))

private def orderedLLLR : Lookup ℕ := (.node 35 0x62a77da935b00925ddeba4f4003fd00024f82d278279b5204324f03aa4d069a55832b4f81226502db48141c714fca539923f940924d80035cc222728003f9031a4cc3aa4c85224c431a6c8555451545554514455556699a6a9a699a494a492a5529492b690704 (.node 29 0x491346aa0cabe7f363691d109ad221a0cc4341202483108dfc421a4700074a80083021d05a09a0a400bbb0789193df43e7e20b929d1025281a08905094bf80c3521000c022bb450484a484a484afedf494a494a494aa495a688618 (.node 26 0x170244c004028007f704d026004efc0047aa0d5d200103e88d7000040e9288122527740023e5285fcb62bf346180200685c135f92cad39001030005705bc3fb3587f50011e88c2fc451441044115555545554515455996599924a5524a494aa4aa6905a3 (.node 25 0x1302448cb698c7a8f17651d60023c0006982ac8ef00238000208800944000811001fae1a68585340300118f0bd02c002038a37eb000976000ffc19a0800091200080b001fa44a4a4a5a5ada485a4a4a4a5252924952a68857c (.node 24 0x23b4015c719a0000118e00202400fd1ec23b001a1500200401a1e001ffc0080c003f40008ee0020200080a056850248070fce4123a0d111ff4447fc11462444804093f3c104411441155659555545595559555954a52554924a929299690554 .empty .empty) .empty) (.node 28 0x6060f6c061c7cc4de2fe00069dca2810904ff684a09c007ee5c6918b4d2280023d8a848b800a3e015a700034ca4244c000dcf00103c0038c4a740d8013c122122c44373565956595555455545144515455996699494924a49294aa52a6905f0 (.node 27 0x2682c00350fde81c09a3e000c058da76800d3a1a20a800d3c102054008f700302c0091552d724aa823112064288fb00300c00d4100209800d33e8205001e6121a03c008fa16b010515455556599669966996699aaeefbfe94a54a525252aa9496905c9 .empty .empty) .empty)) (.node 32 0x240d4c4ee800ce800124e322404a5480000ce77c131b4b306c008c9e688ffc911fd7935bc334e2000fda00124621b5b8944790868e89f18340026302c60cc271920011f893a32851545144115455545555559555996699949254a4a5292a52a69068e (.node 31 0x5123780055124ec17cd1ba2002301ba44ecd31916e904b43cf0c004be0015ca8b582d48b054006a3b56fd9085a8c0035b6c44178a68a14d1823a725ee3c606800926d0d23e4a5a5adedededffe4a52529494949524a688667 (.node 30 0x12e48800d450025e70bd3db4e484008b6f1e281eace404e62bcec0f0d35a8008ac0035080089f0030480097a00301c0092008a2780089c7ab040009780030380091e00226c51555554515555956599a6996599a699952495294a924a92a61063f .empty .empty) .empty) (.node 34 0x39b6b0004c8926d343e1260005de125496800ff00492760929152568600093a69d25d81d751b849c2b4a446e1a2c00277a4b4b00009c9cbe32010a71a4b7ec55d1c2b79a04a2b3b455956699a6a9a699a6a9a699aaa9a699a95294929492a492a6906dd (.node 33 0x33aab88e25bcc18001ad6002408424924588d40027800024b3d44950009290012fbf23740324c87ecd44fd9250002468a4482000cec00131e0033a72a8e084491004120a5eda4a485eda5efe54924a49549254a4a6886b6 .empty .empty) .empty))) (.node 41 0x3f5ae59c36cc3137f6d116f0c777f60126c553d6c4820aed8206c92ad74c8208ea8206c430ed370006c1a358f451e71ab17d148976c10006c3ba6aeaa2f6c880071a47a8e7d0f6bcbb46e9cf9f427d0a13e84fa142850a14284fa1427d0a14284fa142850a14284fa12243f6cd96ad486cd922624408102440912204881224409122048052a494a4a5295292b6b87f1 (.node 38 0x81aee0027920012a126d29808d404fd1aa142129420a39841129e00239aba12800013fb1f5aec0493022952c8001aea0014500493f8f61acd42d30004d2c6001ff40cd2901253f6191aa24a4a4afffefffeff4a4a4aa524a524a5b68877a (.node 37 0x2524007f092895f0022610aa57000533092d4d08a47493a51c534ad800d4f0013c2004f88004a33729451d52b409a51000553b74d4e0ce4711d2508004ac8013ce92d28314a90c004411445154515455545144515455952a529494a49294a9a690753 (.node 36 0x92db5e0013f02992c40013b00b244e08939ab7dfb6b0a386135a98001a96001a541223970619d600245302126a3592b05d5ae8afd39629678926125600244d26126e00239400127e480a48004a4a5ade492a49254a4a5294b68872c .empty .empty) .empty) (.node 40 0x4a259c2a524222feb08747e08a9903a6c08959840252fc0037384ad17800a9312bb004a260c42cba619d7f03f478d228c0946bf1bb982001fd4152545bed47000a8c377afb5d7749915555955555559555555595559555959529252925292929b6107c8 (.node 39 0x53259885a8b9caca2c09a8ac0028a92635e026254c19cf2821a55052cf4c192549e429aae436c5b927f8002594a4a7d852c8ed66a731b93f8e0247520235e8c1c7390e38425857200935c0104451545155659965956699659565994a94954a4952494ab6907a1 .empty .empty) .empty)) (.node 44 0x1136aa35dd01f1346ab67baaf00002b003077a78028fff18f1d72b71d62753d4020da1753002066deb020ff960ad9f0013cd08cda048eff8880de50f2ff6134d9d4f5228026db3af6e4c2751df867d7e74756c6c63595a595959595959585959595959595958595147483f3f362c2d24241b1c12090908090809090809080909090909090908090101000000000054a4a494a952a4a5b6c08b5 (.node 43 0x9d38b80055f064365822e9c032b6c188b694004005f6b790df3ff8f6365e1c585cbab688eec7c828b860004f613036345eb67175cf542b366d6139d0007d0181364c0cd77c003650005de4104411441154515455555555555555954a525494a5252529b69088d (.node 42 0x15bb655d938d8213fbdd0b6302b69bc0036d507d77812385db9f98e0bb6c924378c353fdc26e8ae543fd633cbb1fccf2c11bfb814d77038363982b85aa1c779a8b84c004f0a9f362e7a574c00361010441044114451556599659966a9aaaa4a4a52954a4a54a5b690866 .empty .empty) .empty) (.node 46 0x92fac002f5c002f28005de8ea37980a5884002f24003954004e6798b948004e5c4056040030bc5e5868002f2c6b5b7c002f20005f7d7d377a216884002f1c002f14082f0c0c4e4c7e4f766040004010445550114451545554514449294aa55294a492b6909bd (.node 45 0x30b4002f08002ee4005dc7645ddc0030a4004e480a393c004fec004e2466cf326337293fb8dc13d9f85838645ce9c45836d00c586400309ec75860004fdea7c4dce644d419c4e06059f72cf3cb3cf2cf2cb3cb2cf1cb1bafb2db2cb2bb2caec9dd79c71d71d75d75c75d75d75d75d75d75755555540f3c81c7000924a549254a52525b6b0963 .empty .empty) .empty))))

private def orderedLLL : Lookup ℕ := (.node 23 0x1364757c9f9c007e69d230e999c7265f5000adfcacff52b3fc1ba2fc00401001f98004735aa31000473a6230da5472c691c8008bd9e22e2005f808e30a005fd802b7c080808084afeda5a292929294aa49252968852d orderedLLLL orderedLLLR)

private def orderedLLRL : Lookup ℕ := (.node 59 0x103d30292801c5094001f68000fa200083f41f5608e9a3b40011fd13b9f5856493803a7d2bdb2c5015d3da1fc7913865526e93e839b8ce80f47b0ea23d66eba7900081f126ca9803a8489ff624858586858586858685868685868685868586868485837c7d7a74756b6c63635a50514f4f4f504f4f4f4f504f4f504f4f4f4f48483f36362d2d241b1b12130900004a929254a9492529c6c0bf8 (.node 53 0x51b7a14fc7ce2d39581bded5fbb76e04495800315439589400312ca2397000404fed478c11b16c0047e04eb15800404b2537b40040326eb78800315031314c29c03b26b824004028005ec800314851545555559565996699aaa9a699aaaa94a5294a52a492a5b690afb (.node 50 0x621000db12b86ec95cb4782262232c8ca088620de174d8007e98006ec00061f80061f0007e4db36ff8007d9fa96eb8006158009dd85274f8209cda008f080061d06e612812612371b8e371c8e391c92391c8e371c92391c8e38db6d22492484a5294925492a524b698a7e (.node 49 0x1faf382e7814328d1dac261dac211dac231db39a104edb0013fd000faf104fb2001bc790f16218b6e2000fb18c2de7d7cdd4264dab308e770f5b9e308da7108daa00141f000da90013feabbbbbbbbbbbbbbbabbabbbbabbabbababb9aaa66644333323323333233334010a5249492952494aab6a0a4c (.node 48 0x12974b0006110006104d574d0007d877b8c000061e81260f80060e88172c8007d74fc8bb00061d80060e00060480072a0007d5b3d8c50006170005f08005e3000dac800db00006154aca45128a45148a45128a45148a45128a45148a451289408925292529252924ab698a20 .empty .empty) .empty) (.node 52 0x3144226360c2e6810e01230b7708d62791ac4d2360115938042c8028e719944d8da79b128976264bce6640dff6a2cb000062cae6c4e62e7c2b9b100209e2c4ee606e2847fefedafffeffffff24a492a524a52525a688ad4 (.node 51 0xb11031bfc40020081396e30007ee807cf8000201e000c4902077d0004e620d67bc000c4842cbd60ff3775171db8188e6344e8cc23db76912e3b0000c433fc77c8004ff08d6c36024c47000622c924b24965b2cb65ae391c6db71b8db71b8db71a69a4ca2082952929549494a52c698aa9 .empty .empty) .empty)) (.node 56 0x2374673fb49301ab19c0040c40339f00041040039e40040c809b7f009b8022e38500338100347fa10380c6047f191b7e808b7e635c8940031bc0040d17937e0004059dbb7c00931986ab3b8000000445595555566a9a6a9aaeaaaa9252aa9255494a924b690b6f (.node 55 0x819800385400202a0f0df706663280031e400233608ac61000bc183337da38e3c012ece501363b84bc0c0cb5c1600102d05b70325bc7644458c6088c760a681600037d400202eb1edf26e8b3f8003170559555556599669966aaaaeaaaeefbfea9254a5255292a94c690b48 (.node 54 0x13496c88318b10b9eccb4050004c9000317c52b1756ecf9c00317808cf5c0037bd2bd88c2ec034004fb015c960fb4f3d5746681947d400316022315c00402d73b7c4003f9c0937b98ab7b05555559555955555559965996599aaa9a52929252a4a4aa4b690b22 .empty .empty) .empty) (.node 58 0x103527ca1347fc9080027fe00b1ea0058f49c34788049a060251d00326398193ae80020780f2e3206667a1ab47188459ea000e7a04b81d80047fc4b99e6150cf200063a1c23b784be075494e529ca729ce539ca725b04308020084010842008401080200840108420084210842008401084204a9252949294a494c6a8bbc (.node 57 0x30c88036b1c43d33c409b1c0003a480040de7dc6f13731a80033bd96480117b1a517baf517c100004b100031a00356b8a4b1ca37d60d4eb180006d8d4eb80a0239742840d803411ba04f7c354110004f5855545154555565996699aaeabaeebbffa494a54a52a94a55b690b94 .empty .empty) .empty))) (.node 65 0x3ad6000379008a4c08d6c881322861cad5a1322821c374c00227ed665900028660020d8001fa971a5e00027463ee4b8f3e5123e2d24001f5836a27c0036b518b0300020d404f02e0020d0f0ff6d7c6318a525194631946518ca329465194a5294a5194a5294a519494b5ad495294a4a50841ce110400a4aa52a4a494a529b6a8e1b (.node 62 0x3ee1fe5f98004e288cc4ec18d84826c1980041764dd79c3fc171bdc8d058d09c58bed81857983c416c005ed800416461cac0accfc8acc8a869d8ac2b44e993c18c05c189f3d79400417e44d7803dc14e08618596996913d03d040f40f41041041041041141044b302001001040040041001040040041001040040041041041041aa52a54a529292a5b6b0cf0 (.node 61 0x3d0b1c0ef4179872e1829105a669aeb120416266e3ee42d0551a9b49923415028e5545b33f13048fb2105a440022623c97ca0358292467d200020a0723245035d411f2cf8c0027da0d5a8c0009ec81956e011445595559966996699a6a9a6a9aaea52a92a52529494a9c690cc9 (.node 60 0x1feb4855c13c00412429570800412010561409c11d966d84914114d1c14411d8d961412be5decc0040fc2747d1f669e9f247b90656129f4910184fa81e47b41fc8b800413920d8d400412db9e8a80040115555956699a699a6aaaaa9aaea29552952929524a9b690ca3 .empty .empty) .empty) (.node 64 0x7ef000de78067f94a6c0b0207f4000c08800fa101192390ebde0a4833b4bbe00d2832c28bc101191f1679278007e50007de800bb94369008c29230c2d42055b13065b1d0d3b540d5dd2cd8f223c8810204070e5c3962c58b152a54a852a14a852a542952a14a850a542852a142850a142850a142750a10214260c982044808122000055552a9249249249b6b8da6 (.node 63 0x9197b4012af488558702b27ec8953f50b4d6a0564fcc04abd00b162c0009d08004e7a73350604939c09cae600370ecc3a85c001c36000a168003ef0002852000fbb110a1e8003ee8d9b79a000fb9006bf3c68cf9f3e6cd9b2d5cb962d5ab16ac5ab56ad5ab56ac5ab562d5ab16ac5ab56ad5ab56ac5ab56a64e9939e3e7cf97305cc0f204080812204802492a492a4aaaaaac6b8d38 .empty .empty) .empty)) (.node 68 0xa6408400309c13519e262b2000040b800203db552ed040bc295550c11a212000101d0248100228090b4a32a0c16f800080e000406800203200177c2b69658005e101023160013da000c0c87a4e92aaaaaaeaaaea644000401040000011552529294929492555b710ec3 (.node 67 0x201e7f0a1463a5f180027f0f81181412918173458c36ad6200116dc1cb6d173419142a5d045143100084237058fc3ca0e01e52f10009d13fd48bc0028ccf7d14034ab1c800406000200c001159dddddedcccdc9a97776666666676776767777878778788787787881212101101029492552aa525292b720e8f (.node 66 0x13bc49b14208b649001010001092001b6b00143700107c013081001f4182f41e001080023b6a1b9c0300106d001bce000ffc000fb5021b69ac12632532ab00139d001394001b642413f4deeeeeeeeeeedecccbcbabab88978883232223121121121111111211111111110a5294a54aa492924b6a0e5a .empty .empty) .empty) (.node 70 0x34ba207bc1c82620e33952ba000a00000511800212e00144715b837928df4000209800178a0069030006db02624060013d00009f70ad702400278c3c562f0b3ba1800407c51a14832d43b02e84b007d0c8114411445595659566a9a6a9a6a9aaec5252a949549494aac690f18 (.node 69 0x2284a3df1777be345e1cca3cea17fbb233d724620041b9899f24ad28a00274a17590c00841f7962d0020c0004214a7a1c8010820020d200415844bc359119f186dfa0941081281c391c8e371c8e371b8db71c8e391c9238d94400000000002009252495294a92529a698eed .empty .empty) .empty))))

private def orderedLLRR : Lookup ℕ := (.node 83 0x1403000fa680652b0003f86e394aa000fd88005ebc46bff8001790156c080008cac002fe0002329000a530005f78312952002328268a4a17757cc003eadf395f01d29f79775c5c002f2cf0582f9988888776767777677677776776777701111000000001000010110100101101025549494a5295252b721293 (.node 77 0x2e07028002f5c002397698be3812518f852b1c00178d046ac689e5f486c28c268d46039aa2d0756b780028a29f958f000dba7ef5630382b166995870e0bdf070561bfcacf80c9add102a2c800520800445555555555556599a699a69966992aa525254a929252b7110fb (.node 74 0x2e3a2aa4fdd3800a352beb172d6d42800a2e000bf525ab4c800bf4800c29800a25800a24296d69800a04a36a21800c292f1a20b51d46864a1f022852800a2dc24963064a1a000be08868508958506bd7b35ebd9af66bd7b32dcbb4ea4a8309c3960c139d3c6cd9b366cd9b3670d9b386ce1b3870a961a3420002040010204081020408104040814a4a54a54a949529b6b8fb5 (.node 73 0x427e1be5441c142a38b93083c42784861382430b8239faa090c7440d339000109b00085a98c50f004e164001b7319b8e38885c0000215e1430b0000c1280042b80038787cd1f901c9420005f8155555554514451545595659966a9aaaa25249294a94a54a5c690f8d (.node 72 0x508000a348017ad08a87505df203da03c4d64a5a60f400499000a030011bd366f1940469680bded011a64e26214050e01292460f24300213483d1481294f0014509c24640000084adefedafe2525294a94a492a4a688f67 .empty .empty) .empty) (.node 76 0x56ecd840d1604359080051b048d17c285c1c055fbc2ad1383fda703fdfb809ceac09de47365a6c005e3c95e080004ea43c6b70004e9c005e39d35a8c005df4c5d13c004e98004fe4007d25aaa9a699a699aaaabaeebbeefffef6a4a49292a54a52a494b6910d3 (.node 75 0x37d730009ca8009c5800fa1a75a26859a22800bb982fd478b8abee9edd42f4a265efb80abfbdbaf3a22713dd9044a212e1b182eeb1b800a421d8be4a0fa35addd6a8c5a2bae3a2b000a3200fd4763c98f1e0c18305fc183060c183060bd7af5ab75e9529f427cfa13e84f9f427cfa13e84f932a34184e17af4c9ce9e2a5460c06000000000000a4a5294a4a495525b6b9048 .empty .empty) .empty)) (.node 80 0x144bee000c5e968dda00104680abed83ebed000beade8c2a952dd4952be6000dd9800c2a70ce06800bcbfb8fdb87abca83cbe8954ce707adee92ac1d15ad6f9dec11000af7960af5458b19f3e7ef9fb770e1c3060c142750992a64c993254c992a64c993254c993264c993264c993264c993264c9d3214484c99324489112244804aa49494a5254924a739199 (.node 79 0x1addaa7fc6e7c565efc1bd785d8608426d28026fd2c48524d61d75c486e804857ac004eb077d734005e5037d6e7745ab8056f6c035248006d6c1ad244006f24aad238d4e0e000570cc75f086c56be8a6982185865841140e3ce3ce38f38f3ce3ce3cf3cf3cf3ce3cf3cf3cf3ce3cf3cf4092892820820c0000001001040040924a52a4a4aaa952b6b1149 (.node 78 0xd8dd7886d23411a91805b48b00ebea1115224786c9a0dfb371b3a50adfdf4c04a914001f4a000a440005f2c00290e621483298a3285d6ee40028c5c6164c000a3689fe0a8b5b6ea111ae82e3db68095ee01144115451556599669965996599aaea5254954a524a4aa9c691121 .empty .empty) .empty) (.node 82 0x124f6c0029b00013a80c2b858005e1dcb404a0013c7000a38bb552a2383058001470000a33c546ef43fb82600139f0c0dde2e55c342a388024d6b20009f28007ec00627a2231bb1000faf0006f4a8a69a29a68a68a29a29a68a68a69a29a68a669259259628e28e282186185f81d6dc71c71c55555558e3ce38f1c72072009252925294952a4ab731243 (.node 81 0x8a75e35294a1637762269441377605fec8ad66e04fcb7a200277ab5f8165be75c0036ca127fea00275a0029ae0036ec4a2e140036de1b77540029ab1e387a00281620f0800037c200307c242fba00386f5b5ab6ad6b5ad6b5ad6b4ad6b5b56d5b5ab6b56d5b5ab6b56d5b5ad6b5ab5ad28e7b9e639ce7000009524aa9292a52aa5b6a9206 .empty .empty) .empty))) (.node 89 0x30b0000e022f535d2028dee0003088000c6000037b0cf8c182ed382a000c27ea4306a000e52855308604ca618002990110c15a47307e000a6081f3110000a1a812297c04a7100ce303a8fcb13f0cf7af5599321c374ed8a8529122448952244a9122448952244a7cb161a38200020000000040000200080020408102040800204081020408025494949494aa4a4b7b9396 (.node 86 0x381604891382804548f12ca2e85c5640002fea14d57e1aace480051d400285608542118b19884c5270003034001485000a0861e5c44532fe8866398000a5d16161e80028221d5413000dbb8136f66f6a851555595555555900040104410409495292529294a49b711320 (.node 85 0x52e5c7a4e8017f2002fe6f1f85000bf5801bd70031440071049ab1d801b7808ac3a14e27d96a4ba3982ea429364ce0d1a6a4b34d676ae70ed15d03e2bbf0c796a58f2faf1e57c438a5bc964b2c965b6cb6db6d71c45144124928944928945148a4514a54a55295494a92a6992f4 (.node 84 0x53982300146e00189c9a94980017cd0014b30017b90014af001c057e5495305c1700147403d40d0014e90017e8a618241bd47300140c06140a00232a4396130014b49757f10014daf717d617982d0014539aaaaaaaaabaabababaaab9666765655556545454454454444533434341110000a54aa9494a494aa5a7212c4 .empty .empty) .empty) (.node 88 0x212e73c0053001a52d5bbd6c000609cf5e1d00052fc0061300050fc20709c005048006de4005939e6fd14006f4c0060e590fd84006071ddf0882fe04dd37d70005fe429d1bcc5d65400628c09d644555455556699a69966996699aaeaaaeea4a552925252a92ab69136e (.node 87 0x72e7401b526425d620036761de529c23e749b5527891d8c60470810357ca046d74005fea955a29625fe000674c0952f00053b01e52d84e5648005f0c0061f15a52ec0051d80053ac006098b3d36411441155559966aaaaeaaaaaaaeaaaee52552a552925292ab691348 .empty .empty) .empty)) (.node 92 0xbd00005ec0003f7200179f140c4c0006e06c7b0ea0017fdb1ee148005f88002f34001f4c03ec258007f34003124001fb2000dc122a7ff40036e098205a064db37b87e400037a8001b80400c2527c6f0c5155559555996595559966a9aaaaaae095292a492a54a529b71150a (.node 91 0x30a059d849000c2680f79b4b3f0840939d1069f0e097e1209fb81c00179e299e368005e6477f06e001b5cae8f360005df8002f38001788000fa221462003bf40a0018ba000de50006810002f315a5694ad294a5695ad2b4a5695ad2b08c1f08420f8421084210842107bdee7bdee528c0084211000049525294a524a4a9c6a94cd (.node 90 0xdf1800bba332ced255dbfbc6c4e800c18af3f0da97bfda77c1b226fb329fcec8e8f0f822c52800c60a57c3d90ec4a00adbf000c1d800c3ea3adbee77c20bceddd021c2c800e34000c5277eddf871e3b7769d586bd8a94ea53a952a54a952a53a952a54a9528508ef9f3558b1623486cd9212242840a142850a142840a142850a140005292a4a524a4a4a5b6b942e .empty .empty) .empty) (.node 93 0x138e370ca62a518314e091e76194c53083683a86b4302c5c19340c470006ed46d3114349ba11b4c3f0577e606d30ba3a585c000c2b86179d400308a3bd9db63104906161fc00370e615889000dc200070ac114455545599aaa9aaa9aaeaaaeabbee52a4aaa4a4a92952b711530 .empty .empty))))

private def orderedLLR : Lookup ℕ := (.node 71 0x8c260184244005020edca70005014d5606c00425432c1f5355dd40041e4006db834c691c4d92c0041e00941dc1a41d8005e2d28468c21d90446c1d046c1cc00500adbc9480050055648e45144555555555595659555956595669992a5252949294952b690f3f orderedLLRL orderedLLRR)

private def orderedLL : Lookup ℕ := (.node 47 0x46f023da47a0017fe1f1826537cd60017ea042f00f01db0002fca001f54001f421b6ef60262d8f5e5180018584822b00036be001b50c8227218dca60036b1251b3c575b4c002fc96f647918c9ad731ab5b16c6318b6316c6318b6316c62d8b5b16b62d8639ca6294a4294a5294a5294a5300004a5494924a94a529b6a89e7 orderedLLL orderedLLR)

private def orderedLRLL : Lookup ℕ := (.node 106 0x11cd9e57dc043b9d4bb638b4a6e3a28771e543b9de015c78480e388008cb72a38ee019d19000fa784c745c003eb228dcf30d6e659e48d506ab92c339ca365efcd00072499e4126819ce9000e5856ad5eb57ad3e84a952e54b972a5ca952e54a972a54a8f222c68d020b770e1c3062c18a83e80f973038785000400102040800204081020408052524952aa4a54a4b73988a (.node 100 0x10833c6685e1d000c321376079eeb446001b838991a3000600c96b2006f1c8f000c3017962e45db9d8fa98b63e4e1a0006321d13166341c7c000bff800ad9c003ed6fb9a06000fd2000618c0030c40023358898898988988989889899898999999999a99a9a99a64545423232210111111114a4a52a54a4a54a5b7216bc (.node 97 0x390e00404000390b87b8d2003ea65d3850b8bc2ae3becff5b862b239d096bfec2c376c534742a9b758c73ed96db858003ed0003956003e9c2b381e4dc00e0036f4f53952e2b8de003ec420383f39d18d6b5aa5ad6b5ad6a5ad4b5ad6a5ad6b62d6b5b16b62d8b6318c6b18c6318c6b18c61ce741d0054a494a94aa9292aa729604 (.node 96 0x239a000e230fd5ff0003176485c24830c578287f04002f361ddc1e00cdd10d262b00037121dd8a8680cee83f72103bb135dc9f520eec6f80071146e2fb0c219d41fadc40467f00992f7451d7c4238e0c0005e4a492592579e79d7975d76174104114112892892830c310000000100104004004100104104004104104104104104108108154a952a95294a52ab7315b8 (.node 95 0x2f42a3b7c43d3459eb312233b11eecb13c09ce22cbb10c233842f2b1bc3d33bc0037b409b136004e2135313223382d3531b600310ede3f271eb1277c466570b1179ebf740031b02e31214a5695ace935b16320c000000008000004000802008401084200842108421088211044108822104415249294a94a54a52a72957d .empty .empty) .empty) (.node 99 0xce33b00318e00616822fc8b1600024b188007e49611da801f603a3ebe008cf80cfe300233c003f8a20679400fb4cfd8b27bb1622789ca10c5810a3348431c183679340bf6681f58dbaaabaaaab767676675666656656666667672121220110101101111011011010294a5495529294929721688 (.node 98 0x1a06771906053ed7d74006008005fd8008d43ed62b86189ac1162800062f80060f0007d5c006728005f387a67880060000072897a7ef073722c008ccc007298717d54008cb000807c256f0218628618a18a18a28628a18a18a28628a28a18a28628a18a18628618a18616db6db71455455534e38e38e1c71c72000404a929492492a952aa73163f .empty .empty) .empty)) (.node 103 0x1c1042a719c001c060eb388c001bec622640400202802468b6791fa508c619ce218e3000672ddf1c320266869919a9b4507218f29a190006fac099a9851a6f9b051a102286439d01c6605a60a0001be80266a5965956699a800000000001044514455554952a525254a92a5b791747 (.node 102 0x6f9e4618e553c7f400018e20006330001c4b4846a40001c4200c72a8541878000723000186600064b0001fbb24e72680018041bc642cec1c3e08e70d40018dc0cc6412051c2d0228e0c3798cb0013888001805aabaabababbabbababbbbbbbbbcbcbababbabaaa9a666555555523211121120104a92a55294a5294ab7a1716 (.node 101 0x1411a0052c6c8fd19e8fcc650a8c6d000df283f1c1000def00d1a4800e2578d1a3a62e1c0011cc80119f842d079af19b590c5b906c5e0e11a2af0c56b88e152f0c709eae66a6cbff420d12420df224d369a6d36da6db6db71c9214912492000000002000402085294a554a525294aa7196ec .empty .empty) .empty) (.node 105 0x81dc956b627306dcac001caf279c98002475311c702f5c9b801f99001c6abf9cd1002032029c8d931c72d3a060841c88085c50001d14001fc401a02e001c1a002029001bed819c3322dfd4001c479fa0a09c9d94948b8182796f707067685e5f5650515151515151515151525152515152514d4e44453b323329202117180e050600010101010101010101010101019492952a4a4a5525a7417c3 (.node 104 0x2a49ff70007144001fca000713c001c4c6da63c81a1c4900c724400188c338723820986800062080019d503c7121d21c3f0566418c31cca00061840018460009c51ed18b8000ada00018ecb9863bc499c2e01938d2ebaebaaae18986500010410410410410810810820420810810820420820810820820820810820820820820820820c20822a952a9294a4a529b7b176e .empty .empty) .empty))) (.node 112 0x1d7c02c252dc9c26bfe8000e268ceb9f40011a58c23a303a2e6e8563c564ace7ca2bc0d83eae7a19a4014000e7b0003a0c02900e8fd39d60231a8855b9ce00138900039ca702e7102540340011a50093f717be2f8c5f17c62f8a5294a35ad294a008421104210882110441108221044108822104411084210841529524a94a9252a4c7299ce (.node 109 0x29b886003f58cd39980037240037229ac0ee00371800466eefb94851475200371a393942003f5200480c093f4e0fbf4c5bbf4712c69e003f7a0037aa113f4409394129c0260036f6080048085edadede2925492954929494a70995d (.node 108 0x24e4fbfd7881233f3ab1dc9935d1c2763734a8ab8e6001c39000fcd8007f2c12371e001f9f000e480007e54103c4e001f7417d0308006e2c0037e6965f9c056df7de07884003ef6ae1c97000dc50007de851545154515454001154555565996595949494a554a54a49b711935 (.node 107 0x2ec3c4a001f753d2e418007d8c29b905359f77cc0e3e8007ecd4ab90200208f14ae3d8006f2cbe39fc001f7313affc0006dc400370a1d2034000db3800ada97cb8f4002715120e3f0007dc933c744001f6d000fb56df7ffffffdb6baedb6b244924926924926924c94082002005525552529294aa9b719908 .empty .empty) .empty) (.node 111 0x48c0fca0635263703c8648fc92d3f9e629cff614fd682373705d471a11dcd8112e700007ea00039c234e008000e56b5b80bc1239e45d1cde000fe7240785c8e4718225cd6238f0b528796f5c469046de26546e88024945148a49148a49149269a6d36da6db8db71b8db71c8e3aa9494aa94a94952b7199a7 (.node 110 0xd72014216e788578f9c9ab9e0d71f9e192f1480083414539bed71f9414ce6a2a27eb809396a4b5cce40af152fe7dc61bb9a68aa3f023ae5a13e72cc00395c44e2b128ae4e000736c004749cfdcd7001204043735455555599aaa9aaa9aaa9aaa9aaeabbffa52aa4a4a4a4a955b711982 .empty .empty) .empty)) (.node 115 0x2094000823bfb238e0008d68009c40e448eb1f4208a5a08ed800207100091d81220121147f7c0023553a0809c002b7b1e480458020094688fa00020700009034241ff904c9010781fd94008e14131fdeccdccdcd8898898984545555455511110111111111111111111112121221222214a4a54a4a5252a94a821a76 (.node 114 0x138e580080ac007f6cc18fe4777f680e8e19997f60e08e540080d5bd7f5e168d64007f1c3b81d0007f59d78350008eadda80400091dc00803000802c0080f0008d4c0080840083f0008e8e338054555565996699aaa9a6aabbeebbfefffea54a52a4955254a4a711a4f (.node 113 0x24070003fa2000ada467cdd68331e28102384a00080080027129d69fd596940020007158d6d03683f1e310613f980247878f54fff0389d0902e3c6000071503e4fe10309ce612837463c081bc000df80491e2f1803eedcef7bdef6f7bdef0842104a92a5086218c60080200040008020004000802000400080000040008020a52552aa4a4a494ac7a9a0d .empty .empty) .empty) (.node 117 0x11a36304ef1c806716400476e415c520d11d7000adc43d46bc00235f5375c2c0a8fcc1937eb02a390000e2a94873d4a4471e049e352d51d014874280d4842785bdf3c31ae8d478d03a47de785c89aab8987878888984445445454511111111111111011011110111111101101111052a94aa52494a494b721ad9 (.node 116 0xde4114d8df90008d70054838001bee000e8a9af906800378200235b956f198006edc0039da0023b3000dc70008d07d9bc6413644a01ee58800715c0f475a236410000df4800729c004038002b6b78888888788888887888888878878878788888887887888867776555555556000a4a4a492a494a529b721aaa .empty .empty) .empty))))

private def orderedLRLR : Lookup ℕ := (.node 130 0x41f40047891f41f62e48120941ec36481e3642143ec1e62e41e079c7902e41de003fc003489c003fc65ac830003f90004e4c3e4197e8481cc8bfb8003f0200408e004e8493c1da00401c00571305b16c63108421084210842108421084210842108425094a5284a5294a5294a5294a5294a8e741d005525252554a5254aa729e4e (.node 124 0xfbf0484d5800104d06ec1080011ce26148f6000fdf0003f68001390090c110000fbe014ce3e0010110d6d7960011b480056f805d1b6909d6ea0011b38004aa743504080046c002303c00047f6000fbc4964b2c71c8e391c8080402000402080412082412492894514a5292494a52954ac719d51 (.node 121 0x10da08b06c917ccca0d50008e1cfca0db0015b3c001f46000939061a06e001d4cceaa04322e9131b2209e0015b40bb20758dc8208e4a05b01c8174e4a454030810856205c3928ebc00203f2548fa400203e0015b380020039d9d9e9d9b9c929389808177786f6f666666675e5f564f504f50504f505050505050515050515050504e45453c3d33342a212218191006070001010101010101014a555295492a52a5b7c1bb8 (.node 120 0x122b8f36680e589a01b6f28e9400209806680f50a1d2e04680ed17a07a0c075383620da1087274499c93000adfc5f1cfc83138dc489cf71e4746843ab730f8adf800203a20c816000271c20c825f6db6db6df6db6ceaaa18983cf1800000400000010000400400010000400400010010400400410010410400410010410402929294a4a529494b7b1b5b (.node 119 0xce80cc00271b0091e651eb4e3608872f9000e807d0a7170004054024799000138d0001d0e04d3cba59e755c9910131321e5c2643a9a36282f0638e29bf59d4c2ef406243683e0548e1795c9c110009c480006fdafbf4555455545554555451545555559994a4a4a4a494a52ac791b31 .empty .empty) .empty) (.node 123 0x8b1b50008214004e3a8ca06b42303185b81ab824e268ca06793d0418008d94d4482e001f5000138b08881940dc782001f5a00d0a30068d9803428600234200109f8008d30004786001f6454d0400008efd6ec1a5ce779deef9be737ce6f9be739ce739ce739cef37bdf377c52b49d23294a10845f083e0f8414b4a4005292a5294a555295b729d0e (.node 122 0x15ba0011b20cd07300119c4530a526f1da48d03133722985306f80128e4d506e7d306f0011973bd02c80107e80103200138f0010482d51c8b8d04fbb925c3d103ddab0800975c881b06c8a104ce9c183058b362cd0a3468cc9b3264c993264c9b3264c993664c9b2a3c78f221ba76c54283e80b172e5c7850c000000200000000400102000802aa929494954a952a739c7d .empty .empty) .empty)) (.node 127 0x18c9ab9a2a103526ae20b7a0c600083e539f535290838c1120a7a068305f723f430482980020c56ed38e4a3a10131c82880020a3ddc930cc9a0a033a83117323fc29e82857820c00009c90ed20bf0007ea8555555996599a6aaaaaabaeabaeaaaa9a52a4a9525494924b791dc8 (.node 126 0x18ff08069c80000fe91a59c7c0511dd02247e20191e71ee9c900191e58009c700011e4a0141c808d1d823147d4000fcb000408d8cd22a822406c52907423c475404904eb3544c0b391f3000412dd1504e000474caad04a824945148a45149269a6db6db6db8e371c8e371b8e371c8e3aa92aaa52a524a52b799da1 (.node 125 0x127e161b8ef40080b03382f8628e487f8224127e10007e08009050c28388008e20b381987d7df4007e0000902b5982f4008da3a681fcd59184007db8847dfc008ee05d8230008d581191fc104411441040114410401144114455954a524952495252a9a711d7c .empty .empty) .empty) (.node 129 0xfd04e1419e00122d00041d200123c526428015672a24541ba51d130959572099907736a41e400139281247fe9455c380047ea0011e10ab9c8262d29391c41ce04d1df013419cd45202813420e2fd0698004781194a325a96a590842900000400080000040008020004000802000401084210882110421088211044192a9494a4a55494ab7a9e15 (.node 128 0x3044c60008ee4049065009240304642040ae832400107883da3fa09b419024c8ff46110900e8a45711844d93b1394845d06389aa44d014426a00c8fac53d13109b23c70a941d82ca9484d5507281c23fe168426800c8418555455545554555555956599aaeebbeea4a4a4a5294aaa52c791dee .empty .empty) .empty))) (.node 136 0x5162295848622e162180048a04595e7800490af952159d35864001214000592d569235013573a2ad5cf033426e1053bb86240920015ce000426c0495cd8124e8a0013ba800ada40013a310aeaa41dd5cd4e8b19f3f7ef9fbe7efdf3f7efdfbe7efde3d68d15a14464c90221c00000040000200080000400102040800204001020008002040010204080529494a94a549294b7b9f4b (.node 133 0x2a55c90009ca0a69c94002b99003aa9d70ae1800ea6d8856e200139a0269098134e6209a435d81394826920800484e0027390012128009cbc3348645e272a0012408009394eb4e4e48a42325122b1b6af305144559966a9aaaaaaeebbeefbfefbee92aa54a52a529492a791ed5 (.node 132 0x91f000121224d272e1244860428912c001216f222738000485e000ae010892112a12c2f0be485817cae4d0892391b5242eca04e86000907800120c85724004604e9800090740015c5000245900048ba00208d451555554555555956599a6996699a6999524a5294a925292b811eaf (.node 131 0x125c864eaa20011f60013888001209f1c48360011fb00186a0001209550adb20011e6ce6adb00011e8800ada20011e67ea49000015bb5b69c848b0ff31e29c86000ff200cea9c000ff1000ea68aa11e500056d918922c26d36db71b8db6db8db71b8e392492492269a6d36db0402089549294aa52a954aa819e86 .empty .empty) .empty) (.node 135 0x42a73e8e50940f48218004e7a29a0aef110928009ccd814248c0a26821d3a2302848e1942450ca73b001399024817bf24ee80020ac1310265509cc0a9586600204400109cba7d588fa408adafefefedefedede92a4a4a494a49494a789f23 (.node 134 0x139d5fc8486984030031ffa0767740007f94a34e9bf9a1051f539e02682b5ae592609a0a8001055801d553324208f64e4c0010520535b900040e40020480415ca1535b68f03fd0002040411618800812851441154555566996699aaeaaaaaaaee9254a55252a9252aa791efb .empty .empty) .empty)) (.node 139 0x411b800274e0004ea2611d5940015bb800274800048165049d48e312368174efc30848c8694af54e3124800025320004e6a05491a400119ca664eed03e4762001395d5e92398004e3b31048cf5fc91800013ab3b825540004e574ad6b5ad6b4ad6b5ad694a55cf7b9ee7bdcf7bdee7bdef7bdee7bdcf7bdef7c1f0841ee79cc708400a4a55294a4955495b82a115 (.node 138 0x492c0009d26a8923580056db000473a00139340015b6bfe24c100059ee65492e800129299e2c980284a3c00092f8c992670002721a58497a0008d5c26ab7b182251d7244b000015b940011978632c972404e8e6327118bd9231f6eddf76fdfbf3e6cf7efdfc15ec57b1427d0952a549952a54a972a54a952a54a972a54a951a3468f0e23a62c94294081020303c78f0e1c00054aa94a9292a5525b83a077 (.node 137 0xf246200058685ec92f0129249800ad9c2dc48bd76492c48913a8016248f001046c3b1392c00271d545244f00048d02953ba8089246022248b0009c4e5d892280027133d62489000adcc3a092187c92730202bcd8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8d84847b7c7273696061574e4f4e46463f3f3f3f3f3f3f3e3f3f3f3f3f3f3f3f3f403e3f36362d2d24251b1213090a0025252a4924a5554ab841fc1 .empty .empty) .empty) (.node 140 0x236fa302bd0000237132124b000027531142bce000236e0002343000236b0002596000273f0a7247d000234d00023d34b3755800023cf0009c68223247400624710009c471f4246e0002b8b368246c0002b81135274f9aa9aaaa9aaaaaaaaaaaaaaa9aaaaaaa9aa9aaa999a9a9897888676666665111094a524a49552a924c822151 .empty .empty))))

private def orderedLRL : Lookup ℕ := (.node 118 0x1d1e00081d80320d800072f6b020d102672ec001cba026744c00200d22480c0001cb95a280e0001cb602271d4001d0d000805ca19e3a00071ac5d2b7d0007168001bf1000adc8db9e5a000701c00753000073f411445595559566a9a6a9a6aaaaaa555552a9295494952525b791b0a orderedLRLL orderedLRLR)

private def orderedLRRL : Lookup ℕ := (.node 153 0xd627dd0395b4c0009c60032bfd0009c48000ae08344a10089941f800283d5b6eaed308b2d410bab9800ad9d248507830c9f043013dfb429c6e7b8588e001393c60a72c000824a01e9cc63755c0c07bab9000573c968d8e847b7c727372736b6b6b6c63645a52535252535252525253525353525352535248494036372d24251b1c13130a01020201020202020102020202020202004aaa4952925494a4b8423fa (.node 147 0x27954e8944ddc23ed0008f60002497a3208e00024360008fdd51251478cae7d4224f3644af7c002555b409e5030278c0309e4ea22bf7d8dd5724556ee0009e481224ef0cc9449444e5c19093ac7624ed9aa9aa9a99a99a99978778777565654545551111011011110111121111111211192494952a494a929a82226d (.node 144 0x46afa8054932e3a4950493c48409e20004f0ac02ba3003aad8015b4c234f07ab4e552911eb08c92748257d211249a4ad214d9e9e0812498a68a6ad0c95fa59e935acf49a2002781afd2620248f6c55555554555555956699a6996699a699a524a52952925292a7921f8 (.node 143 0x18253c0052491a00120f8674efeb0525d81247b22113bf094490610926790c4ef643128f90c47aa3f15f980048b600121c13e4ef249d2610629dfc0011eb939497f59d26a8004eb6c1525780047a45ada5ada5adadada5292529252929292b78a1d1 (.node 142 0x8f1400eacfb2a4c6002722ab292cc51ae640023730011b0b0c92dc00572abba4870011ea45aaf640048f200248804d3ae0015bdc2f4eba0075551755ec001d4dd81adb819a75a0027220468eec104451445144514411445154559565994a9292925294a94aa7921a9 .empty .empty) .empty) (.node 146 0x57afa9a4ea1ed5f6866960c004f1d2524e39b52770f29e2c9749c24ba6afaf93c692e937e5249b658278a4a126e14a936b644b04d2a7b052926c08b5ccda04a4dd556ec4612c0a90af69a04a74084a5a4a5edadeff294a524a549294a5a78a246 (.node 145 0x94ccaf89e1029893369b4afb07489488748938019893b0f949de87ac9364518935c05dd97c7ac932077a71b064094a47f13938294933023493a4575d5a06d49388a31d970d8c934830d5be8834931c4f8932c00092d00040004000441044115451556699a69929292a4a54955292c81221f .empty .empty) .empty)) (.node 150 0x13a57351549edd3a2bfd001d5a40056f12989e8b1f56f8bc09eb400ad9e0009ea0009c6d0015beca527a14d89eac1282430009edaee2cfb049d57c1f82414e1395800824000139780056ef08dd57ace56ed000ae985555559566a9a6a9aaeabaeaaaeabaeea5295494a949294aa8122eb (.node 149 0x6857c225cae940015d3800823f000adba04c9e813f13d380056e744e4f66000aea0003aae80082390004f3c0009e7c11122888327980c449e2000932497277588624f5e7e57c025896185313d309624f71e849e04289e6410401044115455555595658451545555494a54a5294a94a5b8122c5 (.node 148 0x15d13cea34487eb5921e8184f389e121d80057484b127a6244f2c09121e0244f64d5924f00048740013cba744a50ee121cf8e4f6200124f9a44a7a0013c7801388aee121b8004802001273800486608084a5ada5adeda29294a5292529492a80a29e .empty .empty) .empty) (.node 152 0xa482491689cc40015c1418bab8812570203c57c803cafd400412e8b42bf874259680015c045315f58002c35158adf2000b2c43756cf8972be30444fb52215cd00913e01de2bdb0eaeae02155bc04a93df02227d997988f8f867d7d74746b626259505048474848474848484847484848484848473d3e35352c2d231a1a111208000100000000010000010001000001000101000100a52494a4a9494a52b84233b (.node 151 0x10c9ef40013da800c35576e57c44609eb1f313ec451756f26a57ec465d5b07c41210a627bc2124f546b89eec0015e89ae7566046ae008fc9ed0a3ab9b1da27a30004f74000b26400272f84c2ba95844f5248480a5a4a5adafe49492a524a5292a4b80a313 .empty .empty) .empty))) (.node 159 0x489fd83309fa80015b780cca29c001d5a912cafbc7b89fc426c9fc00f55d94000a29400271dc6ccb0c064e0a640489f800009f305409f26b8671d8000af986215e600009f1c0589f2c1715d440009f207a9d5ed5554555555545555559555555595669924a524a529252952c8125dc (.node 156 0x3ac07625800003aab0010488b413f4f06ae8c0013b3800ae820013b2000eaf40015d75f6ae7c0913b3000571817a77f8705754e093f60cc4ec60013b1000575a00273300057400013f30004ec20013af24d36da6db6db6db8db71b8e004124824120804124824120854a5294a54925492a81a55e (.node 155 0x138de00050840004e80000ea7000104744a89cc00009c5000222e082057fe00056f0318ae7e0b84ec0000ae6e0004e946e84fd139c4fce3144fcaf58520ac48eaf200057fc4184fb6418ae7a0004ea9394e51946318c6317bdee7bdcf7b9ee7a92a40c8321064210832040108020004000802000400080204924929294924a4ab8aa523 (.node 154 0x27770002b820009cc2000adb897abff80027360004e58000a10c1713f210a29044a8ecc2506092c0b93f18eb27de9484fc4000a2840fabfe83b28a000186ae000afb90893ee00027220015b403589f7c3556d84387121c4891224489122448b1224489122438101bad5cb92a64c74f142a3058c0a1028408142050a142840a142850a142840a140820408000552924929254a495b83a4b8 .empty .empty) .empty) (.node 158 0x26caf70c9412f05a27c60244f8a22c9f10353b3004a2bd2102aec83349eb84a93e14d64e6b1d0586c00139640015da029581b0004f485795e580013b28002bb10009cd0000ae58969420891279a000576600271c8515451445154515565996699aaa9a6a8949294954a52a494b8125b5 (.node 157 0x824da195b4e001391800271e0c15818000eac00015b50cc2ba80002bb0000575e002094c1193c800027860004ef800271c22715f281227ef03c4fdc1d15d005c1452023757d0c4580559c9fb40013b45daedb5daedb5daedb4b412482412082412080412082412089494949492925292b81a588 .empty .empty) .empty)) (.node 162 0x15b6200139a5823b318a557aa4a8eaf800209514095fc8d02c3b5c8599ea955d5147165ba2bada80465874044a0100041338542814000582408dd9f4006c8181428030405005884a2ac11abfde8128a66f338f01d8b0e4555565996599a6a9a6a9aaaaaaaabaeea54a4a9494a5254ab812652 (.node 161 0x9b4a0041193ff0007664278593a14dd61400412a87428001264ff6000a2a8d32ba989228a8cc0ecf43e0b0448593fe0a227fa084eb10f88b2508dbac3000adb23144ff228c9fe0c493fb80029094aeecc4000afe810401144514455555554559565955555495292a524a94925b81262c (.node 160 0xd013f900027f40004f94000b2d8bb278082d2c9a382508c08a0a6c0013dc28f2cfc024eb080020938e827800004e50000eb07a095e64003aba00056e843258020be0a680016020002bb2e0704980c8afc1555451555555559555545595555555552495252924a92525b812604 .empty .empty) .empty) (.node 164 0x62c5816221da1023414eb35280f6a10538528a078f1abad06628af66986ac220b0f04414074c1769315859449f1da4409965033376800015cc8ccca0344394060002c08488ed1cc88b278a53b40ac9825f664502c7f0a018114451545555555566a9aaa9aaeebbee5294a52554a4aa52b81269f (.node 163 0x516098409140a8122c07adeecfc64e09810f1405a1e280a43c4ffae14b00c183b3f8008257492500a0036410001403a3327f34e8597d83139b017965d8a628494ca508e8b209591c94570e69c794e458909c939a8555555955555559565956699659966a9a529252949524a54b812679 .empty .empty) .empty))))

private def orderedLRRR : Lookup ℕ := (.node 177 0x2a95e9c2aa0b581a160ec32cbf6c2a95e8c4a95eac11cc26c4315e98091630c4a964b44aa0b14fb2bb324e1601489160104295dfc53163d091a0c080020c4c0015f5009cc264cd95ee8bdabb3411960e4cdab814e2160cc1044114455545555555455556699a6994a52a4a524a55292b8929a5 (.node 171 0x209dc69d91a05209d01fd91900209b40783011896308e0830000160bc00825904d5edc06ae78d2560b022ae68305607400d9180015ec00057b60015ec422add1135607000adcf2f15ed06657ae001607944ae66deeeefeeeefeefeee9a9782323101111112112121121121111211211111111111a9494a954a494925a8228a7 (.node 168 0x35ad90d0008245000823b001046c02a82a729c8361000d90604482a6001046a7e857490225748000829e04657fe000d9050265747044adba0265742044579c00082ff16e57ac044826b02257388ea82a50225710000570f949494949394939393939493948f8586857d7e74756c6263595a515051515051505151505151515150515151483f3f36362d2e24251c12130900010001010001002952529294a55252b8c278f (.node 167 0x2b8718b054809ab86aab5b66002b85800ae18c0c17ec46af3644c13512eadf81194261bf05462a140e0b2582a3b3b440b35b8a4894109885096a49464de0aeaa5114646ed390051161e9445090a4941450a146851a3468d0a3468c87efdb365ab92253848989000400002000800004001020008002040010200080020408102040810204081020408054a5524a5292a524a83a717 (.node 166 0x230aeb6000a2c89cce3e1ba2c13bc0504446609b00914101b9570a37251626e5da582e1605149281835250100015c1921145800076874fe581c520a0f8004134a32281b000521444dda500016068ab281906b5b88c00a07c555555996699a6996699a699a699a6aaa52a529252929295b8126ef .empty .empty) .empty) (.node 170 0x16004015b9200d911ca2bd78695eb4015b9c0058000056df8015c5cf608e800579d002b8d8015c68015b6a0057166a6c8b8015c60edb242005719142b88803644000ae2800adc7002b7ed52b7201040104010401144104011555554559949494952495524aa8892880 (.node 169 0x57070015b8c0015bcc5e6c8780056e91795c02003641c0056df089046b0155b56002b6841356de80056d5000b0bc0920ab81e6c8704a82c100106c8002b6ec25415409082ad6315c00002098c004138f88adbc001049ef842108c210846108c210846108c230846108c2308452a08020084010842008401080200840108421a9494a4a52949295a8aa84a .empty .empty) .empty)) (.node 174 0x1649800823b91e57740c8aed200163248f41b312e83c9000af7cbac11b5082be414458650415ba691ab99c00415b80082a9935078a7d2b74011414f9070476048ae9a002b7485f2bb424e586400104e40a4a5ada4808084a2a4a52924929294aa88a930 (.node 173 0xae96002ba500106ce002be900106ca0082670c4aee2004217238b04e248240000aece006ce5800aec2006c97800aebe342c430010606006c96800aec0e16c9584caede004214a30b04c00823f000aeaf942bb74964b244d3608241248249249249449289451492492492692495294a5294aa529989a904 (.node 172 0x4bf4c1115d580015d0c001631c00209cc003648d0115d780015ce40015c56c21618c15a09d8004bf44a915d740015b7c00209d407960944f36488461608827160d834411d43f9607c3fb646c34161891ca0c46bbeebbeefbeebbeefbeefbc4115451545252925292925494b8928dc .empty .empty) .empty) (.node 176 0x14720b3031cbf9c0020ac84620f282a56ce40020ac659a0abd762b80c0915df80020b5409160c8002b8100915df40015e880015dec0020b2cb5160c47a4bf480015d480015e857b2d5b01e15dcc429624003abb2c4295dc855955595559565996595659965996599a929294a494a4a4ab89297e (.node 175 0x15d90048aef8000aef4590b1166cd5cf6000aef24315cf418caef0044aeea000b118002b670000aeb8000af402825fca000aee0280aed6000b2580f10584000aed52acaf2e08e0902000aecc08cb1140260910000ae985a4a5a4a5ededfff524a524a54949525b88a957 .empty .empty) .empty))) (.node 183 0x58d635afdc18e95258c40011bda1e560b844574201258410cb5c6e0cd6244002c3086582d9110b0481e1608c0058c203058a5024c54812e0b602ad74b120582d262b034001633045314480082c74e5b39e6d561a8004455555595659555956599659565992aa52949294a494ab812a8a (.node 180 0x5c82bd9a95f8ee783931955f7cc957e20ee0e1066581119a11846657c1265603c0d57dd0015f7b9183316a95f706e8a071715f6472846046d5f158caf3004961a41259690020ae9b9586869d601c28da2f001617c104451445595555566a9aaaaaaeaaaaa4a92a92554a52925a812a18 (.node 179 0x260b2d00020c501b41c1150581000209165415f5400579606858298c55c17342b80aab415c800ae0a00106fe13364b800415c6f282b0000af7e0320cbe2d2be10008316814af80c0a10bc132bdc0aa57d85d5b2581a15f4c0040115455545144515451445599a6aa2954a4929492aa95a8929f2 (.node 178 0x1120b6cbaac14037d925000af4804d60180045028a757ce23107da04d60389ec22dd3857cb046af920015eee842be6a5883173c8af940021234002bdce8357fc024af6a351649c002cb104d82b3001b2481955e940040104010445554515566996595659929494aa49552494ab8129cc .empty .empty) .empty) (.node 182 0x162925fa0f18099623400166280020b10002b9f54996064361621d25b673423161bca8963e52820c6d5220e155d1604c3196054002be4165960c25b3659c0015f3d104133c28a0b5c12ab8cd0920e0c49c165812a0b0c002b9a41154555555996699a699a6a9aaaaaaea54a52a529294a529b892a63 (.node 181 0x6b2b0122b961d094c18a806587200d06767255f306cc19c80057c32f75d04091602c12571920c586d000b080c8a0aec02ac0971a58080730668019618003456680057d600f14374fd5f1018450c81357e00015c1e00161b0003143004020824945148a49149249249249149269a6db6db6db8db4aaa94a524aaa529b81aa3d .empty .empty) .empty)) (.node 186 0x71a0c8400163613360c800015f8422a0e30319610824e0c30bed625e06961fc0020b4424d61e004961f804a187410d627c08965381ce0c2c25961dc03d61f404a0c48d896318001a9590c20c2801561d818d61d59660c2455996699a6a9a699a6a9a699a6a9a699aa52949294929492c812aff (.node 185 0xf964a80016280d2a0c2003960e00b2e55228160de699634429963811e20b40dd963345520f3c2996278122bba4051626c00199bbb4a0b3c051625a4b161f07da10ac1916254e29b8f9ac20c7c06160f05b41360a69605051545154515451556599659565996599949494954a494a4ab892ad8 (.node 184 0x8f6bb996a2c1d005ae147ab5c194060c1d07d7072bc8389105b3be0160b3807c16304258733c7059a04d62519dac62bcc82bc024b0150ca0bf885ac4d1e4ae0d81cb0dc001632007c18f3ee57d7020b0d63696ad81144104010441040104410445555659552494a494a4aa549b812ab1 .empty .empty) .empty) (.node 187 0x1b820dac178b1a17f683290092c5500020c9c114b15061658a13f94192853162003dd5d0a3ea584600057751e596110d055cf88ce584334d823f88120c347d15c50644838d3d86cb401220b680c5063899883621a12c1e85c9636c104011545554555555956599669966994954a4a5294a5252c892b26 .empty .empty))))

private def orderedLRR : Lookup ℕ := (.node 165 0x4c2b6d15214089ee2cc10009e04000b2e05194251ea28444f2ed30260b2fc09bb4100082680009dde50a09613a27368007587918af34001d5f8002b7938e2c0c59b5b54640b02400413101328104605034726b6a423140ba4d369a6db6da6d36db6db6db71b8e391c8e392492400020852a495254a92a52ab81a6c7 orderedLRRL orderedLRRR)

private def orderedLR : Lookup ℕ := (.node 141 0xcd1d383346e800120a9ce4ef08f924911c9dd82292489974eec00124a41149a00013aca7cadc60491c980047120011bbc1949640013ac00057ac0011ba82246e00011b921c48fc1293ab87a495c485adefffefffefe495294a524a524a4b78a182 orderedLRL orderedLRR)

private def orderedL : Lookup ℕ := (.node 94 0x1bbf22e8e7c001bab0326f4001a00635b708c279fff16b6204001895af0703004d85f3076f1004d8c314361dcc91c0200061784c9c1d0006158bf9bc50f363081158850006f1844daf03146ef82498847866888515451556599a6a9a6aabaeebaeefbee94954a94954a4a92c711556 orderedLL orderedLR)

private def orderedRLLL : Lookup ℕ := (.node 200 0x14f768c8001da70d920e040013d000020dec2a53cf01c211946213c821ca7740c3164dc7d6b8a8bed66550d6be44bed64d015d65c95060dd80d564ecec60fbaa653c8904d7a8e2cddac65517a82a61daa805618881dd3cccd86187c00401154555555956599659966aaaaea2954a5294a4a5529c812dc6 (.node 194 0x4f060009de20013a05683145000757f61ab2107da0de80027418004e7d1009d000030e1e9aac98aded9e10009ce6001391eb1ac81800756b44ab1fc3420f8c0a273c800ea6623cb1ea04b0e08d9c1c7f0b4f1aabbabbabaababbababbbbbbbabbabbba9aaaaaaa9aaaaaaa9aaa97777666111009252a494a4a4a525b822cd0 (.node 191 0x1396c0009c7a0004e2900061ac009365c40009e060009c493752c71800272083a8b1f74829c8152d6cb5b8ea721905e0914a0c58d919b2ca020c412243ccb27a1e6aef00f32c53ab3ab86019d5c2f03276a25366cb50001da2d6490790f841f083e0f7c1ef83e0f7c1f0739ad6358c6b1ac6a10800000004000802000400080000040108020924a554aa54a4952c8aac3e (.node 190 0x138f407a0dbea4570b0007557000ea726020dd433c21c55683d01e9071d24f65a639ece7005836e02d06da2feba1803419fbaaae8e0fb067a002ba304f41ec9bdae9807906660a20cc87f41b18004e702e3078e0013993cf7df3df7cf7cf7df3df7bf38e39c30c68a288208186184104082080000000010010410410420420810810420420820829292492525555255b832bda (.node 189 0x37958eeb42ed120f9633c15ad5c0fd5930214b19c1cd63ac40ac4e92fae15139065404d6270d541b60465929132b1b86d20cf11c2c9e0888328024b1262a96adc12421a80658ea00d087e739636879c21ec183060c185060c183060b972e58b062a54294281098306481022204080000000020000000040010204080020400102000800204081040410129249249295492aab83ab73 .empty .empty) .empty) (.node 193 0x3bd6cb9040939dc2049cec102c35917e2ca93c51da54000eaea001117800841bc04b1639486d06ee6ba59912ea42478ad163c1408b1f02d683350ec2c726cf93c400009ce80004e6e0007530035163885755d940244e7fcccccdcccccccccccccccbbaa888311111111211112112111111111101111111129252525294924a5c8a2c9c (.node 192 0x9cfc0004e6f0004e41a20163bcd355c520004e7c000273c04faba6c0009cea0009c7b04b2ca20002b8780009ce47a8aeeb000272d000271c4accb31a0f2ae8f000273d000139440009ccb23f11770002c53095c1341555451555599659565996599a699669924952a494a4a9252c892c74 .empty .empty) .empty)) (.node 197 0x12f164d837f678c88564c8995641437d65615060ce94b6b87c04d3c9c0013ca80320f5027d3c9843599c8001da306d60f4c0d13c90eea0e740013c5c001da0c83563b0001d9976ed6ae80013c580893c60365d64804d7a78001d64011545154555565996699a6aaaaa9a6aa5494a54a52952495c812d53 (.node 196 0x6c8599416a577a00013c3c0009e1c00075932182cb20001d6452e25fb80004f13000278500913c34048b2a6062758e4bc5779d6913c301bc9e120004f080072c9580e1d634644b2041f84f140fc278907e13c1400139080a4adedadedada482a4a949294929249c88ad2d (.node 195 0x8b96412014ed14000758a0003ac4879c1364000eac252c838a22641c000013a080009e5c022837113a41cb0ec166306c508b810058f10272c868ec20dc012cb1feb9c837900027820a593bc1774b1cc000769b11e6cb9b6db8db6db6db6db6db649440040208041208041208041208292525294a525252c89ad02 .empty .empty) .empty) (.node 199 0x2a53cdc199dad8cf963da35ddc9158d637446618780013c8c08d3cee10ddabd1396678131dab09cd64ce94d3cd543e0cf82a13cca339daa4a156504111da9d03a0f440013ce9e260f5421d3ce00493cc52ed65b025dda996ae10e410445555555565956699aaaabbeebbee4aa5254952a55252c812da0 (.node 198 0x28853c844853c744853cc1aa9651c485da9408e0fce13d3c786413c6423ebbd408d3c7c6427228299643a261da48001da3401abd28001da5c172bcbc001d63d56a0fcb7653c540013c2d4960f2c5bd3c700030e289d9635c514411445144514451445595659565999252929292a9494ac812d7a .empty .empty) .empty))) (.node 206 0x3bf13e2089abd340493dc095d99cc95ddb20131653d39365ecb913da091d3d508d96574b91dca8cf60e5c29d3ec829eb9c0d453cfcd453cf8f667234d0964040fddb7ad39de3a426b8ac051de2cf0f65d004ddb1c08eb88808d3db455956595659565996699659966a9aaaaa949494a524a54a5c812eae (.node 203 0xeaa0e7cc353ec004ab9bcaf13d24af13cd0046723018566aa6c9da7e28ab9b8001daac6360e80ab6722c0860e78d620f480d13d2e286125c8793cace9963b64e5db0d585639cd556384e456658e4564240a56740e460e2c114451441144515451545555659555555292529494a54925c812e3a (.node 202 0xd296ae553e9e9ca5776c00032caa0019dca4abcb2a00ba77272b12c9f27e618800269e8e0a7862700027a407b18a9c0b6ed7457b59a50f641ca80013d180449e8aa3c76b4054acd08151dac8b455c330274f4c02aa7a205b53d0955545599aaaaaaeabaeefbeefffffffe24aaa5294a92a524d812e12 (.node 201 0x46b356265dac07f2cb192f4f281129e82001dae497af5212f76a19e2b340c961108dda796a0884932f69e5893566a0003b5052a8398458a0288b2be4854a79ed40af310469e5289e721412d732a90769d6e35c583f9da7855545144555565996699aaeabaeaaaaaa492a54a52a94925b812dec .empty .empty) .empty) (.node 205 0xf3a18a287d3cda839de219257a84feddacd04d640007ebb7c5616514a6964d40498a2ceaa0e50e62b8800493db03593da89053d9d3b163dc1a9db180dabb7aa3d3d940593da4cb2b8841113d98c4d6430001db1400365d4004011441144114451441144515555952952525292529529c812e88 (.node 204 0x2193d905353d8c25d3d8a09966b025ddb10002b8d04b53d80436be5404d3d4cdd1dafc04d7ad0001daec001665cb76bb702993d544713d40001daf441d7ac870ddaf0bd6bbe893d3d4893d3d440cd3d3c21966bc93ddaa01040004010441154559555996699659949294a54a92a524ac812e61 .empty .empty) .empty)) (.node 209 0x491b6a4c995086c088ae914f741f78a5abe6811107f8fb684c9300576b17d20f7c002606a01e849a02557e3809a0fa20aab6846f483e48bf424c04a367a4889092042cda333cf41f3b64c1664fd907bc0a8d98660384291012b8d8114451545554555555956699a6a9a6a95294a4a529529494c892f23 (.node 208 0x1aa2bf0a4e365f8046b8d529eba4004a0f7408ab9e404a0fece820f9804ab8b404a0e8c04a0f70e9f663c04a0fe1b9a10b113eb88c0460e844ee0f6c392b9cca2a0fdc6da0e8802abb551fe0e642920f6805ebb4c09d3e4055545555559555555595555555996599a4a5292529252a4ac812efc (.node 207 0x1d6bb481113e380cd65281d5db90cdb65f41d53de00cd3e2d786bb242553e280cd9a58161db8c0db65f02993ddc0493dd80013dc92e56522d11db8813f66142993dd07013dbf15d3dc4c156524705db86327678895d3db8555555956699a6a9a699a6a9a699a6a9a529529492949294c812ed5 .empty .empty) .empty) (.node 211 0xa6420220641368000ee5a150da4d3e83bc7a8ac14d0000ee563e284030004e4c0d5b65fc00139280009c9a1106cc4011a723c0c15d0e12ad9871a73b739899db24000f0a0014aed40003b5f018a10dd4455d0649676b5dc74e48037a1284515455555599a6aaaaaaaaaabaeabaee94a52a952525494ac892f70 (.node 210 0x2723804907f4024862a01258c302220ff4001080a0eeae7208641f4809218a4429630a67c842d78c4ade88fab9c426107f20cc86217046e7596421008f1507e005ec1241b041f295d2100648e0a644a0849901157cd83b2111c51441144514411445144114455556599925292529252a54ac892f4a .empty .empty) .empty))))

private def orderedRLLR : Lookup ℕ := (.node 224 0x2f78c42601dc8804c1e0442bc4cee42601dc781302beb84a81ddd00cc4e1fc4a81dd780881e0340cc56e9d9c81dd74244211ac6f42786c6b42782c31c2f50046c30e7c6f427824b282bce67943834c04c1dc6404c1e028880392ec04c1dc3c63036a545554555566996699a699a69966996699a4a5525292925252ca1316b (.node 218 0x7827704a8ee8e14582728464ee8a1083bf10975b4621083be681c9872a0114221808609c81e542518895b57614a4225894a0b68252422081d5b3c02528429c07d3c1481d5cab800187282f64f03852a09c60534f0300013c04084ada5adedefefe294a92529494a4a4d88b082 (.node 215 0x1a2bcde43d5ea837ed99111c574b83b2bb74019631e0aa77d80b758c38531df30001b4a014c770308643198091dc082dd5f8614e77cb01b98578539dc0429d0c640aa7700055579b0539df2850a0a9014e76fb0696d4a0001dc40515451445595659555956595559565999492a9492949294ac89300c (.node 214 0x95298568531dbe8298efde2b95b430a63b7cb09367ad2dcedfe0ea77c71f057a70099debd1f25fba90e76fca02574ca989dd08c34ef88112d9f50223bd72dfc13b0294ee58170d9d604b6cea85327264f855dfaa06c3880204e4b871aba345554555555996699a6aaaaeaaaeabaeaa4a52a5295292949c892fe5 (.node 213 0x91dbe09d2bcb4429deb413c136c539dbdc53a1100221dbd8329dbc7f0a124443a725408a10f854218ac15b664c54211487ca112850ac6384ca10180041344099dbd4df9deb0a62bbc4df9dea4b136730a61dbc15555559555545554515455956599a6a9252924a494a94a94b892fbe .empty .empty) .empty) (.node 217 0xf9304a400187267169e010df6cfbf8f278302c9b52e0249e0001257ac80030e490813bfc294da396854eff819277f50415eb0000c3964b74efe056abd5c0013bf00009dd900075338a52776225d5dc2000c3a50448277a6030e8055545599669966996699659555545599a4aa5252524924aac89305a (.node 216 0x4d4bf9802b0e441030e3043367b011a775811a7754a62775ca6368c00a2728411abb5c0db6760002728c0030e2cd32bcb84bb0e2408a72800eb664b17a775043a727c00272883eb675c442727808aba6beaabce837413b41144114411545154559555955599659952525494a9292a4ab893033 .empty .empty) .empty)) (.node 221 0x2e3bef02560a7946b4f0d004a0b301264f0b0215d4d20114f091d715dc025f3b8481660aa61fc3b8316c908be1174f08008508ae063981f8000ee0a15a5e9e018cefae0129bdb86acee0865f422b008210ba5184233016508aa485a485adadefefe495249529294a4a4d88b0f8 (.node 220 0x884ded4900211219702115386c1dd800021e88c5241df5829030e78e2c2112425c421700481dd7c0483a28c5241df5406c4de8d0781dd72450228200cc1dd6c1d436afc5241df6c01c415492cc1dd640b8415414801dd584c04de840001dd285241dfcc55545154514451545554515455556699a4949294a494a552ca130d0 (.node 219 0x5230e76aa108a652730360453bf2812d6e74048efa8146ea680144226822414cc08cee96046da570233be88dec152408cee92078844c09462a204a4165c25187502375b9c00561ce010b0e6c0cdb3d439a77481cd6d288099df3810401044104010441144559565955555494a494a52a94925c8930a9 .empty .empty) .empty) (.node 223 0x9001dc601584e1f49001dc541581dfd441056e989001dc2e620218d45802e5cad9c2119c0182be4d600228293602bbfcde8211746ac367b48bc1de300028b0aa0581dc5c00024754c4827850220218ec220422d804c1dc74001b20702981dfa404c000012c81dc3055955595559566a9aaaaaaeaaaeabaeea9292954a529294aca13144 (.node 222 0xcb02126c7d8430e81941dc684e8305582941df8004c000015141dc5844c416dc0001dc500ac4e1adac41dc4c2941dfd007bd08fc0301dc38a40218b00cc1dc3408c416a80cc1dc2a99c211a80902784c0cc211780cc4c1002501dfa000061a7c01c1df7c0cc4e1a4115455555599a699a699aaaaaaaaaaea54a52a9292a52529ca1311e .empty .empty) .empty))) (.node 230 0x39ded82380000331ded4099e2dcc1abec57e9def407dc3c4339ddc01236aa4449ded0099e2d0035c3b1359dee807b0d3c469deac6e36a78949e0382b1de1c0330d28209dfc42530c74941ddc4c4b6a9cd59decc17440974e1dfc010441044555555556699a699aaeabaee4a4aa5255292a94ab893256 (.node 227 0xbf15eaa088efd608abf08cc8eec99ad5e7624d01d0028eeb424cf0b21cc000022ceeabb810c9e45cef6045c0000048efd404abe564a0ef552e11be06aceeca1a00000460efc21cebe546eceec6885094ef613c48084a48480848084a294a49492949294ab88b1e3 (.node 226 0x49db53a1473c4020b82b649d874c0213c2acd95e70024eea4024f0b002509880253c22025094813bc97c582ee400c2f0a80f5097e4613c1002309444cfb474817093a2930938815092555963d081708d11ad0c6cfffedadadadadafea5249292929292a4c80b1bb (.node 225 0x108000004003baa00007832001b20712c01dd4c16899e1822077510000eea1ce41e04c9a800005450772106c2fbe36ac1dd3c0503ba638a0785300e2be420281dd18170af90336077280860ee460481e04809099dd0430771f15010c8afefffefffefffefea4a524a524a524a4ba0b193 .empty .empty) .empty) (.node 229 0x55346f8800278ba87909581f2000006c3bc2127ba29c6acefe4022c3b047e42569edb73b4d113c54000c3af5f3577417130ea808d3c3e35910220143bb70032bea4018eede00cafa67753bb6b7babe90dd0eed411ac3183f73bb386a9de0c11441144514411445554555566aaaaea52529252a4a55529c893230 (.node 228 0x3dd67874db509962c19e1c008c2558d4a18f8939b9d817284b64cac25a807ed600939094a023863d804bbc685d5e1b964d1c169319e2554f431e04ec000001aef047157781681dab700f1ddf805a00000087769199431a014ddd98004410401044514410441044115565952a494a924a4a5549d81320a .empty .empty) .empty)) (.node 233 0xe757a0db6ac87807d7a250aac85a28577da4057790033c1080357a106f3c0f56ad7a00393c0780ddb2503b3bbd82572f38073be90b640758030000053bbe98a7000002c3be0896c3408245b24009bc2a8035f660163be480edeb43363be000412492492482494514926924d26924d36da6d36da6db8e35524aaa9495494aac81b2c9 (.node 232 0x6fa1940265d40054777c37cf06a0480000df3bbc1ee8649ebaef90846f590093c158120000cdaef70136383c3ebbdf81ce4dc5ccf050168000336bbbd348da3bfc73c68003152407db1b2d7c3a70473c4c4a4a484a484a485a4a4a494a494a4952b80b2a4 (.node 231 0xaff26c8101dedc1a56c687ed77720075ac141b1dde440d72ea40b7768008c3240232d5bc2d8eeee0009e27165450e0d6278780230c8e011864608347070f9ac6445371be4012e0e72304320026a18fc044ef7c140b1e99aebc0806d3835411445599a699a6aaaaa9aaeabaeaaaea52aa929524a94929d81327c .empty .empty) .empty) (.node 234 0x9202caf00996555299b3b27f7053da932f5a9efc1682b70b28c1f8afb30232ca8808abd140d55e8627cdcf64a357af28babd3c5b5b9ea00aaefe023577e1f23690ff38b3451b459650995ac180a1652c7e1b479758590a00657ab4d61663c51441155559555555599659966a9aaaa925529252a4a54a5c8932ef .empty .empty))))

private def orderedRLL : Lookup ℕ := (.node 212 0x22c1388ac1dbc9659de9897abb9d119de4489b6640f81dbbcd9a18c42a9dbb853abe7d741de400e415194b1dbb696b6625bf9dbb02a9dbac001dfb1ccb67cd9f1db983621146a29dba00cc14d41a1db942aa101e02272585555659965956599669965996599a6a9a54a494a524a4a94b892f97 orderedRLLL orderedRLLR)

private def orderedRLRL : Lookup ℕ := (.node 247 0x824ffa0094316c0424ff8009142300429ea100919a9374250f0010c316812250e30089420403ceaa602099a819b04fec01113f84044508000927a80024b58e0dd27c900250c580dd27c0c0eaeaa508b27a7c3eab58408313fd855955554559555545144104011441040a924a92492495249d8934ef (.node 241 0x14d63380d74fcaa6aa823028ebee822ea05e000c5850942cd1876b693c2f2b3681da59c60115b1b851d66b814d5f4a19f59902ebcf3601c679ac07772f8250c5800534f321dfac6880273cd42e7c59e0535ac68b6315fd55545595659966a9a6a9a6a9a69966a924a94a5494949254d813402 (.node 238 0xd1b4881475f28109633222bb9ee0009f98ab972b102ea05c3593c7210abd800249f92000a05a0c96b19158a03a4873c67048bd7e0c89f6d27aa0544815f89284a0385b13c60a49b4b13b29f900669f72a295ec648084800480048484929492549254949c80b38e (.node 237 0x4ec9406c6d29e3103517b4932e4fc61ef416b00864fb7536941e07ba9e29524999d16d0501ac3d940a0159053f00994064042c3b1050b68f52444fc4336b67d12024fb80442bd880445016196a78e004459701e6414f83c29e2f237b0ec810400044104000001040115455555595492a49254954a529d893366 (.node 236 0x2d2d6291c30ea544678a024ec64abd53ed68b13ed2add3d287be7a6029565bc0897af808ac66014d65c418d657c1d2bd800457af1fc97b40237693aee97adddf1659c1c7753eb15656b5a17ad96bec64021966f1669965955555555555545155555555555249252524952525c81333e .empty .empty) .empty) (.node 240 0x53279991e8af9d240430f00869e65021b165014ab5711bdb15f814a9e6200bc16d81c29e630222798414aafbc206315f414a9e60036ae5d89449f00052c16b49449efc008baa8c14a9e9c0162bee25c2c57c0003aa88260da46249baa70515555996599659965956699659966a9952a4a4a49524a54d8933db (.node 239 0x22c54d0203691416d085405b278f4a3ec57b2d6abe9c026c54c009a78ec11905472ac2797026d05a1194a78f023aafb2009b15280269e3a009ac66ea92c5762dcabea0b6ac54b233ad5c00eac3b304a278c8024b19a1fd422dc24aaf9e0725c48c5144515555556699a69966aabaeaaaea9295255292554929d8933b4 .empty .empty) .empty)) (.node 244 0x9c21c012141b0124c1041214154083162453167007eb167007c217cf73166664df7cc02b162051b161c034215424141a44ac16d4001419b6e4c0dc399414986b162807166e40337425471670cfd373e0571670433966e0843691c555555556699a699aaeabaeebbfffffea5255292a94a5524b893477 (.node 243 0x1f4628ca4ee7fd253f814b72ff49505052cf3ad257b04249fbc42506e42db25d25413d4b3ce9495ec621a7ee90d41914d6b0b49504e534f38527696a929fb9494fda5357ded2541354d3cf4defedafedafefefe94a492a492a4a4a4980b451 (.node 242 0x1492f6a8a493f60246187a2924fcb149283d05327a78524cd34292504c10928258584217804ca06393d11b60402cda948b73b808c9f9a21050480a657d8011940c004d3cde33459b70374f420534168c1913cdc0f8afbb08662c304aa79b451555554514455555595669966aaaaea952492a529525529c893429 .empty .empty) .empty) (.node 246 0x4d862884189fbe062283fb5c5d560db22cdf043210ccb472ce90a38b3482df2ce109655f8a052334e0299ba0005f28a112d400000a6283005198b2415b8681344ca0be0a7283b804800000a6282b85198b2005cbf02d544a0fa5a5ada484a4a4a4a525292494a4a4a4ad88b4c7 (.node 245 0x2450735ba00000531416051d8b3402f0c500fc282e011141c11d6bf0a14c505a14762c8cde9a96c000a1bc14d0c4ecd1286e053141f851dd54814c669b18d8460009941b404e6092026505601362c78f8b6a7c090a2804a4a4a485a484a4a4a4a4a4952494a4ac88b49f .empty .empty) .empty))) (.node 253 0x425278000050aa010a7a745305ec914413fc41a651a4161142540b49e8e0ee80001e2c4fe80219404c20ebd4101994244c849e8a0219675c02400000431403c024501200f14526ef2abe007e96758032000009313fd5559555545144114411445154514451542924925252949294d8935dd (.node 250 0x993fac09dcc4817145142627a32a23a32cdc9401021dfae41913fa8195cb9411141ac6ba7ca0001672438cd0740014028491400849143944927c14989a9722f0000088941d87880000091418c103166c11cc12c1193f9c104410445555559565955554555555554a4aa5294924a525b893567 (.node 249 0x8c9fccaf2e5c008ca0c404d3d025a0b3aa7993d123b6fc0e7993d100897de840d8b260493cfe46260946509fc86509fc46515f8c3c0a0c26513cfc000bd84db5c336db4b3910117da0db4b37edb55f5e8fdb4b200005adadada5ada2525529292925292b88b540 (.node 248 0x913fc8024000055013ff80005093331a7b18b8333c400013fc0a36000059a93ffc000509225527b130e65ec802093fb8000500000014239c529ec05d297b6802450e005257e380244ffd00f943900769f040a297b59a6a9a699a6a9a6996595555455955554949294924924a924d893517 .empty .empty) .empty) (.node 252 0x1262807093142504993d904c2b59ed6628aa018373e41e4a2900380000012283a01031692d38c554834dd5002428048325cc5c090a0d41549f600242cea02100000b293cf23c8c5a34107ddf0cb316748dd3cf000cdcef3ae28a2220b6af051441155559555555595659966a9a6aa92552925294a5495c8935b5 (.node 251 0x422804008a93b8182282c93b53cec0002ce691e56b282882ce98ffcb3983ff2ce50ffd5f723ff2f6e014c000002f280281d17df00002870dd593d0404b0000014c9fd2000280611d40000000283a80013d06016bf5d8000a0304a5ada484a4a4a4a4a5292494a4a4a4ad88b58f .empty .empty) .empty)) (.node 256 0x54e50b234b4f45a9197b28018c57600cb598ccd315c0a02d658cc0c55275eb1a31899a0f0091415058ca094bccba8304a285c9e127b140dc00000a45043be258c9811143dc108a16c0c69e8003abf6784214108108a08a480afefefefffefe492aa4a4a4a524a4c88b654 (.node 255 0x4d8000024ca1661253d280ca229c498a082035d46e048a1e8498a1e44993d2610dd4666a09ff86a000006e0a0226e0a1686e13d8e2f308e8918a162918a34c43afd9a048a1600818b5b3e2208608c9ff608ca080fefffefffefefefea4a524a524a4a4a4b88b62c (.node 254 0x46b977011942bc000eaac01197b0c4cf08c102627a487c0c5a70523ef40450c5a5164a79dc1eae8cf60293fcc0a2503e279ae56442a50ac1c9316a240e5eb90fb3740414a5ea564718aac550b65224898a34922b189124421c4042503c052140b055555595669966996699a6a9aaeaaaeaa52952525294a929d893604 .empty .empty) .empty) (.node 258 0xc696d8144a1861853da3139c1ac144a12010600260b4a2100e4a1802493da04d0becc284a0f8684a2ac494a1904953d9e6dcbdba6dc0000148a0d006a94106dca1ea6dd3e02a20bdbe9e0a20c0761a2c088a208fefffeda4808480aa4a524924929492ab88b6a4 (.node 257 0x49250bc2494f6a07ed281016ca17c024dd5af8e287c009142ec07d8b5e5af0d04043282f0a1b75648a4a00e04450ba0124f670092c69430dbaa227a9f6435b5cc015d316b80493d94040b1a409295bd0629411008d753c484a484a48084808494a494a49294929c88b67c .empty .empty) .empty))))

private def orderedRLRR : Lookup ℕ := (.node 271 0x3d284cc01a434880264f978041423c372e19e0f6941ec41c682a0a51e1040e153520f693e143da4fab0f693ea410c63b60a51e126c225ae906bb75c043c4fa80a55d51c3da4fa2a4e99a7429478870b3c34803b85017052e175c0464fa102913e8c1044115455555554555565996699aaea4a54a524a54a52a9d8938a0 (.node 265 0x14a278820166170d4a278735181e0ec8d55f8f0521e08d190dabdd991e1d81eb08c34c09e1c400e783a0444346401c78396f926694022dd0b0111e2f4024dabe0111e0e049d85c10519df74b66dd028d4b17680f8dab5231baab4024c5b10ad36a805595559566a9a6a9aaeabaeebaeabaeaa9295494a94a4949d8937b6 (.node 262 0x14a5ade01993e00046dab184993e3c1b068030119ddf409a62be22614488096dd52188143e404450c40004e20005c62bc037d5b8504e77c355ab6a59426782e0884346156a777353122825e4a4f7e7df93dcc87850bd88c445e5555455555555659565996699a699659524a525494a529249d893740 (.node 261 0x996b6002c5af303ac22e40665ada936247680c862b52c3c15440c85ad700916b5405c5ad44c8a476413a62b402a374301105ac503b16b11c745ac7748966f402668023f4212dc816daa8ac796bc8430dd1300916b19e4e5abd97399ff8104451545554515455545144515565954a94a494a4929549d893719 (.node 260 0x940a13061365ac31763867404659c7011a13385d862bd0064d0a000059a994e16b0408a59d107fcd09c08a59b394a9aa2005e84b06b496af008add64022966690d684c500998acc802dd0a0001666400062c50c1c21cc94062c2140cc26810401044114411545554555555956699494a5254a4a52952d8936f2 .empty .empty) .empty) (.node 264 0xa4383d002478ba013538cc0247831009316c002484bb23f4219c12878b911c3a96c0d0783026fb169802084ba6c72288e07c84cf07e212e401ae608094a12e010a8a1ddaa13e34232e60570613e600246c4a3f99df09559565955595659555545154514451542949294924949294d89378f (.node 263 0x7556eb77993e11de64f8775893e541ae6a8d56b9df9c14adaab72093e783ed115100913e19f0e4f9c04a1a09923a77861f1c341603e4f8380f93e040a44f949c51b9e935e778500cb6ad1bc44f9273f93e9805d56e200913e45f526e440171e0bc5554515455996599669965996699aaaaa494aa4a524a52a5d893767 .empty .empty) .empty)) (.node 268 0x20144e066250d21b8b17904d863b211cc0074026515d04c800007a450cd201b178c072dd172c41457014f85d51eb14564155824823a9443892ac60c011b937747e50f6048c45bc026512c28a94328188eaae24a9a97400cdd6e0ac944d851441044114411555595559565955599924a52552929492ad89382b (.node 267 0x38b75b409144ac091431c09317884f392fd2394388d4b745011944a811943180831786da199d6da319d43b42351e9319c0ee4c28c02b17804ab177c11b759a71944a700b6ac89414490941431400446f40718b184b421a055545154555451556599659566996699a494a4954a495252b893804 (.node 266 0x7c618b3def8c598035528c11c315f83bb6aa815dbaca4d92b7b0303c42c431e0f0a48000014a7826113a9454261e096644f1ab25a784633300000529e093641099a1d4dd5c0353c69003dd50e640f0e80c0ea5f0a53c2b04c445b0515555545554555555545555659966999524a4a524a54a52c8937dd .empty .empty) .empty) (.node 270 0x2337400528f06f3282d740422570913327d2804c9f375f8391300b8f0840ca846a80009f481b76e8186ec9f3e1dc27cd0770dc8a0223c1689992b84043288a01b9baa608428998088a1a009562f502d9bade26f6ed98424f0ee0808085edefffede2929295494a52494d88b87a (.node 269 0x8d1e0fc07152a00959e09c2d48a1ee351437c14cdd0d0ce13e640ea50cf0003aad83d85adb0fe96b67b265ae2290b6acc47c5adf01398ed425684c3567a13080245113009401dc5c0512e148943385c0c5e904754a780a8511000840078515451555555555565996699a6996699949525254a529252d893852 .empty .empty) .empty))) (.node 277 0x25800004a650d70003b2e0d2262c906dd4da05ce78d7003ddb5c1fa7892006ddb4c024788f967a289431e50380095d5bc1d0509e0321c9cc31e788800016c769ea5ae10bfdd5ac81a5af6b5899aa881a8a1f04c16c6c16c000000f9419c55555595659965956599659565996599a5294a494a494a4ad893988 (.node 274 0xfc140ac0fe4af7867c511518ba711238916bac66e2d7c0111869d19b8b5eb33416bb8150354936ac8a0b0758b5da12c143f010ea9b3434050fa20d8a2340004e2205ae2d760ff000000090a13e15e00000150284e8003640e0f58f09812016c6800000040114411441154515455555595252952525494a529d913914 (.node 273 0xd8a1383be0948a9284c994722d7b0f1181d5e6741328b001f868b04ca2bc2a143ce93384b3d8784d2730d125c9455c3484bf150514304c9f5c333cc38133c22aeb30a4a08a13141142583faba292e4fac1d8cd680f1e1100000004011545154559965996699aaaa25295494aa4a52a5a8938ed (.node 272 0x542570c9514460955e66854144d0119435008baadca599a9cdf9e28c41c235cdf9e2803d9e10c8dbaabc11237ccae422e00013ebc17d4d502b93eb48494344a5c46fc0616b9106d5bb17216b9475609245396b8eb81aa380040104000445144104455545555559529492a924aa4a529b8938c7 .empty .empty) .empty) (.node 276 0x2981449404600000ad40788903880000008c1417429c0a07611705103baa831e848141e2ec04f7bdf215f05049024800000048140e80400a2ce0970000002683c4582746094c0460a072023050370098288115f418b4c0460f0ea2970e0d704b828b3008ef791c104411441044115555555595555555994a524a552529252ada13961 (.node 275 0x12e0a2c204814404430393602f078570682615c0d0140d41a0281a087050fd7c60c5900901e13d2a048ed9c0051740277bc8a6bc145c829800000230511638018c227401aa3d1303c52823bde3329a0f1141a81e13aba8000010c0784b0ec2614ab98140c8514451545144515565996599aaa9aaaa929492954a4aa4a5ba1393a .empty .empty) .empty)) (.node 280 0x179e3c00016c0d5bb76d0319469c16ddbfcd6144023f9a0ac119e3a5e6a66ad4a9447451de6ef1c1449dbe00000111445d72b17b4f719ae1bca03b5bc9e398c81e36c0640205189e3644dddbed08143055ac01e06b144e41044515455555599a699a6996699a6a94a94a52a92925294b8939fe (.node 279 0x2c550d9332e2f580016bf4528b63e49f5afc24fad77814dd4a093f144e0125b271ee2af9004a2b863c4a28c012cc015f5bc5300496c94024a15b8828acf017286d804b2ff80b6f1b17785b24019a84db77e28dc046a1b0deda5a4a5a4a5a4a9492524a524a524ad80b9d7 (.node 278 0x12a18f4c0330f12a03908a2681a02af8012c141c4000a2c2a0178517b00006b6c020016be402a0000008d050d50208000000241432c0120e9d2017878945c6c2d8f00681414c27f1c9c601a050b700d03a7100481e2452a611c220530517a0458bcdc014c145dc114451445154555555955555559566a9529294a529252954e9939af .empty .empty) .empty) (.node 281 0x4496ca1181145a08851bad3d4520819944780ccd8f808878ec2ca6e8a843157cc048a37003c51ad210798904a9e3ac0e6f58c25050ff12828d4852800000c4a276001142c0002d7fa74247f41e4a35414a0000013288da1f1b13c104411445154514451545154555555954a5294929494a529c893a25 .empty .empty))))

private def orderedRLR : Lookup ℕ := (.node 259 0x398ac809900141f59672c018e0f341a212c4d28e5ea4d8212bc01ce0f1009a12b87d0da5b99c16b01f50599b016383a8024599867a99a9402484a6aba16aec024dd63a3b965b5ff0595971718ac5446846904e18ab80e2dd5b018945605154555555956599a6a9a6a9a6a9a6a994a5294a94949494d8936cb orderedRLRL orderedRLRR)

private def orderedRL : Lookup ℕ := (.node 235 0x9b7dde20b0b35b03057ce1eccb36c1f958c4018cb36491a2cb9b804b2cc1f857af80d0bd70115707480ccb2dc131b88f2bc8b2b666e57a58be5b3ec9842f5105422080f2a2c9fbc24b2b852a57a600ad5ec2c1a315404a9b5425a5eda4a5a5ada5a5254924a52529252d88b317 orderedRLL orderedRLR)

private def orderedRRLL : Lookup ℕ := (.node 294 0x3d45b490f40ea5e0a0a38681a8341aced450a624c8a2d828c946309324f721dac5f680048a148027946f09c428d593889ee20000bda805f00000a552808148a516a2954a30a52aa7ba00672f73024d5ac92860a350009145a1a6a9a6996595555451445554514455549492492492a492a4e893c25 (.node 288 0x31abdefbad5027be0cb8144f48f60dd030010781403502da7545413de9e9410ca80120513c1aa8354e00cc1df701ea0b6912b908e15180828c80f14144d47ac0cd7601e078a7026834161d801449804621ad09710510b01182890a84427b243d40cd725a5a4a5a5a5a5eda52524a5252525492da0bb3a (.node 285 0x16c232c0885b2b16916c0802466af0745697007a5b01194d5d1937e5ecd4df97b8004666ae4dfad63ead25ed70032388800cb9896c2a387cf36b98619d2384002708ca01121329f00864ab3796b2f7045aca4cf19a9865308c2dc11667c11441044114410401155659965955555524a5249554a4925d893ac3 (.node 284 0x65f96b08668b6426eaba84195ad800419a0c1f4d09800535b42c1ac568809945f0be3c35e042516400931ed0149e2780a51464092560a0b1ab048b2d581c66ac7a80fb80ef0932d9c818958180c5a0aa126515a10db1dc049a03b800001044104455555595555555545555254a4aa5292524a5d813a9c (.node 283 0xce5b380dc8000004451750dc9456c0a4cc1f0dc9e27449c5b4c17b1581012a0000009144c835200000169e2700945b2a193cae143325163019144bc0e6f3360111e26ee7e8a31025157d803103fb1bc9451c6f251281bcb17b155555555555455555555555555956595252524a525252949d893a74 .empty .empty) .empty) (.node 287 0x7719e1e0749097f7a89e1c8752789f044d5d3e15077b90522194be644f960314359ac1e4f7b1da94368000eaba03116cd003b091a01916bf90fabd6903416d1c0826a98041a19040205b3300f96cc80765b304eb1a01008f08ccde116cbc55955595559965996699a6a9a6996599a9292a4a5294924ad893b12 (.node 286 0x832d970cf4b68c05f5cc58720b686083341a38ed0c5b6642d93018cb5c00102d7a5cd8cd62290c1566f08b59c0132d8e69a4b5a20212da68bc4d52f23b4311e08cb5a1bc32d750e4a1a460432d678048cd6061682d1010cb5984adeda4a48080a4a4a94924a49292a4ad88baeb .empty .empty) .empty)) (.node 291 0x16183c7980480000014c0f05964f0868416a80000004c1e2040400f1782a90000005383c3f007c5eb9c0880f1480a7bdf0d02203c400fa41e2c466c0000004e0781d75504342a5202d9506700f1668910baa100903c5802285eb900660f038ea908e19005095ef926c1e2c8515451545154559965996599aaaaaaaa949494aa4a4aa525da13bae (.node 290 0x1cf15a1e295ef0078f154035848e283d3e8402386bd286d3e5647d755c00893db400684c40298f0f80a684c08298f0f608a3c5483e3055a0753c0d02990d050fa3c1b02161ad205b3c0dc4ad24020864f6c00450ca60a6848dd0750cb40000480adadaffff2525492a9292a525d88bb88 (.node 289 0x2997adc093a3860029ad38014c864b03ca0b5600913f1c03027d9829051650c7cd0747239e060070aba829424f8c5c9c9f540f4944fc0443402a12e78177170b66a070569b802327beb25c86590a2ca2fc1f29c270f713bf303d17ac980a09f40084a484a484adeff294a494a494a94a5e88bb61 .empty .empty) .empty) (.node 293 0xf946200f53e5a08733c50432851009615cc08ca26002451840234f6ee7b2d6654b8ac16047857052e28c30099460f2f2237c07c682d006ad924a3944e8376b644044510d02228c100927b70450dd09c3c9ede012c2aa84aa7cb0514451545144515451545599659565999294929494aa494ac893bfd (.node 292 0x95755c82553db644699dda54ca14004ec2a904a4a218129289f147a23940132f660082124a1ba2f7206e8bdc219a335d06e96b2eb662f6580490212030408308c901e001b0000029cf08005584923e0901d917d3c7b00d24598484a4a5a4848084a494a4a524949294ad88bbd6 .empty .empty) .empty))) (.node 300 0x375b2d1b828e6051945c0088a3d43709f46c452f7514f2043428cf1b8216790313fad6a0319e35892d0d1666250fe283c15b05113fe4494a38037111c73892db11b896df8d8cb6c26e25b5d0e6386c1b8a1975559555545554515451555555555451542924a49495252494c893d11 (.node 297 0xf621a188b89fa05224fce08828ce47a44700a44b6880a85b5bdd75ad026996d70ac1750a13c5b5a2b034310eea19548f8b6ae0888f1c5572b060f6157e0a00d8a0284810c129849303b95840000a38204093691eb28df1b0800001040000000445555555555555595669949252aa525252952c893c9a (.node 296 0xa103c80199016d4c1ca2b66c3d6051bb20684cf087ac146586c01e6741410790447182dab0f8024d940240a334054051970ed8386905081e3f46600b6a509c08f190fe028cc80501464c3540d07c014078fa00304714ab5c146603d611c362de051920915ef878768145fc5155559565956595659565956599aaee9529494949494aaada13c73 (.node 295 0x1b74687803c78f80b8a4808124562c074800000ea518f011946380015f900491a0d80515ad30721e3e409a00000039e3dc23b2be80881e3682cf0869161958380c3867e0cd146240c2518dca1bab000185b5144f96d404925b6001e56b2811445154515455555595659965996599529494a5294a4a4ad893c4d .empty .empty) .empty) (.node 299 0xb4016d6007312f6200bc1400c0a40561104fc1a0fc1e90810a01ba8b0f803304fd50a38140340a5051bf02101a1981ea078b8005af980e3c304fd4004c13f5c0a6051ac004c5a1141ea078900884435f026104fdb032af980401204fd602941468c1091683e07a81e268515451545554515455545154559965999494a494a494aa4aea13ce9 (.node 298 0x28e2679a49a09fa44fe09fa20240a3424ba0d0880640f0fe0a60b88c0a611e3a10a0a34412a0a33a0ea1e93c03a0f204bcc12be824e0a14e19030d0222e0a2de0420a34024e13dcb97a16c70160257d23320f15c0f40f202097458583760f0945a4a4a4a5ada4a4a524a4a4a52924a4aca0bcc2 .empty .empty) .empty)) (.node 303 0x41284d008251ce0048a3d07f83ab0c0412dc20024000006dca39003a1472c01228f3006338d900ecb88e00d8000023a28548494519e0084a3c412527bb00235b2e03b80000016cf1c80ce9e41c1e6000001e878e292310d19fedefedefeda5a5a2494a494a4925252e88bd88 (.node 302 0xa293fbc04228ca045651e01c0a71b020a16e08b7f5b2607a85b672bba96e032e96d90033a09a3d36865c03521afa0099584802100003042518a1db9027084197dad3bd4087143c920700d0ac100519471858828e4828c00004810f1c722816e001040004010441144515455956595559549294a5294a94929e893d60 (.node 301 0x12600000009828b88d1051ca0e62825c12c1e3813b000000760516b11f7cc2a2481458810828e291406c820840f1be18816dfc2102afa042182b70840a20e048147c55104fa484205b660242b65c0001471042028e1012051ecd60271a00ec16d94004000401154515451555555559555552929549495252925ba13d39 .empty .empty) .empty) (.node 305 0x51943582db28ea804651e90b6d3dce2399a0dc35c4089851479170db2459e1161e45009a0000030878fe08b933ce0ba14309343479bb26651d30ae8a3ce64e3b2fa0632dc289265b83124cb8a00f2aea8c4932e2502c66867124d0cbe00916e301040000000441144515451545155559549252a5294949529e893dd8 (.node 304 0x1622b0d00454b9808d4ac281139a1023e2408800245b8a0048a17005094741ad53c889c0c5f6a4d14f21c22b16e24022285180e34b94050ca3c6009505c00513c7a11788e24aef0ac300099473c02028fa00c3416a00e4f1cacc416e2155555595555455955555559565955595252924a925294929e893db0 .empty .empty) .empty))))

private def orderedRRLR : Lookup ℕ := (.node 318 0x2840147601377bc78012051d60100631f008c4d0c42940ac48024051d10220920b00901467c02613e64196063d77a784fb4004f0b19e1d013eca069159a45618630a825827cb818426852ecf0561d0336163284a0145d806630cd01280518b9390630a004c17db400000000000000001144514455956599252525255292a94ada13fd6 (.node 312 0x25a0144c425a138da004c16e8401605bba00b2f9b7403205ba20c4c21ab4042063b928e4386c404205b99004816e7dab905b9e17dc21acda26063d50b4056cde17605b9d008816e71b4d05b9501cc21a44b54063b700e6f9b2dc1605b8b802016e0401205b6385dc174385154559565996595659965956599659594a94a494a494a49ea13eeb (.node 309 0x5e4102761e82fbf810d02598d74bd88358a2380117bb40250ac74000409882d0befc0584097049cb72c1087bb28048ac881272b2180ce87181274094055cb731b4143548048ac8465a2b1c8d3a34461b7408c07a0b72e012479d8750ac400a5adfffffffffff2a52952525252525d88be75 (.node 308 0x4c158e020e0d18c0340811702602e2a0a2423ce80000ac8005e0939111b82b1a045850e1803c102562320686828a82b1b08ca8b1006dc0ac3e022056331b704f7300b81b22c1481022d7c60812a2eb85d510af42049c57a2125c2160811400f843478088158bc0000000011445144555451545595659525255292a494a949da13e4e (.node 307 0xb295859a7158c8113b3d29416e380896e5144171444248ba91f97130c31b2193521a380816e4c5295878171587172958b842bb2fc4416e494724e340914790119480422148106abb3043a96e340b000004a947495554555455956595555455555554555524a4a94924a524a5b893e26 .empty .empty) .empty) (.node 311 0x4b706e8a02584346803c2f5cc0a60b69e05305b3f0500435500cc18b48ae017ae405305b3d16d82dd88b6c16e3c0260b95e09511a5016d8432f06402eac8db60b6b202abe6c941502d9f0108172ac0e82878492808a3319584afaff3817b4dcfa0bdce08484a48085edefe29494a49295494a4da0bec4 (.node 310 0x30e2b2f8022062d17bc058d342c41aa6728010d075c90865b1dc04901890af985c04410ca31240b98100902d9d804816ce8aaa10d0ec6e062c716f099e7706416cc7f8c0b5adc1a05acd12882e5501e81b232b5410c6e04405bb005602b1e070c21a4010a0ac7afefedefefffededfa4a494a4a5249495da0be9c .empty .empty) .empty)) (.node 315 0x14558d3804975560123c898048f21a02b8f4e80493d2c012434d877d75515343c7781a4f2180294bf182153d2a010434d049d0d320de434b849d241608a9a0f849d0d2d6de434a810e3cf3aea28b68018bf01455408d38e8bed9fffffffffedadadf2525252524929295d88bf61 (.node 314 0x148f0810b0a384bdb00881444b6fa0a37a22a0520501908e0bd4941e3a80af858a3b4f0503f0090281b0a74147f01ac2879004c078e10278c318815013f940a809fa6012051f704a8374581101e08820c0b76415c11e7513e828ea004c147d8026238244a484a484a4848484a494a494a494949da0bf3a (.node 313 0xc781e42014410d5c8f5056224ca84908a30c1465461a0a3e409411a554b383c578294257e5cea0a212f06050727468c23c808c145e5fd413d1a63606aa1a0803c43008ef9b7ead00f0fa32c0790b17b0c31858241e0641622679fa7704f82de0827bc80cc21af41044555455555555555566996699a6994aa4a52525525292da13f12 .empty .empty) .empty) (.node 317 0xdd97da43765eeb0162eadc29463d603c2c6b219e5ee9009a085c22a821400348fed160813d015c8fe014c8122694d38dab9081320322048c00d84ab04aa04cc1e784a6052a04842f0bab5a79a047c014811e34420504155863a005204541040104010401154555455996699659949494954a4aa524ad893faf (.node 316 0xa810435a094048bb413a0f2121910b98a5068408e85d4566001480f1ff2f30b1b630d040a002030b14c64c1027801208135010def1d80b02046471c1241829b0000050083c7703141e458648000000a4078ed05204aff4b8c27ca51aa309c63d509f4a074def19004827a5c104411555599a699a699a699a6a9aaaa4a552a92929294a5da13f88 .empty .empty) .empty))) (.node 324 0x18021af88e456fe1e820e93cf05fac249a096837abb4829295c7004456e001795b58534709d100a08f00c85bc002995b300a656c10eb208c84ac5f980092087711286b91d215afc51456bc009159441906c83016208600a65cb510847a8455556599659565955555659965956595a54a4949254a4949d8940c4 (.node 321 0x4456170122b068091b2cc089028e0be8a3b9ec2b5d0e6157e4048a40e5ba6cae02d40a28194d0cc0c8ac4a06451d91c929035a798fe0089027e08463e792a9391833947f44cc000004451f909263219469aa883b50433fefffefffefeffff24a524a524a4a525c88c04d (.node 320 0x12840a10230813704cb09ce094204d80829a1913b0561306e8a38e0a525fa005228f780a511c92dc8b7cb1e116f8c24d2df104785cb006fcd546126a28e41f631f2000f2e840200ac8a03149064f7c2b151ef89f3501aeb350011158a55554555555555595555455545555555524a5252924a4a525e894025 (.node 319 0xffd052030090000026a01477601a13e660c70b1b77e802b5c00481477dfda0000002d051de02584fb48284618ec0640ac4c032051da07105d7200881476caca2239005405f7d00c5ef4a92541480892a0a3f0475051fb06104fa582382eab24a20ac4e00000000000848002525252525294925da0bffe .empty .empty) .empty) (.node 323 0xec56520832b268719b14424d04395745d720125d740919594c48cac9c04456495d68a19be297e0442575ce000814b1bf40a321ca700c4513e9804286b82a3435ba0a159315d8ac42206564728c9c712bb16ed4db8b778484ada5adadada5a494a925292929252c88c09d (.node 322 0x24785a325b80b7761440b9624322b13c47810d5ec8e0b96930c115cb36e0ad806be0ac7d34e0c7dd36e10436310126d40440ad7b4700ac943d20ac7e02419a5a2c61029371e1c1d72f40ad760240ac5603e0ac9132e19a54094102942f012bfe0440ac76fefefefffefffeffa4a4a4a524a524a5ca0c075 .empty .empty) .empty)) (.node 327 0xa22de08ff8ba1e727b4420c890d6a3bf2dde851115ea32a2bc40510b15d1b6323d0a1d050014449c90088af0a32b2bc20510b15818431fd8a2104fe144707d8cacaf060122bbb028caed8072386e012504fa3ce5f688148ae9cdadadadedadedade9292929492949294d88c13c (.node 326 0x292ba2024aec41b31f588504f921d8d68e4ae7441ab92824ae4809364812704f614dd74a08ae608a2b90926ae4649b646a4905bea231f532caf04522bc0046ae24f2cf9b422c7d30bc13c47304dcdadedadedada48089294929492924929a80c114 (.node 325 0x6bab6f65416e06e6eab4493048ce16e0f515dab900b2d5ba813b0f5a124564f743e33c0cb56edc67cb76632e5ba30522e5c80cdc3644d90d562cb5bb60112b8f8f415c20b6d08103d05f9a200c1320156ec08066ae3c0adedefedada4ade2a9494a492924a94d80c0ec .empty .empty) .empty) (.node 328 0xa257e60192c89005dc38c36905c21b497b71222bd909115ea00d57df21df57e41224fc40175c3885b1055400a82a00824205b2279398025052cffc8a3c0212bca01095e24084b22016463f1021414080496f9326c0000dadedededadedada9294949492949292d80c164 .empty .empty))))

private def orderedRRL : Lookup ℕ := (.node 306 0x111480009e812404a97df012a810f10e61a70228561b08a000000a851eea20a03c40005f7a0921e4540869bfd021944280ea51fe0da947cc0a8688a0199e449abcb5a3123958540520000082947b402451f014dd7e6407a5c4b2c40000000001044114455555554555555955595254a52a524a52929d893dff orderedRRLL orderedRRLR)

private def orderedRRRL : Lookup ℕ := (.node 341 0x6fd6cd1192834906b2fcc0024834600961a792c4834470a23c7819683450143982404683430b361a541488318a36a291393e9f908e63757466a9f8c051e1a6a45cc5fd051a7b4c146b1fc00920b885eeb1b14c020d001eee5eb00920ad0555555955555559566a9aaa9a699a6a9a529252954a49294d894364 (.node 335 0x94350b5d10d400092dd001a963da0092e2b25dec7ea009434fc282b68b0e42d9e31e963d84022e2682f2e200d9ec34c0064b7de041c3d88064b2840192cab0024c93001942180515760a04a2cee8020b3b81ab2cef8044c8feda5ada5adadadeda9252925292929492e80c277 (.node 332 0x2ca6cb411ce1b9c0b68812004d637803486e6010163c82f283ab0296940806983a93093415c02358d47526c6ec02358ca01516300074c65201d16f18085a946019560f802259761baa11d61055f84012e11bc0238876014d62c606086e5071962d4555555956699a6a9a6a9aaa9aaeabaeea529529494a4a94ae814200 (.node 331 0x42211b1b52fce88483360891612a2962c1d42cba02458b304ad602db20ea03a443aa8a582a91cb00482962bc95b57d48e832208915cf6b95f19432c0633cbb4b088b02d6ba7cdc4b2fd9a8882e313106085efedefedefefefe54a494a494a4a4a4a88c1da (.node 330 0x30c20e9c50f850b072a0af80a88ad306a95e1c06657ed0b921b0c56e57eb616319149425bc50a296f9c9225bc4432972ec7dd1c44f0921afc9265bec0002a51414a57eca3f97e88652830e009a93c064082e42342204402657f805215fa45154555455555554515451545599669994a4a5249494aa52d8941b2 .empty .empty) .empty) (.node 334 0x25509a049cb7dc4dcb3b7960b2c09a9084c298bf0c4a108201a4b7da6e915ee14cb270088b25c6e8c8fa10d0818928b958524b3b4928b2480cd081e1954a080b107e8130b9b8a2e400ab70b22a668b22eb32b148da4adadada4adada924a9292924a9292b88c24f (.node 333 0x16e20f598c28ad205397700032b1f332d163f06d858b41b627d1f6bab1af41f20fa88154e5111020f3325c83c2cceac7c802683ac01021ba4ad487ae063160d000c6094063210340aa60920b420cb0a665bbf19d4ba1c2865be8120972e8515455545144555565956599aaa9aaa994a492a5494aa4a4d894227 .empty .empty) .empty)) (.node 338 0x5225fb683450a5146165e0a61866d01194606b589ed20522c7d3316b1ea121a10440e4bf03723a04801215b10dd61e3d406086ead26a1ba0454596a0c7a21ede305178c2631b500865bbe033d3d7c0445bad0512c7d80a45c75115193781144114410441155555555956599669952524a5525294a52d8942ee (.node 337 0x4121b000922dd6001e5bf001c9a95a025171d00126bdb00ea86b60048b75403916ea407258fb95465c7200899a9602c21a961a12dd41b2703fc0048b7941a1a205804231ee8470e4e7889cb74e04816fd824a2de384945d140eb19a90da5ada5adadefeda925292529294a492e88c2c7 (.node 336 0x24a43610c6cba2088d2dd307d17e040122e37851ed68088d43521cfcb8dced82df303069ca80322e2b828ab1b4e68451487a92fd33752fc41278bf0e414ad863a70c5a152b58cee631635db7c43510245a9587f6471290870d28da5ada5adededa5a9252925294949252d88c29f .empty .empty) .empty) (.node 340 0x9043790078104fc17a0423110fc102900068590881281025a00904378819e10de005285908024a11c58403d1679014a10dd60420437780420ac620b282cf00f36104a00b282fe535a61027c04c02dfbc4680ac500fc82cc4358610434011830ae36d010252da5edadeda5eda5e9254929492549254ea0c33d (.node 339 0x146270fe11d285700c8597d003110380219479588462fc00c85bcb06d510360ec165e40122cbe032c84580878c2b401d210e80a42e8c101a56300a2cb2ee470158d49929dd011c05bc812968b0a72a147701a16834916051fa0151af727839e42855545555559555996595555555956599a4a5292a4925294ae894315 .empty .empty) .empty))) (.node 347 0x2997219fe659de651167bc1465916c9f3b3023385c00003b447402659b0111341ac05c597a7e1990640b284c66169a1222368ae6019162887c48b0b011162604a664e1019212a0140dd71245967b891659ec0281678454758e0245a1278104000000040104411545555559555554925294a54a52925d894456 (.node 344 0x22605f8e02002bde0084177200620b09404f09ef095f86e8b0ff4177102e60bb840190bf5800e030d4027c27e487240bf509a00578601082ce7050c1612148213ddc04a0bf35c4782c100f8c1669812bb2072011057ea058062ff5b7418f81659555545554555451441040104010404924a4a492494949da143dd (.node 343 0x440ade8022059c401102b5f123c31a880440bdd016614f62afa84f797f7c27e454f20000005209eed010858dd02b42c852cda0aca0a020599c07202b23051831b66cfa0bdbd53905fa448e5161686d817e280a017e68176063de0db058dc01cc2c7f5555451545554555455545154559565952494a4a4a494a949da143b4 (.node 342 0x37ee21350d222134c14620e40282352d814620d2002421be801820dc828c2c8680e820df05d66143c01020da021021be40a620d78024211d01b625fc808a27b640e421bd4025b2080508211c40a6211c01145b25405a27e3428a21bd15554559555555595555455545554555424a9252924a4a4a4d99438c .empty .empty) .empty) (.node 346 0x19280ba3359e0b108163b20840240b0cd2f40d19405a109144760b9060640b09627e1cc1e3c20aeb09960c7fe044108880840c82c0b00b0f40000dac00440b0a2382277501960c7c20182b3d623e108e404430cee21e1081c06c29f0023e10735fefffefffedadeff24a524a5249294a5ca0c42e (.node 345 0x2232115c80d882b9108180b32402082c2813581d9f559702df90295459e812182df4818830ce60f182e4104662d68e1218451d00be0c7e400802c2e07ec0bba8adc02c272b7013ecc0308a7be83240b0981bc82ee281e2d9042b2482c2680ac13dedfedadefffeda5a5a249294a524925252ea0c406 .empty .empty) .empty)) (.node 350 0x9017eba7ec0b3f65800b3e26c61102e3200c3540c2277520100b7f26c60b7f06a60b7e66c60ba2a0c40e27844010df61f01cc240240b4085020b4074740b3fc0ae0d1e5474109e408745a1151a0b4045020b40007a0b3fe14c0d0960ae109e208084800080008002929492529252925ca0c4cf (.node 349 0x28681716c088167e85482fd700c8167f3f381a104144213bb8182d688f50167e404c167e0288167d028856bd80e821364a0417468104167d89c4167c008819649a344e38ca041716838a8b418198167d424b6410c0c4167c81041c4d8248232815554555555955555555451445154555524a52925249294a5ca144a6 (.node 348 0x2c0d1dc1200bb8c1010bb921200cb2012013de2b5f16cbc1b0109ac190109b050b128e17771f7a40121097899e10e942420b0e0285110fe0430b2980630d1981a0109280000b8a42d40b8900c4d909c0a30b9103240e2022d410e93feda480a484a484a2492492a494a494ad98c47e .empty .empty) .empty) (.node 352 0x8c85bfc843000023216848500b5441a75afc484427e928acc50048b5406805a0fcdd2d190c199508a5909f804c00000122d0700916824048b46209064e5012427d811afd9c14cb41a0a65a050132d18099993900ed09ee4a4a5a4a5a4a5a4a4a4a524a524a524ac88c51e (.node 351 0x9582c86c3302d15a15000001240b410048168a8c90c1cb092084f603417ecc488168309102d0508205a280840e27a488222e2e58451e9b005dd83600bbac0682fd8811030d69b009f967bc0c7fd6ac213e005042798a2094730fbb2138b8421354115555555595555555955595559555555525292529292925ba144f6 .empty .empty) .empty))))

private def orderedRRRR : Lookup ℕ := (.node 365 0x110870d004421c1c11508f3d86882c81812908f1f03268b558129086fd864c21bcc02205b6a032036278ed505a1b0528190f806a084d70220170601ea05b680018223051cc05f9221e4222fc51305f900194212c8b5a0b1f504e416d001f905b5e076416c35555455956595559565955599aaaaaaa924a94929492aa524ea1471d (.node 359 0x52b3180112d850c5d90d00a50a461b75c1e05b000006dd68b436eb5e0072d7d70dbc290051974881e600001e45a2c0092d54024800004910a2804a5d360512d849f380000064b45c23868f4964445e8ca1906828abbd008484848484808482949494949492949d80c633 (.node 356 0x52968ec206000003a968e028f839d0dba1430036b64d11b96a94c9a5a371d2db26c02661c265157fa85765c0a011410185ca5dddedd98769912b639011187040209ef8022ac93409c8507417214a98900000163a7bdc0448703254c101451545555555555956599a6996595659594a525294a924949d8945bb (.node 355 0xd168d992b61be008e1d4c25f61b1d262af900075c07319000000a45bfd008f54444865c8c3913d2883b986ff008d70103c35aa4298d86f0fe3874c078d86c22609f8e0215700c425b24c004968d4083d51005116874032692e016614181044515455555595555565996699a6a94a94a529254a5294e814594 (.node 354 0x1d92e010c6b43229d90f844b4341934668a70a0b67d8ff106b54649ad09926b46831b8a31270a04a22e8f248b4301260a6024b42e8a34952490a00c9ae89346b420147325866b42c8a34253691176dadefededadedade9294a49492949294a80c56d .empty .empty) .empty) (.node 358 0x1ca61dc07c7e4307298710d9d3f2e064b21203c42890c0acc54fd9194d5320000012428880fa1c14084b610024d51b2082d0e05abd318f950a141885c0601f2e06852b54683f8ba382af5b3212a43821e2ac800298b60e0a4808480848084a2a4929492949294ac88c60b (.node 357 0x2f2d834a4cb6084b76bea0eed0a200122e060048b5a401259bc8048b5b814732a280490a1e0852e058190b59016159bc008cb54c023c1ee01290a1194359008298b57c1272d5a049cb552dc50000049d0a173512e140881f90848480848084a484a49492949294a494ad88c5e3 .empty .empty) .empty)) (.node 362 0x1ea42a53fff40c8360170000000282e0781d0170140460b85e6d7087b702a031fe00ae8b12c0e80b7f60b60000003a02e16014c3625436e0b91a0c4000000248438485942d998fe00b7e205305c2a3f802e6e829036388fe010d828b30e0fd6c982e2e12d68b1201144514411445154555555955555559552925294a5292529da146a9 (.node 361 0x91682e5b1c160d09204d000001b660b7927bc897b182a00b856013c3d2780860b8e60898c1f1a8fa11460a6f04717baea0bf133b982fd786acd90a6011031f435a216372f05058f582a010e0c05986c4a208611c5a003c3d25804610d58007c3d13cef20b768484a5adededa5ade494a529494925294ea0c682 (.node 360 0x3cf970a43264440356263df0ecb0d373b496eac6ed975102805c11030966fa6d5171540c232a4c1e486a30088b892088ac9380322daa00445b0c0048c870011214902e75b3000265b360248b65804916c88012321b80b085fc01d4b81c03116c605154555555956595659565996595659594a52949494a4949e89465a .empty .empty) .empty) (.node 364 0x5b86c7287642145403016ec477005a11025859c1804c168790e6108e661c05fcd41a041ff02f61eecdb6a0b40e00e0b76002202cfe80cc2329cc360c2c2e88083e002885b35cff4167cc3d00b5f4e78059ba073832b0527820ea88661161fa53058e80090592bba20165ec555555956699a6a9aaeabaeaaaeabaeea5295294a949294ada146f6 (.node 363 0x8d62c9af39ee3026d7f3209a83860356c95880983ad84b60d1c0c1b38284fe04d281287219bd16238534874b1f0164194c0584f92267bec0135c17004d705800687562cc192041d7875400898ff4036b6680089705400f5c140c617a7c1040104411545555555555556699a699494a54a525255292e8146d0 .empty .empty) .empty))) (.node 371 0x4387bdf01982d1210d81a4c4046111ba0fe16cd7025830f5824c1880812785a5e053061ea049862fa2fb41b25424c111b811508cdf026070d984542337286821312012088db02906f3e06f0168843780b7981bc05a2012703434845822366c8c0b832084a4a4a5efffefe294a4a4a54a524a4da0c809 (.node 368 0x12de89fc4078365082c3c317b804213e7c01c0dd7b04b02ee3800c2ddd0c6d0c3860788b76504ac30d78ca431b75c6c0bf260df85f9104982fe883d24ba9414d0c83a03b8b20806fc59038414217fc0231b1f007608cc500648234800e2146801e0000000000adedada4a5a25252a9492924a52e98c792 (.node 367 0x28c2144c078375e042c21464b3c5b34415427cf419821c3c12041180030214cc21c3627c0c02331c8680000012c214c1a18375de08421458a5c214bc2a8242200cc000002a4214242a61eedf9a0213ffaf8233123f02ed3404c2330415a8b5642a4213d45154555455555595659555956599a6a994a4a52949294a94ca1476a (.node 366 0x45582d6854af088d61850232f8b6b127253d3c232a4af6c2d1b02a0222f801908c716c1027cf028b1045f95ec27d5838800000004c27cd014a0b1ff004c376fc0130852e00182318d25109f38003c2317c01309f2a004c21c394d30ddbe0138214b408008c5d3c4427c084970d11f021c27be4555565996699a6a9a6a9aaeebaeebbffa54a529494aa4a55ea14743 .empty .empty) .empty) (.node 370 0x4a00b8a61dd0f7b64a00b8f06421e9944a01148a28211e820240bbee9a80bbec12625f600940c3d20ce157ca46225ed80e40bbe80240bbe41a6176cc0840c3cc0a413eb60441c33e5a40bbdc0240bbe2024d94846c40c3c86e613f900a41bcf72100bbdedeffffffffffffff94a5252525252525ca0c7e1 (.node 369 0xc6c0bbda0426ca154ad830f726b427d683de1c1ff1d605dec055d16ba05b01776df400cb2c0e309f4801b85bbb565c187840260c3c60a9c2d2d009030f0007c317cc3300c87233305dea1a9830efcde42d9540460c38a01209f4109b832b1825827cfd555555555595555555555554515555552525292525249525da147b9 .empty .empty) .empty)) (.node 374 0x29417250c8c00000704214c406b0d08c11016dac2201713841c4becc04c170e43d440ab80cc2147c0a5b6ea4168170dc0cc171102d70d0840cc170d820c4b69807423397c7c24854490177f00628e000490178184901965c49027d704f02da611382180010441144555555956699a6a9aaa9a6994a52a5295294a492ca1487f (.node 373 0x8db6e900f0119c6007a37e50098428e814e8df8849a0b44436605c3306a85db480c8170c802430cb21a60851c17102e2f995c171781aad948e0a305c7c1788c329445421d341e616ef201205b4a2b282df000f016c2e1660d11e067088ef09fc3d1201cc16b98114451545595659555956599659565995294a949294a494ada14858 (.node 372 0x2205bd501902d1c81cc1a238084111db62805c6401902de880722271c3d60b860032069523238447502e28b5dd47c0b44605305bcf51702d13a9f847124386111be018889c30d802d538f14175700240b44a02706c97017046714cfc171e48ec0b79c4848084a484a48484949294a494a4949da0c831 .empty .empty) .empty) (.node 375 0x10e0b8f428a25eda0240b6e2024db7b60660b8ec16a0d2ac06610c06cb60b8e092c0b6dc05adb7ac03e0b8d80ca30d3009410c04073470075260b6dec760b6d8000000084a484a5a000001294a494a52ca0c8a7 .empty .empty))))

private def orderedRRR : Lookup ℕ := (.node 353 0x292291844abbb40a45dd9035e094078d86b8305d9f82805f8ba4bef0b8b021404025643c1288ca30647309804a13f86430dfc3515a06188d90a838d6850084c9f831184f41ea2e008f116fe852ba96e1425c89031b8a00ac61bf055545555559565996595659965956599a4a5294a494a494ad814545 orderedRRRL orderedRRRR)

private def orderedRR : Lookup ℕ := (.node 329 0xa417eb98d482fa2eaa93b864082e50cf270e40c657e800995f6802659190199c3e802682e00032291e38859145f6a290c0a457d0009164600a463f401d20b4ad26b1b008196760144579e0091644c0a5688b091a0b20034befe0da15f9c1155559555555599a699a6a9a699a6a95529252a92949294d89418b orderedRRL orderedRRR)

private def orderedR : Lookup ℕ := (.node 282 0xce1bb6c044ddbd1e93c542069e26429a0104024789601f4517821157d431915c656a51200c6660e15a9e24d508b6520c6ddb51542d9010296bdc08cd9026368a2811aad2d043144472a115a03d455f705d288fd563184d55555555555455555555555555956595252524a525252949c893a4c orderedRL orderedRR)

private def ordered : Lookup ℕ := (.node 188 0x134b12429d6220b6acc594d58d32eeb31c5360c98ccac4081f84340f0b1061e20cc10bac5580058894cb091c7d56208002c9d1a2832b0aab250ab16349692c2380c8433536b08a9860fc4faac3c800842a026b15304963e851441044115455556599a699aaaaaaea924a54a54a92a529b812b4c orderedL orderedR)

private def inverseLLLL : Lookup ℕ := (.node 22 0x238dc71b8da48a25145249249124925124a28944804100820000000000000000186fa (.node 11 0x5fe0bd817d82cd05e00a6817582f305d00b9017082c305900afc15982b705740ac0156829f055009801470275052a0a2014182a504a609000f881ea04f2096c12c0250054409301041001040040001001001040040000042000000000000380000000000000700000000000000ac0000000000000e4000000027fbfeffbfef0345 (.node 5 0xaa8124024004680a401650268042c0a20160027e044c083015d0220040c07d80e901ca02bc06a80a2029c0324100100104104104104100104000410014600700900030038e00f40f0000005400000000000009000279e79e69a79a798000325691effb00301cd (.node 2 0x3fcad2bc8529484280000000000000000810e (.node 1 0xc8018402f005c00b201580290050009a011c0248045008400ec41104210840108421084210844110440000e84210800000739ee7b9e000294a529400000def7ade8000001c0f01c0f0280a7 (.node 0 0x3d005e00e00188034005a00a801380240032008400b001b003c0044007800d00160024003800500080008000000518514514600000b2cb2ca00c000011451451000500018618618618618619000000000000028a279e69a692491c0705c1b001ff003005c .empty .empty) .empty) (.node 4 0x5a80ac014b027804e4096812a024e031405a80a50112023c0460085023a01d400000000240000000000170037ad6b5aceb3ad6b59d6b3ace759d6739c6719ce739ce719c6338ce1fbfec00000000002818e (.node 3 0x1f2035c08080fe01e2038806380e701e803b006d00df01a4033c06600c0016e029c059007700e401bc0360069017a02e805680aa0140026004e808000fa01e810000010030c300000000b00c000000000017000000000000026027a27a289e79e7a00000000000034035db5db6d76d451f5fdff400ff4030140 .empty .empty) .empty)) (.node 8 0x10e820d03de0894111021a042e08200f98202042408140ff01f903c007980f181db03ac074c0e701c803ec0710204104104104004104104104104000004204000414410410410410410300018000000d0000004c0000000000000840000000230006f7bfef0285 (.node 7 0x8c01b8036806800c3018302fc07b00c5817a02e206340be01c6036207040cb017702e805b00d1815a02a00308000000000000000e639cc731ce739ce731cc7398e639cc6318c6318c03810948000000009cc00003fbc0000000147f3e824e (.node 6 0x4d0092010e02080e5816f025e06f80db01bb035c06ac0cf01a80302059c0b1814602a605080cd813602640458086810901ec03b806e019302440254000000000000514614514518514514000000c00000000000001a00000000000002800002db6eb6db2db6db6db6eb6db3dc003dff7fdc00030207 .empty .empty) .empty) (.node 10 0x47008a812381d0051609a003eaaaaeaa6555651445019551144553c000000000400005031f (.node 9 0x1498277050c09cc1480281049c09f01250270048a090811b023e047608b01178228046608501100188042008000fd820a03b009940f401a503bc0640100000000000000000000f00000000000001d00000000000002b000000033cf3cb3cf3cf2cf3cb3cb2cf2cb1c72c72c41ff7fdff7c00000302bb .empty .empty) .empty))) (.node 17 0x7d80f2820c840907fc0f681e703c607740da41db03af06c40d70200000100400080000040000402108420800001d000000000014ad2949d273a4e93a527394a529480000a079fe00000284f0 (.node 14 0x7640d9c1d403a507380e841cb839407200e341b2038a06fc0dec1c2837606e20d381a5834806820db81a2833d065a0cdc194030706460c4c1b5831c06180b9816e82d2057809f810010010400400010010010410400001400000000000004c0000000000000840000000000000bc000000000003df3df00000effbfeffbfc30403 (.node 13 0x35a064c0d541a9033506740cfc197833206560c850d0ccc88888884884444444044000040400048448484408c8ccc0181c2000000000000004010357e03d6 (.node 12 0xc78182831906140c4417e830205f00b7c16d02c105ae0b5018702d0056a0b2c1350263058a0aac14b8316053a09b412a823104bc0660000000000000000000000e00000000000001c0000000000289e8a27a279e89e79a79e79e79e79a69669a69a59a69a697dff7fdfc000000030387 .empty .empty) .empty) (.node 16 0x20f040e07be108820b0413080c10941f8840107ee0fd1110ccc8c88c884444444848444440440404404044440cc0199d9d8000300000000000000004c0f7e0498 (.node 15 0x3e707c80f5c1e183d4077a0e8c1d5039e07800e641c9038707a20e0c1bc037407000d7c1ab835005da0eb4000000000000000007000000000003bde779ce739be739ce739ce6f9ce737ce6f9bdf37cdf39bd83dff7fc0000000006844d .empty .empty) .empty)) (.node 20 0x2659966599665996554011154510440000000000000000001062b (.node 19 0x3efb7db6db6df6db5b2592492371b6da44924945148924920000000000000000185be (.node 18 0x3aaeeba6aaaa699aa699aa6996515555000000000000000010556 .empty .empty) .empty) (.node 21 0x2aaaaaa6a9a66aaba6aaaa6a95115565000000000000000010692 .empty .empty)))) (.node 33 0x2db2db65b6cb6592c92592492391b4da69b4d24914890480000000000000000018af3 (.node 28 0x3fbeeaa6aaa66aaba699a6595551555500000000000000001096c (.node 25 0x3aaaaa6599a659965555555555115551000000000000000010834 (.node 24 0x3bbeaaa69566695666a9a66a9a66a9a50000000000000000107cc (.node 23 0x238e46d36da6db6e38dc71c92391c6da6934924914892492000000000000000018763 .empty .empty) .empty) (.node 27 0x238e491b8da4d24924934894482410082090402082400082000000000000000018903 (.node 26 0x2655566699aa5556655455555665545500000000000000001089c .empty .empty) .empty)) (.node 31 0xc4c192c30586080e5a17ac2f406b90d121a1828e85220a26144028685030a0013f427704dc09e6138426904cf099812fc1f703ea09840f301e403b807680d0c000000000000000000000000e00000000000001c01e79e75e75d79d78000000000002a02bb2caebaebaebaebaecaebaff7fdff400ff400030a7b (.node 30 0x3bbfefbbeefbae9a6694511541115451000000000000000010a3d (.node 29 0x236dc6db8da4d249a69349269a4d249144a24924924904924000000000000000189d4 .empty .empty) .empty) (.node 32 0x7710ef61dac3b087d20ea21d7837f86ee0eb61d2839506cf0fd81db836e06690c901ab038686a80df41c243a686d90d1a195c37486cb0d6c1a9433207300d8e195031186440c2e18d030d06130cb81af030185e30c5418e40810204081020400102040000000000000070000000000000000380000000000000001580000000000000007200000000000000023800000003fdff7fdff7fdf8a8c .empty .empty))) (.node 39 0x4ef09a21324260849d89d812c423bc47f889710781bc849a893113a824444678891111a20740000006300e04a52842509421284a1294a529000000460090293a4e749ce730000006f60e03def79e500000f9400f9428c1b (.node 36 0x240847908f711d422bc453889f120e235048c88e71194231c46208b8114822d0434890c10cc218c42b88370f8a21c440c07bf0f6a1e503e107840eec1d9842a07560e4a1c7038206e10e441afc33f08451084214441f8874106820c4000000000000000000000000e00000000000001c00000000000002a00000000000003903aebbebbebaefaec000000003f7fdff7fdff400ff0b64 (.node 35 0x209441108040dac1b1034f86f70dcc1c7c3588683102619e4339866e0c3a18f831706760bfa20402ec85de0baa174828d04e909c813243ff04fa09b2142824784ba0916127c224886e096c128c254049c092e12502420481100211f8243847a08d811d8234046308b01fd0000000000000000000000780000000000000003a00000000000000015800000000000000074000000000000000240000000000000000ac037fdff7fdff7fdff78b45 (.node 34 0x47108ba113022884600888110421f07b2087610c82178435084010a820803e10f461f3c3d7879e0f221fc43c707810efc1c48000000000000000000000078230842107c1f00000000000e03def77beef7bdef7bdef79de77bcef3fdff400ff40000028b42 .empty .empty) .empty) (.node 38 0x230446f88bd10b82130416080b0f5428c05100a10133a263488848848444040884444444044040444444444448480cc002002c3333300000000100000004ed07e0bd1 (.node 37 0x145a21803f387ca0f321ee83c488fa0c9c287451f89fe13b626684c50938112825e44ba096712ae251c48b08e413d427bc4f30a0b137226a446c09b6135c25f44c2896a12ba25684aa094a12862694000000000000000f01041040f40f3d03cf3c000000001900071c00000002402600000000003103300000000003e00001ff4003f67d7f5fdf0b7f .empty .empty) .empty)) (.node 42 0x25443fd8a25141028148484884848848448440440400c88810cc8cccc8cccc815110181dde1e1de1ddc00000210002140020d2b (.node 41 0x4f18971146a28f0456089c12801d1040400404044440040404408480c11555555555155555595555959541dc00037000001140000004f20ccb (.node 40 0x14701c6450c0a15145027ec4fb89f4132a26cc000048484884844001540202aaaaaaaaa6aaaaaaaaa6aaaaaaaaa6aaaaaac32f40073400000000120c75 .empty .empty) .empty) (.node 43 0x2a699655545004450000100445000010000000000000000010d93 .empty .empty)))))

private def inverseLLLR : Lookup ℕ := (.node 67 0x2369b4d369a6d249145228a49148925145228a4492410080000000000000000019392 (.node 56 0xb5e157629605248e9f0e162bf85ad0add15582a386fe8e25151427186ee0d471bb0388870f0e4e1a4e38a0000000100000000e0029405ad6a5a94b5292a529495294a0000000016a82d7bd81806b20d800000003d900000fe4297e90a3 (.node 50 0x35d6eb6db6db6d92cb2591b6da6d24924924894514892492000000000000000018f78 (.node 47 0x2fe42c985a30b0a17102c0869d0e6c15d05f905700d341a4834085c90b7416dc2bb8bbe0ad616a02df85990b3c16582c7057c1818154c2a8054d0a7e15242a205180a102eec27c0b9c17702eb85cb8b8d18122e285c38b7c09d6139c0000000000000000000000000000380000000000000700000000000000ac002eb6ebadb6db6eb40000000000e4000003feffbfeffb003fbf0ef0 (.node 46 0x4d7098e106c25a03fc16f20f700002fbaeefbaeabbaeabbaeaa6595503ec000000000000010ed1 (.node 45 0x35d6eb64b2c9646da69b6d245148a24924a2892492890482000000000000000018e65 .empty .empty) .empty) (.node 49 0x1be437846e80e871d4e395c73e8e771c24348069d0e6d1ccc397071c0e051bea374c6de8dee1ca636cc6d58db01b8435846880d911b1c35706b80d4f1a98350069e8d2f1a1a34b068d0d6b1a3a33b06710cc4198232d06670cbe195e3420000000000000080000a00000000000f0000900000000000700000000000000002a0000000000000000e000000000000000046000000000000b7edfbfeffbfeff8f12 (.node 48 0x6520ca1185e307c6440ba0181e2dfc5ec8c9418022dc45a80c78190a32086390c3c18ea30e46160c29183820a8406880910f41fe43f107df17ec1e6c3e6078b0f501e1c3e4073e0dc830642c487970e761bd436106d40e841a5c0000000000060c1030608182060c000000000000380000000000000001c0000000000000000ac0000000000000003900000000000000011fb003fbfeffbfeffb8f00 .empty .empty) .empty)) (.node 53 0xa1a1426280c4e58a4413e426f84d00997122623444e0881f102a1f5047e88770f4a1dcc4c80980136225904a7896f1250249447687dc0fae1ef042d06fc0f401b44000000000000000000034d00000000000069a01c71c71c6dc6dc71c71c71c6dc6dc7000000000009a6000000000000cb9fe7f900000fe7fb101e (.node 52 0x11c21ee037587330de01a3c38b856811761b3438a067b0ce216c82d6852f124414f029b85340a5814a027a847811ba1310246848908f811b8292846a113413c026f04af094a12ac24d04911154119822d0456085a109c20183f91d5822100000000000000000c180000000000000060c00000000000000244800000000000000c18000000000000003c780000000000000120000992dfe7f9fe7f9fe7fb38fea (.node 51 0x74b8e9c1d1a3a2873d0e6a1c042204427091e10fc212841d082e1bc81eb0421042208401000000240000000000170035ad6b59d6b5aceb5ad673ace718ce317be2f8bdef7bd800fbfec0000000028fcd .empty .empty) .empty) (.node 55 0x32707158e1a1c2e38346fc0de91b96371c6c48e081b4a36146ab8d82163a35fc62c0bb3161e2bb05520d5214ee2e4866f0d321aea334c65c8ca7192e31545208a000fec21783878a2a0e022d8400000020000000002cb0000000000005d70000000000008e3000000000000bef000000000000efc03df7cf3cf3df3df25f9fe7f9fe7f90031061 (.node 54 0x5588b55160a2a9c4f08af4127c22fc6290c4718862f486250bc515e22b885910b1416302f205850ad515a029f05738af9157c2b0c5640a6a14982a4456c0ab6150a29c85378a6214a02a0052e8a531466288c080020008102040810000000000000d180000000000000068c80000000000000274c00000000000000d1980000000000000418000000000000fe7f9fe7f9fe7f9037 .empty .empty) .empty))) (.node 62 0x10181f9e3f2c7e38fc31f7e3e9884b0ef71934319062d0c3418ce30908290c1417ce16c02f804bc0ab214e825c0ef417c8102c100000000000a00000000000001800000000000002600002caecb2baebaebaebaebb2baebaecaecaecb2cb2bb2caecacfdff7fdc0000000312b3 (.node 59 0x19d2332c7420cdb18d82fb04440000c8ccccccccccd0d0ccccc8cc8c1001d82626266262262626626226260180000016400000211a4 (.node 58 0x398c7520c8f195830d85338c3f0ec639d0000440cccd0ccccccccd0d0ccc8848840ccc0022002ec37777733332eeaeeae890000002399000021146 (.node 57 0x38cc6dd0e941c5e31f46278acd1a6e345c66c0d021c9635a06130d7a175630585e68ba716d82c08100000000000028a00b2cb30b2ca2cb28b00c00d3803cf01140001350055500000001c74079e01f79f7df7df7e07df7c7e400524c9f2400310ea .empty .empty) .empty) (.node 61 0x238dc6db69a4d249a4934924914892492092494482492512000000000000000019274 (.node 60 0x236dc6db6da6db6db69b6d269a4d349a44a249448041008200000000000000001920b .empty .empty) .empty)) (.node 65 0x77891ed215c48ac8f411de23b647608e711cb237846e486c91ab22d64274832904822a0410c8158fb4204e43907c60f8922b43e147be0fb11f5a3e847bb8f9c1ee645347b68f691f003d5c7940f521e763c1c8d30f031e483ce079a0f301c8c3cac72111431c623984000000020000000001a0000000000000000d8000000000000000540000000000000001c00000000000000008c0000000000000002a000001df7fdff7fdff7fdf92f3 (.node 64 0x3c7c7640efe1d443a4874111401ce4392475f0e0f1bfe38b471a8dde226637686e6913d224046288981123222c444c88810c71b92382c6fd8db81acc356485c0cef1a9236806aa8d8b1a8a34d469490c41a4a33e05990b1f15dc2cd4000000000000000000000000e0000144d44d34d34d24c000000001c00000000000002b00000000000003900000000003f7fdc00fdff7fdff12ee (.node 63 0x165a2ba884c8d15130e2c6c5888aa2161a2a7847a103a19f622c455c8a9614f229d451d0a0d206c361c3bc08d6119827443b4097b0e8e40f867a0727125c20683ed088a0cc219448310caa0c8218c431006000bf617e02f0101b193c16d0000000000000000000000780000000000000003a000000000000000158000000000000000720000000000000002400000264c993264b992f7fdff7fdff7fdc0392cf .empty .empty) .empty) (.node 66 0x49b092f925b249c4944925128f230e4a0c940127d24e449bc931120c23fe46bc8c191f022fe42d48fe112622ae43748af91532156429010000000400020800c400500000928a28a24a28000c34000001300001700000002000002492592492496490000000000049700cf77dc00ff132b .empty .empty)))) (.node 78 0x1acca3590bf19221a88a3f946728be4f88992931929724c5098391642200417486a0fe429343f848458fdd191a31bc5d48ce7174a4bf48440b8416dc159030805600be6157097d0fbb16ce12c400000000000c1c3060e183860c1c000000000e0000000000000000740000000000000002b0000000000000000e40000002040810204080fef003effbfeffbc039691 (.node 73 0x914109024ea41e882d0dbf1b3635c88e30efb203c3b9071d12122060403c7a78f12241e3ae420420410410410410410010410410410410010410001000081c70002ca00c00e34d00f000014016555000000000020800000006c651747f314ee (.node 70 0x488c737921a243e478c8e99179229044e07698e3d1be036586910cd6223632c441388060fdc223c32c8636220c304430285db0bea175c2e305a521e630c400000031030c30c40c30c30c30c20c30c308200000000b2800000000000185c0000000000025900000000000032c4000c00001f3fcff3fcf144d (.node 69 0x2c385e50b0616f02e7852a22f830842bc85620acc15782e6054621d02f782c585560a961504298851f21da317c28284d4094211cc229844e21822f5c83a90bd20e24330000000000000000000000000d34000000000001a6800000000000279c002baaaaaaaaaaa9a6aa6aa69aa9aa9a4000003f3fcff3fcc00003f1425 (.node 68 0x836104f1f723e3c5e78b4216902cf85a28b3a1eb825d8000800000000001ac001f07bdef7bdef7bdef7b9ee7bdce6b9cd735ae6b9ae735cd739ad631ac6b33fcc00000000000293f0 .empty .empty) .empty) (.node 72 0x20422fec5e009d612d847044a60faa22e248088b710f021a23c287ca091b160e24cc4848e140c8c39fc8d0119c202439a0000000000000a28b0000000000155960000000000208210228618a18a18a28618208608608218218208200218408c001fc7f1fc40000012f14a8 (.node 71 0x3a3c7100ee91c3849146af0f701ec2364c78e0d7c15be3c5c7868ed01d9a3ad07588a5a1db6358c7570c8a1bcc2c005460eec1baa33405950b2714ca27389338ea9148e27204d389ab1240241092b0e9911b421f04958887108e19ac000000000000000000000c30b0000000000175d60000000000218a100000000002cb00000000000038e4000000000003cff1fc7f1fcff3ff146e .empty .empty) .empty)) (.node 76 0x11761b6a485d124924944924924801221b8da6d34db69b424b2492472490000004400004000195fd (.node 75 0x10d620be44b454d90e1221441a49450edf1cbc34488484484404404000cc019981e1dd99d9d99d9959999559551550154180032ec0000cc400000025c61599 (.node 74 0x8db0f99211a3d9876c0ec524f4481c8fb8c7a17b627e48b310570ccc4908200800010822108421006418c0001ce04a5005a960601ad631ac6b18d6358c00000002d6a8317bdc100439114000fc42953f .empty .empty) .empty) (.node 77 0x2cb2d965b2cb659238dc71c8e391c6da69b4924924892482000000000000000019665 .empty .empty))) (.node 84 0x35b2db6db6c96592369b6d36da4d349a45228924824900820000000000000000197a2 (.node 81 0xae415ab2a4c5464a5614a42c1054f49c5933725984ae491d14a1219c4e58961137527224da09b293342b6e4ac4946136226884cf496412c5257c5400904935e240a4c2899612f525cc4a9495111ad23624bc896f129b25b24a5c080000000100000000000006000000000000000050000000000000000230000000000000000c40000000000000004080000000000000013401effbfeffbfe7fb96cb (.node 80 0x58b09490fc924ba461491a9155242a42c0b26928820ce460486f912822e83f547e895a824f03f3487d8fa81d763be47618d002b4a48f462290a62b0c589cac495982a9c548ca8b144b2a264a788fc9230244c47d4a7e91c8238846d000000000000000000000000000003800000000000007400000239238e38e48e38c0000000ac0000000000000e4000003feffbfef003effbf16c0 (.node 79 0x1d6e31046350cc916d44c1087b0b4a1fe83fc48410fed1f2e3d90a6491971e8e36747730f101dc43b586d6948d22d03d284af8d0a19e239106720b81297e44107a18ada1b5039005690b2413d052248cd0d99128a2c585b20a9913d826eca5791921a0a24383f48a870e0c21ac00000000000000000000000000380000000000000001d0000000000000000ac0000000000000003900000000000000011c00000000000003effbfeffbfeffbff96a2 .empty .empty) .empty) (.node 83 0xaec15c52a40541cae094bc28b85140b2c165b2ca258f4c8c88888448444444400101559595555555540002c33773733733303bbb83c00000068001e80042e173a (.node 82 0xb18164a2bb6572cac7157e2a825754b1d150b2a6654bca7c14f429b052a4afa14dd28f851e09d513f12be055ecad0155a2bf854e0aaf95562a56534c9f613d3279e56e89e593bc27724ed89d313b227424e70acd92d027324d0400000000000018000000000e1c3800f1e0088000000000068c800000f8000000250000000000000000cc00000000000000042000000091237be25f9deffbfef396ea .empty .empty) .empty)) (.node 87 0x5340af49544299850149f294021ff43fa87d78fa31f0e4fd87c10ac5155c2cf05498a6c27d23dd452708a115041ab82d013df1fb429f83f206de138618ec9e30f360d161aa820410000400400010000000002482000000000004d34c000000000079d780000000000a68a00000000000d33cc000000003e3f8fe3f8fe3f1874 (.node 86 0xbda17042d513da1e80166c2c805720a2a10e0b1b93c11cb25814ae916012b684d6c9b9136d26ae4d50afc935126983cc878a0e551dde2e8800000010400000000002cb00000f4103cf3cf3cf3ce3cf38f38e3ce38d38e3403cf00000000000071c000000000000a78fe70000009fe7fb184b (.node 85 0x15b025d62bec8036daed75b6d96cb2491c8e371b6e369348a45148904821c000000000000001980d .empty .empty) .empty) (.node 88 0x10db2ad040188648f7e25a63c9878295ed25ac463c95b115c1fce3e44b2110091ada3b006d10cfd176055907fb8cc6173c2d485a68ae42a1c3ed8004100000000000030c2c0000000000597580000000000861840000000000b2cac002fbeebefbefbefbefbeebafbaeba3f8fe3f8fe30000318ae .empty .empty)))))

private def inverseLLL : Lookup ℕ := (.node 44 0x249246db6db6d249245228945128a2914492492492400082000000000000000018dfb inverseLLLL inverseLLLR)

private def inverseLLRL : Lookup ℕ := (.node 112 0x1a1c332a51349238fd736586590a200fd33324646cd2299e030d47720d01998b30b25d04ca6972b30e458a4e3918352f645844bf415eb308260b0bcc1a4c2eda600ca9417d72cd056f0a4e1dc533fc6140b74941f2f5251a49be91943b0a67e0a96967a213e5e7000000000000000000000000000380000000000000001c0000000000000000a94800000000000003600000000000000011000000000009d37effbfeff9feffbf39e9b (.node 101 0x3ffffffffffba9555594555540004000000000000000000011bc5 (.node 95 0x32226518b96983a2d5a5790b0595e0316856c8ac995762af25424a71132f264e6310ab912ae255454787e08fbd17d42f0cb94954b24802e50a6d1442287c50d4a1918122a8e5414a1793b427504da8a0a91a8313654d8a13939e1eb24b38919137721f06014ae813c4250a40a400000000000000000000000000000001c0000000000000000e8000000000000000560000000000000001d000000000000000090000000003fdff7fdff7fdff7f9a82 (.node 92 0x298c5654a4a0f79296c515c998946f25c6494d11111111110d0cccccccc8c888884484844444000484480c8c0002642eaac000000000000208f21e19ff (.node 91 0x228a446067b0c5c1732439840088880cd0ccccccc8cc8c888440150159941de1ddddddd9dd9d9dd9d9dd9d8840000321000000219a7 (.node 90 0x5240875107f27ae41cc9ff90032a924c3c994932025583dac82a0f5e196c578842104220840108020000a0025280018c0340e7b9ce7001104e729c80005c19ce320d6b3aceb59ce0001d8ca0683a10029945 .empty .empty) .empty) (.node 94 0x4fe49a7921c205a6020a98938025c23e786bb8ffd1e423508b9e14ef26f648e067017fe2e7e5ce0b7396d5305c5c98b7116c0283a5310a0c13dd30024c88a75131e26224dc091091d523465b48a5a114a225644206f5902417fc2fbc000000000000000000000f00000001759655659659558000001c00000000000002a00000000000003800000000000003dff7c00f7fdff7ff1a72 (.node 93 0x5b60986910d17c22ed456008b616e61d608f516bc25e040545bb04ad237c46300000000000000000000318bdf17bdad7b5ed6bdad6b5ad6b5ad6b56d6adab5b56d5ad6b5a0017c5dfffc0000000000629a52 .empty .empty) .empty)) (.node 98 0x314e50eccaa98372d8e6488d069958323c6458c6b98d4319e60ccc579950304e5df0c1197792eea5a80b4016032ada62a8ab097f02d6854e8bef981c2fb45cd4bd596972f9c5c6cbfb17c12fe65dacd1597c92ece5d18b2797d22fd65e38bc21a242f5c5b34000000000000000001c3400000000000000d19000000000000004c0000000000000001ab4000000000000008400000000000000028000001ff3fcff7fcff7fdf9abe (.node 97 0xba597622d1e5734b4d158b33505e7caa817302c64689ccf419a432726414c811a15324a5e9cbcd175d2eb463e0b42967d2eae5e58a161422254e4a64b7f166622745be0b1717202e065becb761a122ea659ccb2f16f42d145124000000000000000000920820820720820800000d00000000000001b00000000000002900000000000003800000000003f7c0077fdff7fdff1ab5 (.node 96 0x1653288a6290b49140e2c324f20b6f96aa2cc65560b58966b29825570a8114a62cac4e24ce296352b864930a8d953f28104fcc98d99362c8a58508f9159d2204412882290383176583cadf903429ce6604ccd192c316e625400000000000000000000078e00000000000000380000000000000001500000000000000007000000000204080fe03f7efdfbf00000008c037fcff7fdff7c00f79a95 .empty .empty) .empty) (.node 100 0x19a13392665cd0d198d33e264a5a69b4d369a6d34248db4d269148a2924490406836d063500000040000001214d9b5c (.node 99 0x68c8d029a0833766794cdb994b3194605cbf319902faa65d0cbe17c433686618cbb991931f663c4bd117912d3a59c020000000000000000088031008318c63010000000070000002d6b56d6b5ad6b8000d801ee8000000001240bf7c00767e9afe .empty .empty) .empty))) (.node 107 0xbc49678270a4bfca059360268c4c589650fef25403cf420080010040000000000220884100080298a5290000016b52d6a000008421084210846118423084000040d03c0f000029dbb (.node 104 0x33da5fe45500f0014aa1d00ca199332f022e3c3a787530c506774ceb176f0d281978316061533986574bb9060d0afc15b4223190a2d945b0c204104108104004100100104004000000000a28a00000000001559500000000002081f00000000002baea00002fbaeb80000fc7f1fc7f1c31cb1 (.node 103 0x18dc318e64f8c4c17e3304062f8ba816b92d4a57d8d10980f2bba57c8b7895fe2c7e5048cf1189e2b5a4990104100104104004104104104104004100100004000000718600000000001244000000000001f78000002596492592490000000f1fcff3c031c78 (.node 102 0x21ddde1e1de1dd9dddd99959559595595511110d10cccccccccc8c8888848844000000000000000021c2e .empty .empty) .empty) (.node 106 0xced19d1338066bc97692c025283d14959900c1fbe3d302108421084010842008421004210842208401084210840310080314a628000001ad6b5ad000009cc000000002507c0f29d64 (.node 105 0x76e8f191d942cbc5ab8af61566297c44400001ddd9d80003377773773737737332f2ef2eeeeeaeaaeaaaaa6a6aaaa43c0f0000000000021d10 .empty .empty) .empty)) (.node 110 0x5efcbc3949f292e51e8b4393933a48618cbb4943928484b6ca431475277c71e0c2f17ba28a450a897412bb20dc4000e2598292eca4f9c9fe0c4c38786dd4db91b253a3a6d8cdb71b1536066094c06974835b05d10c9897162e665c1400000000000000000000000003800000000000007400000000269a59a5966965940000a80000000000000e4000000003fbfeffbf003bfeff1e74 (.node 109 0xb5b96952d1a6d08c2596242acc560ca2c938726b24960d6d971228aa47949c1919e216642888499ad32e1a51908428e5019763cb46018bd42bcc5b749e8904d180c2f280000000000000000000380000000000000740000000000000ac0000000036d75d75d75d74d75d75d35d74d74d35d34d3bfeffbfefc0000031e54 (.node 108 0x27584cfc92092409239247248e491c9249247238db6d36914922912003000000000000019e21 .empty .empty) .empty) (.node 111 0x7704eb29b123a7a7634e231b0e3a6a6920cfa19d33a106708cdf19cf32e46504b5f17fc288e7534cb694102cec4f54bf095802cdc55bcda617082c385204a3697b72078426c7e29ae52d8a4f3483e8c612f165e4cbd217003a5a620408102000000000000000c000000000000000120000000000000000800000000000000002e0000000000000000f00000000000000004b000001bfeffbfeffbfef9e81 .empty .empty)))) (.node 123 0x21e1ddddd9dd995999959955155555555511111110cc8cc888888848844444440000000000000000221ce (.node 118 0x2c92591c92392492cb246db8da4892492010002080400082000000000000000019ffa (.node 115 0x6fd0d711d803c3270d0e139e14383c7574e119a9937b46ef4ddc1aae3a426480e0b9ab9350a619ce089c4e38187024df19be7375e6f5ce169bef37106fa8dc21bce37006ea8dcd1b3234ca6e88ca41b78352c685c00000000000c00000000000004400000000000007df000000000000b2b000000000000e3700000003ffffffffffffffbdbfeff9fe7f9f0031ee7 (.node 114 0x3bea76dced99db03b4c7688dd29b9537247448d411a77371e6f7cd3d185533546120e82988a2cc06da0d47189336c06d1cd9f9e21371669b0cce1b3734e86c18d489a7f3c3c6a28d169b20324e68a4d3099a6311e7508d2c987e33b061e8c0f1afa35ea6bb000000080000020380000000d0000000000000000700000000000000002a0000000000000000e400000000000000047000000000000000155b9effbfeffbfeffb9ec0 (.node 113 0x1ac935e0644cd741ace35626aacd521d9f35686cbcd2f1aa834de6114bbf16e43b2869a0c3b968233f6671cec81d793a1e719ceb01c533ba475d4d1d9a56346e70dcd1a19b132d068c0d0f9a4030786050dbe99ad2ad452480000000000000000c00000000000000006c000000000048911a4488d1a34691180009c0000000000000003500000000000000010c0000001feffbf001bfeffbf9eaf .empty .empty) .empty) (.node 117 0xeef9e263bae773d245249269149249a45248a44824100245228803efffffff8000000000201c0019f92 (.node 116 0xf169dbe3c226a84e181a9d3a64694ced69bc13bca7670ea91c59383677c862108421082108420084001084210842088211042018c40000090000e681e004a4005680ad6d5a80000100011ee599069f30 .empty .empty) .empty)) (.node 121 0x2eee5d54b7b16da17e877e8ef50aa90e701b24ef11dda3790762041080010000000c6210c4200006318c600000039cd000009ce93a4e749d273a4e939ce5294a529440180e0f8f0000002a0fe (.node 120 0x1d973af8755cea39d273a2e718ce2b1c4338546e7cdd99c7536386f10d7f1b0b36785a88e2f193b2ddc5abcde99bcb30de55d010010000000c30c000000000038d3800000000006596400000000009238c000002aaa9aa9aaaa6aa69aa9aa9a6aa69a018fe3f8fe3c0000320a9 (.node 119 0x35d76badb2cb6596cb2d964b249246da492489449241048000000000000000001a065 .empty .empty) .empty) (.node 122 0x236dc71b8da6db6db69b4d269149249245248a448249249200000000000000001a165 .empty .empty))) (.node 129 0x7d44dff9e8b3c506fecf831b703b787978e51219339d47340e241e6c38ca7094f7b9ef13dda7d84f6f1e983de87ac0d8b9a5b43b47954f271e582e1e7a78f03a1d2430288650c8208a3f3a87090e51e673ca2861400002000000000000000068000000000000000386c0000000000000148000000000001a3368cda3466d19b46801a800000000000000088033fdff3fdfc005ff7a2a9 (.node 126 0xf979b4f3122667cbe3173a380450688201f2c35dc5c64a79148b18fe6e9cdf91b7b3f846d78df29b5a36ae67a8c839b54369481fcd911bb536746c40d951a8c34d45d7cfd01b1e375a5f40c7718f62e147df8fb71f6b411a7d6c000000000000000001e0000000000000000e8000000000000000560000000000000001d00000000000022448b12244891224400024000001ff7fdff7fdfc00dfa261 (.node 125 0x3e927cf8faf1f2336126c00f809af238826bf0d8d1ae0358e6e74d5e1f4c3586616cc861ac031b2615cc3616a73d8e6be0c21961631d4639ca4198b92c1a7b64d4d98c131425338c44126930ea6064f719a9f30a653e8b9193ee27464c087aa1e702c3c5b3c97b903221522b280000000000000000000000000000700000000000000003a00000000000000015800000000000000072000000000000000238000000000003f7fdff7fdff7fdffa250 (.node 124 0x2555411144111401004011040110441100000000000000001223b .empty .empty) .empty) (.node 128 0x7924f229e30391c78acf051e3b3b487e64e561ad53bfe698cee69da837b86938fbc9cbd3bda6928cf79cdd3bba52c488e9f1e391461f0c4190fd3832740cf1c1c0743727668e1f1c82377e6d10e729cd83930820ced59c9439227080e6a9be1309a5ed0f201c7038d263cc00000000000000000000000000000001c0000000000000000e0000000000000000560000000000000001c800000000000000091200000003fdff7fdff7fdff3fa294 (.node 127 0xbd81c5b2e2853b10db1ccb35ba68f4c32946138728621069a1b2419e82790651fbf41447388e612090397472d8e639cb13952727ce361a423f7671f4cdc9bf737aa5c74e309b2734728268e5298e231bc6944a7b1c5130606028000000000000000000b2cb30b30b2cc2cb00c00000000000001a00000000000002800000000000003600000000000003dfc005ff7fdff7ff2283 .empty .empty) .empty)) (.node 132 0x3d9c871d10f2214402c80110fe21f243da87950f121bc404a82c10232001435a8670ffea0353fc07a20000000100800001284a509425284814a00000002729ce5394a7294a5394e529462094c00000000020bc004fc000013fea329 (.node 131 0x7a6ce43a0ba417c7fd4ee520b5415a818d017a0aa414a8199043200d40ee7e590281eb940127e9cff89f663d567a8d0371ea63ce8788cf421db93cf272710219ec03b6a6ec503e204b412a80e9019202a40367fe0ff21fd33fd67f2c00000000000000480162800000000000000b9600000000000000468c0000000000000182f0000000000000078ec000000000000024480000fd3fcff3fcff3fcfa2e2 (.node 130 0x7f14fbb1f563ba887d50d421d543428690ff71fe7432e7f68fee9fce3fac7a3cf311f913f0c7ce4f409e333c047e24fc09cfe350e5d34f4a1aea39f650dcfa29e7e39dc7dc4f9321f93df87cd8f751e5b3e147b1000000010410400010010000400000001c700000b00000000000001900000000000002800000000000003600000000003c001e77fdff7fdff22cc .empty .empty) .empty) (.node 133 0xf5a9ed63da481cc92090402082410082090412482410082090412484884c4800000000000001125a389 .empty .empty)))))

private def inverseLLRR : Lookup ℕ := (.node 157 0x11fba3ee4eb88f9d235a3d746ec886d1b6220c43ae9d0539827214f289cad38a27114e089b7d380a392472e8f1d1c3236546aa8d1516226c1466a8bb917d226b46048bf50d7a10e4db48af11792285440e883d0f3a11941109be000000000000000000000078e1c3c70f1c3870e1c0000000000000000e0000000000000000560000000000000001c80000000000000008e037fc007fdff7fdff7aa27 (.node 146 0x23cc45408a6113c23f4455483fcf46a3a948828ed11aba26d466e8f111a125144a48908120e243d49e68af921d236a44ea8dd11b7a2e244d28ff112aa252449c89291cca3a4448c88c91f62160429e8368000000000000000100000000000b30c30c2cb30b2cb2cc2c00004500004c0000000000000840000000000000bc000003fe7f00039bfeffbf26c8 (.node 140 0x32be6390cbc98e031fa8b5cf5b9b6b32b46400c66188c2f9656891451ea0354c6214a72151029be53540000000000000000003800000000037bdef5bdeb7ad6f5bd6f7bdeb7bdef7bdeb7ad6f5bd6f7adebeffbfc0000000002a63b (.node 137 0x69f0c68a020315887a901fa01140d67e38400004040444011111001dc226200003bbbfbfbbfbb7bbbb7bbbb7bb7b77b7740030643c00000002251d (.node 136 0x2492491b8e391c6e36db6d36da6db49a69348a491241008200000000000000001a4c0 (.node 135 0x26599a65955104451044510445104451000000000000000012458 .empty .empty) .empty) (.node 139 0x248e491b8e371b6db69249249128925144a249249289249200000000000000001a5eb (.node 138 0x6e36a699654eaaa69966595551445514411000080000000000012583 .empty .empty) .empty)) (.node 143 0x817900320273fa07c0d0169cb849d683c102c9fe93ace6fe4fda1b973a8893e507d20133f44791ce691bba3f1690051f8a4f6479e908d1f0a3a146388f05070a3183f62839906e9fad418c7ea5054200f477c82f0f64a0563db68104000000000000000000000000038000000000001b6db6db6db69b6c0740000000000000ac0000000000000e4000000003fbfeff002ffbfeff267a (.node 142 0xf61204e3ef68e04fdba03d3e8e75dce7618ec3d66747d1691fa53c9875cce869cf139347e50db2a37e3f0878d4dc31c85358a6180eaa17bc456a7cd0d5f183e32c456409bc9cbf395c8d80fba1e923ac47568e7c9bec37a06ad91ae9f643cec72cce621b34331065bc00000000000000000000000e0000000000000000700000000000000002b0000000000000000e40000000000000004800000000000000ab57bfeffbfeffbfeff3a65b (.node 141 0x46b48d411bda3af46948ce91a6a33f46607c511951efe3e327d50f879ed43dd07aecebf23ac3e1075aceb71d4a3a7474a8e7b1ca7452a7d0ce6f9a9339186ff4e0a18b136a28c7cf661c32380a65a8de31966325c65491969ed03a3465f8081020008100040020000000000000000440000000000000001f0000000000000000b40000000000000003b000000000000000128000000002ffbfeffbfeffbfa649 .empty .empty) .empty) (.node 145 0x1f40468e8c8909f9f31473881d4e4b1ce734e28c51167211e46228c3517623084574889516d225a45948b9d140227d3e9c8b1cf3da27042088f7103ca107418280890a21f9b3ca67ab52ada23744ba828100c1e64426a745000000000000000000000000000386800000000000001a320000000000000098000000000000000340000000000000083060c183060c08303eff9fe7fbfeff003a6a0 (.node 144 0x94ed29c25294a66948528ca3d94a1493b90b2a50142a888f109c212d423684c9091a22f483288a90aea16a42b284f10a3a1283a9e8fe508ba10c3a6e83cce97a11441387b951bc1f6841ec83ace9f9d0a41648248e66a2f03eb082e0dc11c7f36b88120e64a0374a0e844400000000000000000003c0000000000000001d0000000000000000b00000000000000003a000000000000000124000000000000000570002ffbfeffbfeffbfefa67b .empty .empty) .empty))) (.node 152 0x3aae9a66a965594511541004451155510000000000000000128ac (.node 149 0x24df45847c31124a28945148a251452249248241008005b64b2cb6d92cb00000000000e00001a77f (.node 148 0x4a22920123ea2df48b89471029248a454e91cd005a3e445468a44f5424e849f89320200084021084290004210842128000000420004c000035aceb59d0000f7fdffffffffffffffffff890300f9bc0700002a71d (.node 147 0x25454a9e94b927225564a84932d25724c048da930d25da4544a08890d0a61e6e49629141254a4704942926924f249748d2923d233240c47929131204a36747d28a7523c24574888954d230a447477290512021fd847a88abc080020000100040020000007000000000000000054000000000000000244800000000000000c58800000000000003e00000000000000013002effbfe7f9feffba6d4 .empty .empty) .empty) (.node 151 0x25555665556559566595665955559555000000000000000012845 (.node 150 0x464e952925b2494490a8a39b69b4d36da6d34da45228944824924869b4d369a6d090000000000000100013da7dc .empty .empty) .empty)) (.node 155 0x248e492492391b6db69b6db6da6db4db69b489448249248200000000000000001a9e4 (.node 154 0x12531fff48227ceda45224944824003ffb7db6db5daeb75d6d92492491b6db680003c00000000001a97c (.node 153 0x248e471c92391c6e38db6db8db6d349a45228a449249249200000000000000001a914 .empty .empty) .empty) (.node 156 0x1192a1ff43ee86a90efa1bf42b684bd359a2dd42d887bd0ee2167439e855909d26b0458085450b1217c4294825d0309fc84d0e8a6cf949f203d2c7be4f021df73bce99e4ef79ee03596683cf779c0e2fda5f70000000000000000000000000000e00000000000001d00000000000002b00000000000003aebbebaebaebaeb9ebaebae7fdff7fdff7fc00032a15 .empty .empty)))) (.node 168 0x21dd99d999999959999999551151111110d10cccd0cc88c8c8cc884484444444000000000000000022d8a (.node 163 0x53a2a73638dc6db6da6d229144a2412482410492090412080249238c0000000000000c01ab83 (.node 160 0x133729944cd6997d4e129b553aea6c54c0293253c2a63d4a2a9845348a50548228fd5134a5f14a42937524aa45548928f351e0a68546f290151c6a27d448288d50fca1bc000000108104104104104108104104100100208208100000000900000000000001860000000000002500000000000003c000041f7fcff7ff2a7c (.node 159 0x143da8ed50baa1b142d284e5096a1213fea83a51b6a0f53f6a7ea4ea89d453a227174ff49cd536ba6d44e0e9b45355269f4d329f6d341269c4cfc9a2936326134c0297c13ec27c8506e9f553e227cb4f749edd3da27a74cb89838000000000000000001c0000000000000000e8000000000000000560000000000000001cb972e5cb972e5c397200000000000000023800001ff7fdff7fc007fdfaa49 (.node 158 0x4cb298112ff25e44bbc973141425bd4b3697ed2ea256a4a4c9459248a7aa4b5c97cd2cfa5e14b8496a92b725474f32973d2d9a5a24ae295752b0253d4a6a9e1d2a025584a3e94ad27fa4dd49ae93353b1250f4966928d26d24ac493890e121aa75f486491ed2142417480e8ff80000000000000000000000000000700000000000000003800000000000000015000000000000000070000000000000000238000000000003f7fdff7fdff7fdffaa38 .empty .empty) .empty) (.node 162 0x537aa6b14ce292d5192a229434a8654feaa2193f2a74c4d2c9a484108421004000802000000420006000000273002d6b5ab5ad6b5ad6b6ad6b5b56d5b5ab5ad6d5ad4001f37cc00000002ab1f (.node 161 0x14f329d452e4a3454e2a8ce505aa5bd356a6fb4f1499c5110d1110cd0d0d1110ccc8c8cccc888440440404404004040040000002c000000000000000007f7e2aca .empty .empty) .empty)) (.node 166 0x248db4d36db6db4db69b4d2492492292492489248249000000000000000000001acb6 (.node 165 0x26699655996559565555655556554451000000000000000012c4e (.node 164 0x14c628454d9c9a9cc884888848844448444444404444448484884848848448444484801510021ddc00000000000018c22be6 .empty .empty) .empty) (.node 167 0x2cb2d964b2371b6e38e471b8e391b49244a249249249000000000000000000001ad20 .empty .empty))) (.node 174 0x279e4f08a0153c8a76a4ece9c99387271a4b8a959d2bc25814af694c1217a70a49cc8881111a216442488090bba78d474e8635090217f3d0c81a0f1ea71e461684250409ffa40b685cceb4a6bc460a84a8101020000100000000200000000000000347000000000000001a36000000000000009d400000000000000346a00000000000001061000000007f9fe7f9fe7f9fafa1 (.node 171 0x25555655556555565555555555000010000000000000000012ecc (.node 170 0x238e471b8e39247238e491c8e391b4da4934d2449249048200000000000000001ae62 (.node 169 0x2cb259249249649248dc6db6da4d249249248a451289249200000000000000001adf8 .empty .empty) .empty) (.node 173 0x786cf061d923e2c736937222f541b07c44f5e9e0f3b1475c135c22b141867400d681c7a3414643800000000000000000035a0000000001ad6b3ad6738ce739ce738c5ef8be2f8c6317c62f7bdef7bdbe7f9fe0000000002af89 (.node 172 0x36d6ebadb6cb6592cb2471b8e371b6db69b4d269a4d2249200000000000000001af33 .empty .empty) .empty)) (.node 177 0x14622654447c88e5245249269148925144a249448249249209249449204146d800000000000006a1b05e (.node 176 0x5390a4a145728a251029e8930fa27a439888b10c1a7e0424aa7794dc289750c0a65d4c3a951527ca69d4a6a90f51f4a0214752747501a9cf010000000002070000000000005545145144d45145145144d44d35135134d44c054000069a0000000000009e700000000f9fe000000b9fe7f2ffd (.node 175 0x26e74d9296e942028b14c5493512f5a62f481c8f7940027f04d1a92e123aa622487e90793e827574c6498592fb257e4a9893853dfa60b49048e791c6a4bd46a48b913d7a5db467888d1199224142827c6c00000000800000000000000d1c0000000000000068d80000000000000274e00000000000000d1a000000000000004183060407efdfbe7efb9fe7f9fe7f9fe003afca .empty .empty) .empty) (.node 178 0x14b528d851a8a5d5453a8344ccc989d30da9205238a42d43b28304b928a95144222750aa86980008002100000014a0316c5ad8b62d8c5b160701e004a4000000d001eef7bdef7bcef7bdef7ddf7727c800159f600002b0a9 .empty .empty)))))

private def inverseLLR : Lookup ℕ := (.node 134 0x2aaaaaaaeeaaaaaaaaeaaa69555155510000000000000000123f0 inverseLLRL inverseLLRR)

private def inverseLL : Lookup ℕ := (.node 89 0x1b882d705a01349166e554cb1093af271c478091690ba28e441dc8b0933a23a044d40000044400c8c88c8888c8c8cccc88c8c88c8888c8c8ccccc000003774000003e10000000001f8fe18fe inverseLLL inverseLLR)

private def inverseLRLL : Lookup ℕ := (.node 202 0x3aae9665941104411144111441114010000000000000000013a7a (.node 191 0x2c924924b249246db6db6d3692492291249249248249251240000000000000001b5f5 (.node 185 0x238dc71c8e371b4da6934d369a4d2491449249208041048200000000000000001b37d (.node 182 0x36d76badd75bad92c92491b6da6db49a692489448041008000000000000000001b23d (.node 181 0x2492491c9239247248db6d36da6d349249248a449249048200000000000000001b1d3 (.node 180 0x266aaa655551044510445115566599a640000000000000001316b .empty .empty) .empty) (.node 184 0x248e492492391c7238dc6d36db71b6e38db48a451289248200000000000000001b313 (.node 183 0x2c8e471c92392492c8e46db6da6d2291452492491489048200000000000000001b2a9 .empty .empty) .empty)) (.node 188 0x2c925964b2391b6db69b4d26924d2492452249248249048200000000000000001b4b9 (.node 187 0x236db6d36db6db4db6db6d269a48a251249040200041008000000000000000001b450 (.node 186 0x3fffefaaaaaaaa9a66a9a555451000000000000000000000133e7 .empty .empty) .empty) (.node 190 0x1a69b6db6db71b6da69348a451289048209241208041048200000000000000001b58d (.node 189 0x2c8e471c8e371b6da49228a451489251249041248241049200000000000000001b523 .empty .empty) .empty))) (.node 197 0x3aaeebbaeeba5996559566599650441100000000000000001386c (.node 194 0x238dc6db6924d34da6934d369a4d2491249249451289249200000000000000001b730 (.node 193 0x2aaeaaa6a9a6699a66945114451155664000000000000000136c8 (.node 192 0x2c8dc6db8db71b4db69b4926924d229244a249451241008200000000000000001b65f .empty .empty) .empty) (.node 196 0x2db2491c8e371c6e36db6d2692492249249249208041008000000000000000001b801 (.node 195 0x26695666955555451144511545555451000000000000000013799 .empty .empty) .empty)) (.node 200 0x2cb2592492492472492491b8e371b49144a289249289248200000000000000001b9a3 (.node 199 0x3bbeefba95665955559566595665955000000000000000001393b (.node 198 0x111556559565595651545514455144550000000000000000138d4 .empty .empty) .empty) (.node 201 0x35b2492492371c7236db6db8db6db4db69248a491249049200000000000000001ba0e .empty .empty)))) (.node 213 0x26699a6699a669451040111545114451000000000000000013ef4 (.node 208 0x3bbeefbbfebbbfffbaeaa66945115551000000000000000013cef (.node 205 0x3bbfebbaeebbbeabbbfebba996555411000000000000000013bb5 (.node 204 0x266a9aa6aaba6a9aa555511556555555000000000000000013b4e (.node 203 0x3efbfdf6fbeff6bb5d76daed6dbadb6cb2591b69a6db491200000000000000001bae2 .empty .empty) .empty) (.node 207 0x2a695655956669565140100401100010000000000000000013c87 (.node 206 0x236dc71b8da6db492452492448249249209249248249251200000000000000001bc1d .empty .empty) .empty)) (.node 211 0x111555115551155666aaa66aaa669966400000000000000013e27 (.node 210 0x2b4a5294a52b0ad280000000000000000bdc2 (.node 209 0x2c9249248db6db6da49248a448249251249249451249251440000000000000001bd57 .empty .empty) .empty) (.node 212 0x25040100401104010000100001115566400000000000000013e8d .empty .empty))) (.node 219 0x2c925924b249247248dc6db8db6db4da49248a451289249200000000000000001c160 (.node 216 0x266a9aa6a9a66a9a66a9aa6a9aa6996500000000000000001402b (.node 215 0x26599655541104411155665996555565400000000000000013fc4 (.node 214 0x238e49248db6db6e36db6d369a492491249241208249251240000000000000001bf5b .empty .empty) .empty) (.node 218 0x15154551545114411155666a9a66a9664000000000000000140f9 (.node 217 0x25555655556659566595665401004010000000000000000014093 .empty .empty) .empty)) (.node 222 0x236934d269128a251209040208241049209041248241049240000000000000001c29a (.node 221 0x2aaaabaaa9aaaa955554555545000010000000000000000014233 (.node 220 0x266956555451155655441004410044510000000000000000141cb .empty .empty) .empty) (.node 223 0x238e46d369a6db49a69349245149229245228a491489249200000000000000001c303 .empty .empty)))))

private def inverseLRLR : Lookup ℕ := (.node 247 0x3aaa9655996555555155655441000000000000000000000014ccd (.node 236 0x2aaaabaaaaaaaaaa66a9555555114410000000000000000014855 (.node 230 0x238e491c8e371c6e36db6d369a6db4da692289449249048200000000000000001c5e5 (.node 227 0x2db2d964b2cb6592c8dc71b8da4d349a492289449249251200000000000000001c4a8 (.node 226 0x249259648e391c6e36db6d3692492292492489449249000000000000000000001c43e (.node 225 0x3bbeefba99a659566699a669565594510000000000000000143d5 .empty .empty) .empty) (.node 229 0x3baeabbaeabaaeaaaaeaa5595555955000000000000000001457d (.node 228 0x248e471c92391b4da69b48a49148a29144a241248249008200000000000000001c513 .empty .empty) .empty)) (.node 233 0x3bdeffbded2bdeff80000000000000000c71f (.node 232 0x238dc71b8db6db6db69b4d26924d349a49349249148a251200000000000000001c6b6 (.node 231 0x3aaa9a5154555545114455555655556540000000000000001464e .empty .empty) .empty) (.node 235 0x11155655945115565599a669565555654000000000000000147ee (.node 234 0x3bbfffa595666a9aa595650400004011000000000000000014786 .empty .empty) .empty))) (.node 242 0x265996555566599666aaaa5441104410000000000000000014ac9 (.node 239 0x2a6aaaa6a9a515555155551545115555400000000000000014990 (.node 238 0x248e471b6da6db4db69b48a491492249209241248249008200000000000000001c927 (.node 237 0x2c8dc71b8e36db4db69b4d26924d349a4934d269148a251200000000000000001c8bd .empty .empty) .empty) (.node 241 0x2c92491b8db6db6db6db6db6db6db491249241208241008000000000000000001ca5e (.node 240 0x265956559451155666aabbaaabbaaabb8000000000000000149f6 .empty .empty) .empty)) (.node 245 0x2555566699a66aabaaa9a65955104451000000000000000014bff (.node 244 0x3aaeaa55956515451154511555559565000000000000000014b97 (.node 243 0x26599aa6a9aa699aa699aa6945514455000000000000000014b30 .empty .empty) .empty) (.node 246 0x25555655556655565554555556669966400000000000000014c65 .empty .empty)))) (.node 258 0x15155651445515455140110401004011000000000000000015145 (.node 253 0x2a6a9aa699655956559565599aa6a9a5000000000000000014f3d (.node 250 0x25599a65445104411044510441004451000000000000000014e06 (.node 249 0x2c8e46db6da6d249a4934926924d249a493492691289251200000000000000001cd9c (.node 248 0x26699551556659955155665956659565000000000000000014d35 .empty .empty) .empty) (.node 252 0x3aaeebaaeebaaeebbaeeba5996559565000000000000000014ed5 (.node 251 0x2aaa9aa6995514455144551445555455000000000000000014e6d .empty .empty) .empty)) (.node 256 0x3ffef7fded7ffef780000000000000000d077 (.node 255 0x26599665996555566599665996654411000000000000000015010 (.node 254 0x2c92491c9249249249246db6db6d2492493492692489248000000000000000001cfa5 .empty .empty) .empty) (.node 257 0x394a52148521485200000000000000000d0de .empty .empty))) (.node 264 0x238e46db8db71b6db69b6db8da6d249a492249449289249200000000000000001d3b2 (.node 261 0x3fdff7fdef7fdfffc0000000000000000d279 (.node 260 0x2b5a5695a5695a5680000000000000000d213 (.node 259 0x266aaaaa9555554555956669555140000000000000000000151ac .empty .empty) .empty) (.node 263 0x2369b4d269a4d249a452289448241049209041248241048200000000000000001d349 (.node 262 0x236dc71b8db71b6db6dc71b8e371b49a49348944928a251200000000000000001d2e0 .empty .empty) .empty)) (.node 267 0x3fbeebaaeabbae9665955514411144110000000000000000154e8 (.node 266 0x25555551445555565555655545515565400000000000000015481 (.node 265 0x2bdaf6b5a56bfad680000000000000000d41b .empty .empty) .empty) (.node 268 0x3a6aaaa6aaba6aaba699a65956515566400000000000000015550 .empty .empty)))))

private def inverseLRL : Lookup ℕ := (.node 224 0x1b69b6db6da6db6e36db6db692492492452492448249249200000000000000001c36c inverseLRLL inverseLRLR)

private def inverseLRRL : Lookup ℕ := (.node 313 0x1820303d6154c0c1807b08d605ac1ed83c3029609ac27580f2f846074c1294af28d64f48a30945ea78f4e18c0257c0264a4c7a9ae9377a5c74b1693157ffb0194f40993d1682590484a81c100eb00c5034994922d22b34332898d0bc9faf61349de91dba38341a2835502a1fbdf7fdff7fdff7fdff (.node 281 0x3aaa9aa6aabaaa9aa699655555555455400000000000000015a88 (.node 275 0x2654451044510441104451044100445100000000000000001581c (.node 272 0x214ad2b4affb4aff80000000000000000d6e9 (.node 271 0x100001115455155666a9aa6aabbbfeff800000000000000015683 (.node 270 0x1115565555555556554411155511545100000000000000001561f .empty .empty) .empty) (.node 274 0x1004290042bda4280000000000000000d7b6 (.node 273 0x266aaba6aaaa6aaaa6aabbaeaaa6955500000000000000001574f .empty .empty) .empty)) (.node 278 0x3fbeefbaeaa66aabaaeaa65955515551000000000000000015952 (.node 277 0x2a6996669965599666996669965595550000000000000000158ea (.node 276 0x25555655556555555554555545555455400000000000000015883 .empty .empty) .empty) (.node 280 0x2bdad6b5af6bcaf680000000000000000da22 (.node 279 0x265956659555595665956659555595510000000000000000159bb .empty .empty) .empty))) (.node 287 0x25544100441114410040100401004010000000000000000015cfe (.node 284 0x248e471c8e36d34da69228a49128925144a249451240000000000000000000001dbc3 (.node 283 0x248e471b8da6d349a45228a49148a251452289448241008200000000000000001db59 (.node 282 0x3ffeaaaaeaaaaeaaa699655996555555000000000000000015af0 .empty .empty) .empty) (.node 286 0x2a6a9a66a9aa6aaba6a9aa6a9a514455000000000000000015c96 (.node 285 0x238e491c8e371b6db6db6d369a4d34da69348a451289048200000000000000001dc2d .empty .empty) .empty)) (.node 290 0x5de9bbcf779aef25de2bbc3777eeeedddcbbb57762eebddd5bba9774aee8ddcfbb9b7732ee55dc8bb8f7716ee1ddc2bb8176feededdbcbb7576e2edbddb500000001ffffffff (.node 289 0x3faeaaa5955515566595550401104000000000000000000015dcc (.node 288 0x3b5effb5ed7bfed680000000000000000dd65 .empty .empty) .empty) (.node 312 0x7ee57fe277745988980ff11fab3c2c77f0d002ff94dd889411261c6e3b8667d8cc196477fd003fd00000000 .empty .empty)))) (.node 324 0x242dc92e907320a632949558c050cfe180c819886d0e42372ce3f92e51b561a7c30e85fb0bb616846c38c47203a29f42cc8355201e352c6838ce918a26ba4643892f10ee30fc4d989710e561aa4eb98d170d1218dc9519263202a6504e6881612d62042c0818a5d143627e4632ff7fdff7fdff7fdf (.node 319 0x3e2a7c74f82dff2bfc57bff2c61efdbdc07e84fe91f1fbf727c5f2ef9f0f3ddf7d7cfab5f68bf647d00f9f674cbe5f7cb8f771e7d3dbc79d8f371e66cacd7994f2f256d4ac995db2b7674b4abc957329ee53c3c9b7766f2e1e3d3ba5770d21c5dbabb56ff6fdff7fdff7fd0 (.node 316 0x19ce339964a6c8c98f6b1d06398c7f99bdb1e065e8c80d8ee31c96372c395933326165aac5a9927327762dac5998ae31f06422c6fd916b1a7635ec6f18c330806358c51d8abb14a631cc425895310660a0c4e589b31246234c62d893b1176228c2fd881b0cc5fe2a5dd419281dfdff7fdff7fdff7f (.node 315 0x4e388f45174b0bc6192a58935f22d446e2954512ba1b4d003fd0000000000 (.node 314 0x615ac3a185cb0a7000000000000000f .empty .empty) .empty) (.node 318 0x3b8376a4edc5dcabb33766121b99d0b2fc8833115a20ac44587cb217a1f143d683930ece1d343c087a30f0e42043a283db079a1d8439f86e1081e1fcc7ed83ef075a0e641c5680306d59fec20c90c2cfc19f633bf83f507a61f441fd83b9391e0ecc1ba03fdff7fdff7fdff (.node 317 0x8313213e41e47e9905d39119f9b3e267becf4a0c333dc6798ceed9e7b3c26700cd7d9ae334c675ccd659a4334f667ccced99c332e6636cead994b30c6612cc6198332ba6510cb69d96b2f76546caa194bb294650aca0993a32367fdff7fd003fdff7 .empty .empty) .empty)) (.node 322 0x101da0c1c07e80dd017a00ecc2d8b210035feebffd807cff55fe6bfbda9fb1759fce3f7b97bb2a724da54bc934b30764bbc936891b157a244447d8b8d2ff623c444c8892fdb1f9e3e377c4efd7205ac3f67c30f7e1ef43dd97fdff6fdff7fd003 (.node 321 0x1edcbd597b0302921f93cb576dcf639f46bec97e56f5fa732c5b47adcf3a5ea73d3d7d50fc6de8fc0938a82f46de6cbe887cf0f95deccbd9180cd14d1eb8bd697df2f5e5ec4bd497a7100962cabd1679eaf395e6abcc57958f2a601145247930f1de0014043802b0015ffabfc2fdff7fdff7fdff7f (.node 320 0x13aa5fd0bf838a631482289c5638a213a9a27944ef8980f295e4a3c73775cee89fc044bd7724ed89dcf3b8e76fced95daf3ec1878eed3592bbf617e9eff824cabf527e7f2ba9f673e9e7e40fbfa030bede7d632be9f4dbe1bdff7fd003fdff7bd .empty .empty) .empty) (.node 323 0x8cb52c72276449e8935069a038c01086270239ff844677fdaf7bdf4c3e087bd70bc9f6cbe0f86e8f581eae45d18fcd17fe2e0c57d98fd1696219c33c88250e361b6c34c86591682185c09e85f50baa164c1a3817b317e303c0adf7fd003fdff7edff .empty .empty))) (.node 344 0x284d50aa9b0136128404d6f9a9b34f6690d4d59a59346a67d551ca9b7340266d49f7a11b4022800550c9f813f828304fb09cf343326a04d1d99c13e3e66eccb1987b303a83eccfd992130e28184b9f95ef292e4eb507a94b1259e38dc718971d1c5638546eaff7fdff7fdff7fd0 (.node 327 0x4c9da09b3a8e7e454c6a0913f2e749ce839811326a7394b55991140a26564c8b968b2cd663c4bf798af2f9ea7accd098312f5e5dc4fed9fd13fe2a65cfd89fbb41767decfb898f73a1a62d4cc09f5b30aa605cbfa96772faa5bc4b8897db40b65c5cb6796972d225244b157fdff7fdff7fdff7 (.node 326 0x95cf291275b49a2947119e6333c66495af267e3244657930b18ddfe93f6f958d2aa655b4a949f512f6a5534a75944d285a504ca23946739d65ddca13940b20724f949ef939d26ba7c34b9a93a325fe4b1498f92df257e4a754b4fd003fdff7fdff7e (.node 325 0x1280642547298b5f161a73054938b053e2e37c44e289bd2dee59c4a979d8f26c65b7499293051476281c86b8e4b1b625b544ff88dd11aa198c3248deb1c1619040c288bb0285f9a3f4c7e611b1a2f0beb97e051165ecf3d41dff7bdff7fd003fd .empty .empty) .empty) (.node 343 0x506d94ab1a1a365c6aa96b919aa2f345b703fd000000000000 (.node 328 0xa0d5416a759ccca9ffb3f3a666ccbd00000000000000ff .empty .empty) .empty)) (.node 347 0xa27aaa0d4f4a5a4489298752d82394452757f553da9544b6a98192c424cf4b06921e8b7aa76502095b1124228c432a8d890b7512e56389fdd2b9a388456e862907420e3a256a9853b7a42a4412837cf301e723c85448288ed0ad7fdff7fdff7fd003 (.node 346 0x14446afbd0a0a21d42428384ff0fd00000000000000 (.node 345 0x2877d0fea21757768b550eca1f7433e84ed0e9a1154326aebd00d9ac135766a84d3000000000000ff7fd .empty .empty) .empty) (.node 348 0x26e14e469b0d32151b25658a82536e25d14b7e984124623b1a34546be8d6519cacf5467e8b95151a28544c5550aa9e5520aa515542a985652aa1e8c5aa8d5408a8054ff29fa53e4a7d54d7514e54fea67931d26734c8e98d5312a5d6f7fd003fdff7fdff .empty .empty)))))

private def inverseLRRR : Lookup ℕ := (.node 372 0x59d3b3c7627ecc5d75dad7b537abd2d444b11f50f28fe4e00004000045735c000 (.node 360 0x164fee9dd93ab25b63fac6658a7b04d605ac0359cbb3dd677abfe57f5afcb746ee85dcfbba4375cae685ccab667631eccddb63b16f62f2c4e5897b10f615ac555839b6716232c14d81cb0195faebf45819aff16c9ec2dd809af375e62bc5d7880bf77dbf7fdff7fd (.node 355 0x30d161254dd57f42f005b4cc1619ab31f96110b15e999b0d960b6c0d17beb2d262a4bdb17a3db06659cc319832b0535fd8c115965ae6ca670c7d57ac2ec15e86bf7575eb1815bfb4c9d79b2f145cdebbed7bc2f6f5cceb72e9912bb35c14acd9747ae1b5bf2b1a9578531fdff7fdff7fdff7fd (.node 352 0x53155d88b91963cae3c588eb9dd7392b0ea6acb1056132c165b2eabad6faadd155c54b95676acbb56d4ad2158bade35bc0ac46b072b0a5584ab79567279b5b9cb6c13ba52cd5b38b9056cfad5d5a5eb3d96942ca9a5a4b5a970b2d7e5ab4b415659ac6058bb4b8955f2aae7fdff7fdff7fdff7 (.node 351 0x26b5543e9a51648a8884cef4a129595292a55b581a940d273a48548fe9152d3b5a68bae56a42d375a44b49568f52705a34b3117032d5159e4b1416602b76a4beb6496572c9c5ae6b29564c2ca2574f4b5568aad4d5adeb33d695accbfd003fdff7fdff7f (.node 350 0x59a8aeb2b1dac9f5898b251663aae755acb239564523255a6ab6555b2ac55566a839638a8b8a45eb1f9636ac81596cb1d160f2c0e57bd493d5522a1253dca56540aa7cd57989e5a909520fa3df4ad6b0e51e2a3bf474a8c8d18edff7fdff7fd003fd .empty .empty) .empty) (.node 354 0x5301a6e54bbed7f5306a5eb4b7e8f651dc5e4abbd9781aef25fa2c0116edadbeadb4bbbd73e2e9f5cc4bda57b02e5e5c235b55757ae565c9cb8797a7af3f5bd6b01ad72adba57ccafd95e2af225e78b6b55ac56ba5e54bc797972eea003fdff7fdff7fdf (.node 353 0x2eac5d48ba51729d69a5e10ba9d74bae875d08b5ed711ad77ae36b6a5706ad655a86b80d6e0ad105a115ad55d22b83564cac116f42d555a00a97ab2d5694ace96b76b2a5644ac995aaab1ad6165e22bb95786aee05db6bad16f82d62f7fdff7fd003fdff .empty .empty) .empty)) (.node 358 0x1f23bdb482a8ec02d883d117a0af239d7b3ca078d30489d7956eb6606f189d7e333564fecbba096325eac16ca6ded63c6e7522ca3d935474063d1576a071c1158217037d98fb2c86446c4f6b3bb06078b8ea01799b01361bcbce56dbd509f7fdff7fdff7fd00 (.node 357 0xa9f553a2d80d6e6a9d752e6a6c5312a5e4ebbd90dbb207690eca1d70c0d2638d5261686acfd761aebb1d47313164f4b2229db3b1d757ecea1d663adc7611033d8ba53d47578cad5890b0727556cac59d9ae9cae2cea299fd33c967b2c6d9d58336c60474f5d8ebafda3fdff7fdff7fdff7 (.node 356 0x3acf655abf597aa32165e374e9d914317e66d2c8798f1b17a6144bdca9d22c6757a8c44573faf5b5e2eb22d5ded396a4db49729c256f5a70f498e926523ca418e9f18d0b0d6668ae9e1d42b2c561636b818bbb0fd612ec4319c9b371fdff7fd003fdff7f .empty .empty) .empty) (.node 359 0x5785af2b6c8abbad7bbaef55daebb4575aae955d96d8b5745af715d5eb7c56cbad915b16a8cd3c4adf74f2a9e3d3b9a7334949fabbf477ce4fc59f77bdaf824ccb0ab0cbef47dd903e9f74bea37c9904d9e3355fa7a18f6a5e843d32ff7fd003fdff7fdf .empty .empty))) (.node 367 0xb1db60fad53d84baf5d5eaea87d44aaf5159bed49d479a7b94ef29d65297acd54d16952d429a0474812810501dba9d74fae985d1eba017336a785457b4ed5342a23d31aa5514a8a8ffd1233fcff3fd0022dff3 (.node 364 0x4df39ba537a69f4cda59b451c3637eda1190a71f863e7c7cc9b311f263e0c7beb41d1df236ec69d8cfd17a63d7c5d98b93682e39d46988bef16622ab479e8a8d1202d005b42b437752ecfdd9d0b3416606cbf597b8c771de63b8c736ff7fdff7fd003fdf (.node 363 0x2326c7dc8bf517d2d89c5aa89611a562a744ac8f5305ee0a559eb8be312a6250c49289671e361ed43b8ba831022206c40386c5154e3d6435e837b65ae1b4417786cb05fa0b6cd9582d5059ecb8479b8f211e263d0cd928f031d2e3a4596082af051a0aec15a82771cf6094c0e6f7fdff7fdff7fdff (.node 362 0x165460a1c11a81aec53595eaf755e98b802ca7594bb3b77446cadd930b1bb62b6c1b582c7fd003fd00000000 .empty .empty) .empty) (.node 366 0xa695523a8fa50c1a17b38de8b2d154a189690a8b14e8b9bcd361ea44d47cb46b51b2a34d45ca89b50e68afce339c754fe67134e239c33385a714cd559a8b3596709ccf299c733566f1ccf5998b3102704cc30984130026294bf2989f2ece7034b80fcff3fcff3fcff3f (.node 365 0x4b5f961b778eee25dd3bb8376d2db45b58975d2d425a04ba99c072c4258549c3b68b2c1e534ca6d94cb375a57fca5d9457687a51e4a1b9393271a6fb48318f311bb6ea8c9bf90431f5e3ddd3ec94e11ede3975b48c002ddff7fdff7fd .empty .empty) .empty)) (.node 370 0xa53f4d0a8ae5a7ea20742ca85d501a9bc14e726e7cd8fbb7d6a76c745846ae0d5bfab56d6650e739c000010334c (.node 369 0x5d5bbbd1740ee5d5ddea90951d2d365464bbad50d2a165dceba67758eeb05a83aefb5d3ea1253f4b45734d6e5fd70e99df3132ed8d3e499d7320e6245a23ae172f8a5575da0177dd010dcff7fd0 (.node 368 0x2ed6dda3bb3975beeb5dd2bb5636a8ad38da90b47f650ecf9dcc2b6b76b62d6adac7b58968c2d5bda03b32165cecb1d923b1e5664ed5a58e0b1a362fec2756f002cd9f0043f2fcff .empty .empty) .empty) (.node 371 0x2d46d38c0000000030000000 .empty .empty)))) (.node 390 0x58fbb1b563dec6b5c27b0eb5f4ebd9d6255003e50000000000 (.node 381 0x9af735aa7e9ccb8994f3e067604b95984b3dfa4d440a7f4003f4000000000 (.node 376 0x5d8d0000000000000040 (.node 375 0x1764ae585cadb9417276e46dc80b92171f6e385c4fb381647ae35d87db0f55f6ebec5657ae6f58e2e18573aac9358b6b15537a10d6f5002f5003f5 (.node 373 0x2879dd0e0004000010000000 .empty .empty) .empty) (.node 379 0x9ef72cbe7b855f29b85262649249218ed30222ae940987dc6f84a3b03e02797f26666e2bb7876291db2494c9188070fdd5f10bcdf7f70f945e77bba800000fd3f4fd3f4f (.node 378 0x1dcc3b25762efe5dd733b10760aead199233137f24c9bd9073ad466ecc82ad60b142d3f4003fc0000000 .empty .empty) .empty)) (.node 386 0x29a9d34f0000000000140000 (.node 383 0xb8396cbad7c55140000000000023400 (.node 382 0xa58f697e93f5138ac3f573e947d2fca2934462e115b53b83f6d3eb1f5870ab97698aa0d5417a7634c368724ec40008d114250f4fd3 .empty .empty) .empty) (.node 389 0x16c76a8254e30000000214000000 .empty .empty))) (.node 399 0x56a2af9b6b32d5651d9a0af4fc692cd65da413429e8dcd194a30b696a8295012ad1f5802d1d55c6a8a51c8a7d14f769c3d1c4a2df452bf9364f93e4f90000 (.node 394 0x857106b6098c19e806b00c60b94162822103fe06640c77f1efc96016bac46540b761fc5bcff66ccc2d96e42d40f93e4f9000003e40 (.node 392 0x5cee0000000000000004 (.node 391 0x5c78b9e373a6e545c98b9117176e305c58b89966f6c8ddc48b37370aec94591700004e5b9400003e .empty .empty) .empty) (.node 398 0x271747029c1d0f7e1adc33603e4000000000000 (.node 395 0x8a1537ba6ded412857f0af22bc44e99b3b0b12084410400000000000f93e4 .empty .empty) .empty)) (.node 402 0x29e8dad00000000001000002 (.node 401 0x14f069d0d1e9a400000000000000 (.node 400 0x2db05c52b4316822cfc5c17b579670eb71d69d439000002e400000 .empty .empty) .empty) (.node 403 0x5853b027600eb6954811000003240000000 .empty .empty)))))

private def inverseLRR : Lookup ℕ := (.node 349 0x162d2c2b5842aff160dabf957e2afb28e7abe95772b025600ab6f57b4ad355a051cc57aeaf3d5db2b8656caaf213f3a7aca378ad815a8ab5b565eac7d5f0a9bf525f5a955a1ab3c539ea2a5433ac114f8c9db28e12b8b5780adf95bdaa275448a86939951bf5672a855396a74eff7fdff7fdff7fdf inverseLRRL inverseLRRR)

private def inverseLR : Lookup ℕ := (.node 269 0x26699a6699a6595665955000011040110000000000000000155b8 inverseLRL inverseLRR)

private def inverseL : Lookup ℕ := (.node 179 0xa0952cc22ac5156a5e480046c5b2c96492c9259249249649238e4905d6dbadb75186200000000020009b106 inverseLL inverseLR)

private def inverseRLLL : Lookup ℕ := (.node 456 0x223ac3ad0000204000000000 (.node 426 0xa02f410a72d48269b6f1f523cac4a689a710020fa411f0000000e1384e100 (.node 417 0xb98f3492622cae494c55e0ac425a7badbd2acebb94c35000003c400000f13 (.node 410 0x902d247a400c61988851e9a3c347768ecd152e216c74581b8f7c9ef143ce7b46f54de57b3e90f13c4f13c400000 (.node 409 0x42e476d0cee18b1ae5b003c400000000000 (.node 406 0xbb1571a2baa57340000000000c50000 .empty .empty) .empty) (.node 416 0x4af4942121a263949ea936f1ed2399c95a902318be1f7c1e390b11f1a0d94151c4f13c400000003c (.node 415 0x41404000000000000000 .empty .empty) .empty)) (.node 420 0x173e2c6258940002440000000000 (.node 419 0x16722bc9573db1695c4eb594d3a0014400000003440 (.node 418 0x17522e9c4c97000000000000c400 .empty .empty) .empty) (.node 425 0x860afa49eb1ae8c0000000038400000 (.node 421 0x2eeddd280000000000440000 .empty .empty) .empty))) (.node 442 0x4e909bfb252241b43bd0000000000000c13 (.node 437 0x56970000000100000000 (.node 434 0x533fa0ef419ee845ce3a35346666c64d1499d144225b246920018400000a1384e (.node 433 0x4671a1f1294a32042041000000000038400 .empty .empty) .empty) (.node 441 0x1074e1ce41c20400000000000030 (.node 440 0x2e4b4000000000000000 .empty .empty) .empty)) (.node 452 0x57e2af455d0ab81d3e13040000000000003 (.node 451 0x149aa91cd224a39345665824a200400000c13040000 (.node 450 0x144a2423c4640000000030400000 .empty .empty) .empty) (.node 453 0x2c5258430000000000000041 .empty .empty)))) (.node 478 0xe86dce439b173411fcdd10b9fc737ce6e5cd4398671c0d6a5acc35786a96e671c6b35476a74d4d9a9334f5671ce485beeb38a66f0e6520f0c1d172e8e501c88b90ee7f9fe400003f9fe (.node 473 0x51d0a3e144aa86262a0a1e145d28424d489ec5231a44ee400003f90000000 (.node 468 0x17da26f5471685c4ff9a0c83cd2760a4de45ee03f9810000000000 (.node 467 0x22cec58d0000020400000000 (.node 457 0x22adc4f90008100000000000 .empty .empty) .empty) (.node 470 0x6266c511897b1406326c47d887b0f861eaa15d4ada85350e8a08d40ba73e00000000000fe7f9 (.node 469 0x6168a55d3a4a8b64f829ca1365a66860daa04d33226454c7098252f6a5e9612a9fc92dc24524776976517ba1c461e09dc92cb25864aca9349216a31a5f6e9ce91c7a19e42ea881107e20ccfe7f9fe7f9fe4000 .empty .empty) .empty)) (.node 476 0x1a7d359369e0ce99959b850655ec7ddc26b83d70cae27dc22b8356f96dee9c0637ff6fb0dec1bfdb7ab6f4ed705c02379f6f32df05bf9b7956ed0dd91babb74d6bccd781aeb35d000003f9fe7f9fe7f (.node 475 0x1ad835a46b8cd6f5adab57d6ae6d5b5aa7353d6ad4d509a98b52b6a42d471a8cb50b69b0d445a83b3f867cecf5d9e3b39169aaced99c2b3546686cccd96832b79fe7f9fe400003f9 (.node 474 0x664cd33998ab3116644ca79938b1fb698cca459ba328d6418c9f58f531e665cec8218ecb30163aac7118da2fc864dac9719763240648ac8ed862296c632ea6a583829895244c67d48f290d6338c5857e230fb5ef6a7714cca93c62a8a5a1484a91afe7f9fe7f9fe7f9f .empty .empty) .empty) (.node 477 0x390a8360e8e5d31ba1173e6e8c5cf3b830831ee7ddcc5b9ad72a0e555ca63948720ce7bdca1b90071a0e3d9c6337376e4ee0b1c12371d6e2ee3b9b86b70871cce1f5c3ab8af70e0e1b5c30385d6dccdc11b6e36c56d76e155b5b359f7f9fe7f9fe7f9fe4 .empty .empty))) (.node 484 0x98db3c52652cc699df13256613cc239deb3b96728d4c19e7339fa5e4ca2e964f2a865434a3f0000000000fe7f9f (.node 481 0x956323aa72a48a3913f1ffe1c1426e8a110a2613dc7fb84d4e479c75b8ac89ef0a11d25389c70b4d34a273c4ca88c5120e262ca8187bb0a6a228c44088490eae1f6c90bf9fe400003f9fe7f (.node 480 0x21bfc2aa84f1099e131425687772245d1b387a846d089a0e04194873523e9d133a1686f50a96150429584e73a39d37ba6b91b32322446c8979c99219a42b483470d4e129c1d39c374cee65dc14b8099fe7f9fe7f9fe400 (.node 479 0x6ff0de91b80b96f731ee605add351671f6e36dbe3378883e52115b7b36b37196ded5bc1b77e84a32091b8935ef6ea4dcc9b9136f174ace979b70b6c06d5ed7adaedb5cb748ae8adad6b59c83330809d293a41003f9fe7f9fe7f9f .empty .empty) .empty) (.node 483 0x9e61319250f4a0e93cb27f24f04903a941304e47fc63e9dd13c5e787c66f8cbf3aba316c61498072f325c1cbc49d3d2dce5b14b2a8c23276e30645cc8ae72c8a14ec28ee7f9fe7f9fe40000 (.node 482 0x212dc8ef8a5308ee115cae2736ce696468c8c091bd2336736ca89917b22e244e46b890291772268c8e58857109e3fc47208de11b823684ac18d6b1ac22de459b8d4115ba2c5cad28ad311ce28c44cd8a7315661e64e58855b09fe47948e13f9fe7f9fe7f9fe7 .empty .empty) .empty)) (.node 517 0x286fd085a12b54da83ad0dca0cb40f67a34f2b0000000000000fe7 (.node 516 0x282ad5129ecd3c9e6becb97a07540d67925aea9eab3d766b64d68aa6535e6693cd0faa053562685ccba9eb53d8a7a8d4a49e993d2679a4ec29e3f352269c4d129e83341a6384c33996d2e4e596ca509d7d2bca48b4913f9fe7f9fe7f9fe40 (.node 515 0x9953244238847008c2f2419d2db8f10003f90000000000 .empty .empty) .empty) (.node 520 0x12bb512654709bc92b124f045fe8999080d11aa22d43da852d506a081441a7b74f6b9fe400003f900000 .empty .empty)))))

private def inverseRLLR : Lookup ℕ := (.node 547 0x2ea35d36ba4d745ae7b5ce1b9ab7316ddedb550000a400ba400002 (.node 535 0x2e075a069000000000000000 (.node 527 0x5b2c6968d1c9a1834bc6938d081a08538f6362c641785349168eec84d655d3696958d181a27b42d691ad16d847db1b68d4d129a1ab425682ad0197c8537f639cc5a18af32dc63a4bead73253656310b0e15d72fc15f04b6f15cad3627f9fe7f9fe7f9fe4 (.node 524 0x5f30c7797ca2f565aeac5c96b8d2fa60acb55d7c62f895a40bc9d668d34d5e32bd8d77c2f525de8bcc5776d2da5d7ebaed724ae085bf6bb256d255635934b3356bcacfb58a4ba45581528d5dacbac574d2e8a5d02b9e9719d2c256acb155579aaeefe7f9fe7f9fe7f9f (.node 523 0xa841709a9f0a4f949e2944d2c5aa9948de9345197a2f6b2f57662de65bacb63563dac28a4aebaa97352e595c52b88161fac18a48eb7197132c655b6ab60d5e92a57e400003f9fe7f9fe (.node 522 0x14ae969f2e195ac0b42d6722cda573755096432c3b5866b35d6182a5c549948895cc2a4f5468a8b150329fc53c7487d5c82a215272a4d1415280a4fbb485e903d1e77f9fe7f9fe400003 .empty .empty) .empty) (.node 526 0x2d78d35ea6616c2e99652eaa57f44e9a14340d6830cb9197f32df62b35a01a04b2596746c38194cb3645a7356dd8412fa85da2bad996030ed5c5d6bd96d0ad315b10b3e191c30ea00003f9fe7f9fe7f (.node 525 0x166fd5a86468c2bd867306860c4c8657d8d5ad61c6c3517de2fa05f3abd7577f55a356f0aec55ba2a545f0cbb19518d59daafb56ced775578aadb55ceab455479fe7f9fe400003f9 .empty .empty) .empty)) (.node 530 0x1c4cd7218461088210bc212829ee4b9c95db4d81eb047607840eb72d2e5e5c9b56d071870369c93b8a46d48e251a60d6c0711ee231bdf3465690cd16196bd71164c6e225ab3b45460babc8164b56b09fe7f9fe7f9fe400 (.node 529 0x14c3eacd5b30ad155636ac5530ba5fce085bc940ca710adfadba2b22faa72b4b568bb7616f1adf8986daca7a9cadd71ba537426e74dbedaad350e6dd6db65b4fb5576e58dcf5a40d6a06d52c9a1b4d3570003f9fe7f9fe3f9f (.node 528 0xbd15ab12f41a9c2c7057d734cb68f8bd257962f0fa79eb3255b634a4683ab941782ab4aa76752a69d7d393ad0b4d469cfd21ca296d411aa9b4b169fed3b5a4a348ae7f9fe400003f9fe .empty .empty) .empty) (.node 532 0x2df6ddb9b7c76f6edcd5b89b217685acfb59e6bb5175deeb35c04b7f56f7ad9ed9d6b7ff66c2cd35976b2cd64d6ca35996b7a7655ac8758c2b165628ac35d892000be419b67f9fe7 (.node 531 0xb79d6186c18d821b0235f2ec00d7f0b7856146be45790af015dc2bb05728b6bd5caebe055bdab754efe10d413385250ff9c9dc75168df5b8608938a986b30d5a09f4731f9fe400003f9fe7f .empty .empty) .empty))) (.node 541 0xb5a56b3ac7cdd56b1b16b8ab8f57010000000000583e00 (.node 538 0x529aa27f3906889d0d4a1a351be8fbcf3e9c4142d673dce30b48f455e6f84d52a8bf50bed135409a7ff4ff29f7ceed9dbb3b6a9efced79d9f3b327084d829a07339a6fdcbc1963f367e53f48d691ef36d644a3a4fe3f8fe3f8fe3f8fe (.node 537 0x1310e6edcb02974936ca440484c94c120ae442c7f09b54e8f9c71c8768e9ce8b9cf639dd73b4e10a3e939ce00000000fe3f8fe3 (.node 536 0x39cb7266e491c8b37d09b14e209bf839036bc6d74da9747b26f38d57da5cb4a966faca963c9b2056932caa990031f25d437766ee4dd81f8fe3f8fe000000d .empty .empty) .empty) (.node 540 0x2d73dbf2b71d6df6d4c5b7ab4a3668ecc35903000000020000e2f8 (.node 539 0x58e3b0bd6dbac20d7a0ab615682ac95582b6d754fea97d52caa3f548aa4ed35ba9354cf699ad303a55f50fed44547ffe3f8fe00000000f .empty .empty) .empty)) (.node 545 0xae31525698452e78860000000000000 (.node 544 0x2a7bd4edaf6b515299d52860000000018c60000 (.node 542 0xb55d4f669ac516c0082600000000000 .empty .empty) .empty) (.node 546 0x2da8dbb1b38d620abf05a3ce900000000000001 .empty .empty)))) (.node 573 0x5cb20000000000000002 (.node 562 0x2ddd5bb6b63f66aec335740400002c900000000 (.node 555 0x29d4d1f1a5af5b72857d67d8d4f178e95bd37c8e571a222e9ad5300a000fa000fa000 (.node 553 0x2932d87fb96b5582930c67600000000000000fa (.node 552 0x2beed214a0e5598280ac5c39b951c76366da678d5b19eea0fc6908bd916e62b3421d8a930dde107b9e25a9eb52a25237e68318dc6968e2cb03e8fa3e8fa000fa0 .empty .empty) .empty) (.node 561 0xb75d6e5edc9db8600020008a0000000 (.node 556 0x16c22b6bd2f70000000000008a00 .empty .empty) .empty)) (.node 568 0x2d325a4caa4f282ea024c108ebd1d6a503c9ba918b21ee40f45888eace879cebb91b0000b2348f23c800 (.node 567 0x441e73a6e5f9c69adf7000f200000000000 (.node 563 0x5d97baf9741ae6f5cdab7d17026de5dbc70000002c900000b2 .empty .empty) .empty) (.node 572 0x5b779a8534ca62e5b73aae12aae52d4a182c800000f2000000 .empty .empty))) (.node 593 0x2be2d7250009000000000000 (.node 584 0xbb2939de78e4ed4972136be4fcc88a000000000022188e (.node 583 0x464a89c905d20b237d5200000000e200000 (.node 578 0x5bd80000000000000100 .empty .empty) .empty) (.node 590 0x147926974cd20000000000062000 (.node 589 0x1428a5234a280000062000000000 .empty .empty) .empty)) (.node 606 0x148d275dcd7600c2000000000000 (.node 599 0xa1053c327354dc7953d12ea21ec397c23080000000000c (.node 598 0x34a12000000000000000 .empty .empty) .empty) (.node 607 0x5597a97d50728154ee20004230800000000 .empty .empty)))))

private def inverseRLL : Lookup ℕ := (.node 521 0xa3af54f28e3d1b7a34f460d57fab245632abed59a2b815489460157b29b35418a7b14c8a9655139451d523a94a51fea3d548327bc4c5944d9574a96051caa32d438a8b34ec9545952028204efea009350a64c4c7f45dd51da7374b3a97992c9a58df9fe7f9fe7f9fe7f inverseRLLL inverseRLLR)

private def inverseRLRL : Lookup ℕ := (.node 698 0x1815b6066b42be39afbadd368f2d0dd808af966b00be49a6eaf9a5dceb7c9a642d6c000000000fc3f0fc (.node 637 0x13f967d056519f39014df8c5d87b92b71d6dd3d0d79f8b3c165a95c65a6df2cca4595c45000003711c401fc6 (.node 631 0x6cc8d9a5b30b6596ca6d941b25362e6c68d8c5b09b22af100000003f10000 (.node 624 0x153fe93ad0d98200000000000008 (.node 623 0x4ca22000000000000000 (.node 615 0x2630ca350000008200000000 .empty .empty) .empty) (.node 626 0xd889b06b62a6c30d841b04b4e46b16d3adac1b5026acad39da61b4e0697ece59978b2e26348bf85925b100606ebfa97f329ca0000000fc7f1fc7f (.node 625 0x14dd30265f7ea319441a7e24fa49e0980b27594dfc99592d3a45e462cbfb933aa30f4504943107c1cf31fc7f100000003f1 .empty .empty) .empty)) (.node 634 0x3df57bacf719e593f78781cecaa7804ef09dc0ffe9ff53fb37ed33975f5b403b7eb2f9c1f363c8c7d8cfb59f3ac00a00000003f1fc7f1f (.node 633 0x7cc8f951e613f117e0efea5f7b3cf279c4f349e48bc887900f169e2bbc49787ef0e1e27bc29785cf099e0f3be8c7f1fc7f10000000 (.node 632 0x77eeef91df6bbdc7756ed29d05bb9b7796ededdc5bb4372f8e591db5bb3973c8e805c8cb8c1717ae569cf0393d7272e07dbbc3774716adf4dbc8376e714edd7db3ab81c6d24e051c4bb68a6d0ada09b3d36713f1fc7f1fc7f1fc7 .empty .empty) .empty) (.node 636 0x5c40b86b6fd6dd65b95a5954622802dba29feb3e967ca497c928322badc8cf0a7d4af741f4abe057b996e12045bc18f1fc7f100000003f (.node 635 0x3c14b5b56e02c8a5906ac8357b6b98d632ac2757965ea498c98eb345e548c9abb5f726724a3496c929724ee4545595911101eeaa954b1817502aa04dc05b80972011f9cbfda7c690069f123e151bc771fc7f1fc7f1 .empty .empty) .empty))) (.node 687 0x17296c7a3f490000003100000000 (.node 659 0x2945d27a0001400000000000 (.node 639 0x2e42dc3d0000000000000110 (.node 638 0x59b6afa1588aaf5555eb1a75616aad52270000000000c77100 .empty .empty) .empty) (.node 677 0x16afa98bd2940000000000008060 (.node 660 0x29c8d32e0000000000000014 .empty .empty) .empty)) (.node 696 0x5bdad109a1d33305b14b59da15b2426718c8958192ed36836ce099a5336162dec0819452fce5f96bee57b32e395a8ab8c1707ae3659d4b3856222c23585ab39d539aa4900fc3f0fc3f0fc3f (.node 695 0x5742ae215682b935596aac155daa81550aa9f54eca98200000000000fc3f0 (.node 694 0x5556a9b9531aa4254a4a85d54da97e53eea14145fa68054d2a53d4a1a8a44ef899ed53326844c3096b1330a272fc3f0fc3f0000000 .empty .empty) .empty) (.node 697 0x16d92edd57e6afb9a192ae46824d2bda4fb39e65f2cba56c02ae0573cab0192429173f0fc3f000000000 .empty .empty)))) (.node 717 0x168b6cb6d95d2300000000000000 (.node 710 0xa649578ad2bd5c39fe53cb6aa4d254a6d950328da4f739dfb36ea02c40488054f132a07bc7d77b2ef21ddc3b228024ecd9ceabb026be2d555fc43af46bdad2d9a532ddd0fc3f0fc3f0fc3f0 (.node 701 0x7700ed3dd633b1a75d2ea81b37365e6cacea09c7eb5fc753ad6ad9debac975b2c665d543a7a754ae9b5d3f3a690000000fc3f0fc3f (.node 700 0x71e6d80dc08b8b26bfed7359282d12632ad875abd2cef0fc3f00000000000 (.node 699 0x6fc8ea65ac43a9674eacc398d4b13b6238e9c9aa4afd36036bb89730395f6a70b8f9b23b76b66dccd45afa331d6c4ed1b5a05b4d06806cffd624ac625806c1099f72bfefc3f0fc3f0fc3f00 .empty .empty) .empty) (.node 703 0x1a313e597b4cee41aeeb43f00000000000000fc (.node 702 0x1e63bc23790af1d5f733c0b755aef85cd9bc967c88e0c9ca93bd477e4e539e2fb94a6a50ef0de1e3af96906d1d1995bbbb6fd0c9559102d993f0fc3f0fc3f0000 .empty .empty) .empty)) (.node 713 0x5b03b5e76882c88d8ce0000000000c07000 (.node 712 0x2c5cd868affd56aac2c55dfb36754d2a94dc14b8236dd6ca9d98300000000cc3701c3 (.node 711 0xb73f62beae0554fa8cd521ada554aea6ef4d829fb53e6b4a952adce2b887f0fc3f0000000000 .empty .empty) .empty) (.node 716 0x167f6cd6d82e0000000001300000 .empty .empty))) (.node 730 0x5d840000000001000000 (.node 726 0x99255db6ddfca6b7e6d25a6019c91b805efbc63b1bdd37888ee81d9f3cd77b86ea31cfab9290000000f43d0f43d (.node 725 0x3c3377a0e7a5c862c0b0003d00000000000 (.node 718 0x2d9adaec000000000000000c .empty .empty) .empty) (.node 729 0x2d8c5ac9b52b684eb974bd1b895234dfc6d9329760f39dd32ba4c0000094150343d00 (.node 728 0x5919951cf191d0339f903d0000000000000 .empty .empty) .empty)) (.node 742 0x23dccf368eb91d626d3c0500000000000000e43 (.node 741 0x1e7bbc547f7ef06dcf8b7ed7f3ceec1b47ae7490e4000003900000 (.node 733 0x2ea9dc62b85b70a6d9d5b240250002500000000 .empty .empty) .empty) (.node 746 0x9ef145f67a74dd8a2f33f0a77d4eea98953436467c04094cf1ce200fba3b00e4390e40000039 .empty .empty)))))

private def inverseRLRR : Lookup ℕ := (.node 820 0x284bd0870000240000000000 (.node 781 0x60eabfd9347a92a4bf083b5ccf39910000000003e18400 (.node 764 0x5610ab9155eaa535436003100000000000c (.node 756 0x37541000000000000000 (.node 749 0x5d6db9356f26967d1330000024000002900 (.node 748 0x29e651440000000000000024 .empty .empty) .empty) (.node 763 0x149129163edb7cd34711f24ba474310000000031000 (.node 757 0x9bf137ae43ec7d97486e8a1faf3819000c431000000003 .empty .empty) .empty)) (.node 773 0xe2e9bdbd8990000000008401000 (.node 772 0xd9fec3bb48f0000031000000000 (.node 765 0x2c0757edafab5ef6bbbd627000000c431000000 .empty .empty) .empty) (.node 780 0x1cc6b9450000000021000000 .empty .empty))) (.node 793 0x28b3c2e285bd4c7295550450121000000040028 (.node 790 0x2121c23380d70139fe53f997f61088dfd63f287e1cf119f853d307d0af5d9e963c357ccef659eb33d867a8cf44de9abd277a48f20de383c520003e1f87e1f87e1 (.node 789 0x7884f0c5e10bc0977e8ef59dffbbf077a4ef7dd0436d7f840000000003e10 (.node 782 0x1de73b4076b6e5b1cb0b95d7678db4dd0238b86c8ad905c0bb72f6dfcdb39b65b65c6d58da35b3eb66c6c78d8e5b0fb1836c36d6198523085000f87e1f87e1f84 .empty .empty) .empty) (.node 792 0x27dacf979f071a0226b431840000000003a1000 (.node 791 0x2b01d555a9e5739ae2adc388c391b022fe438a86930ce6194c2f785cf0b6616b424b61187e1f84000000 .empty .empty) .empty)) (.node 815 0x45ce4000000000000000 (.node 795 0x17092aea54900000000022100000 (.node 794 0x55f40000000400000000 .empty .empty) .empty) (.node 816 0x11bca35145de0000000090000002 .empty .empty)))) (.node 868 0x2b5d59b8ad4d6612b4f5970b20d598ab145524ac1d57eaaf855b6aa5955c2a8a54f0a96551eaa70545ca87147028920000f83e0f83e0f8 (.node 859 0x45ac0000000001000000 (.node 836 0x2dc156ed00000000a0000000 (.node 833 0xadd15322994c70700000a0000a00000 (.node 821 0x2a30d4410000000000000900 .empty .empty) .empty) (.node 852 0xb33b6636c7558c9000000000c030000 (.node 850 0xb09156d6a3b540600c0300000000000 .empty .empty) .empty)) (.node 866 0xb7d56d96d4fda4e00000000c0300000 (.node 863 0x2cf459780000000000900000 (.node 862 0x2a61d4710240000000000000 .empty .empty) .empty) (.node 867 0x1702ed9fda8a0100002400000000 .empty .empty))) (.node 874 0x371484b109c1f8036a18491073a1b042ce836f07be15ab9aa8298e621d60c2407a86e665c5fb673832ce005ae1b47ef83e0f83e0f80000 (.node 871 0x367775acd669daa35136fbed8d9ad936c868acc5f19e2309f6d2eb8add5cb6246c16d641ac6adc35f44b6adaa22b6200f83e0f83e0f800 (.node 870 0x1aae36156bf4d4cda11351e69c4d369a23b3d400000000000f83e0 (.node 869 0xd3a5a1eb3f567c8cec19a033876182c1f57f9afe35f8cbe957672d94f83e0f8000000000 .empty .empty) .empty) (.node 873 0x103a1e67be417710db8db6135e878d6ec49a7bbd027808eff1ddf3a93000000000f83e0f8 (.node 872 0x1dac3a87741ce245b333451647adac5b162d023e0f800000000000 .empty .empty) .empty)) (.node 885 0x2e195bfcb7c15b361ec438786070bfe169c2b2822f0352aae4290818901ce031c39283510155f913b0a0983e0783e0f8000 (.node 884 0x2193562f8cd90bbe0a4437282bf0976086bd0e87490939fca3da00000000000f83e0f (.node 883 0xf3f1f993d0a776aea89d4dbf04793ae599c98349683e0f80000000000 .empty .empty) .empty) (.node 886 0x16e72dc5c6ba8d7b1a6a31cc384e078000000000000 .empty .empty)))))

private def inverseRLR : Lookup ℕ := (.node 747 0xa34943c6870cfda0000039000000000 inverseRLRL inverseRLRR)

private def inverseRL : Lookup ℕ := (.node 614 0x2315425f0000082000000000 inverseRLL inverseRLR)

private def inverseRRLL : Lookup ℕ := (.node 1010 0x2cddd9410000000000000050 (.node 937 0xddc5b77364d6114c11e1434228000003c188000000 (.node 919 0x155120793a6000000c8000000000 (.node 902 0x17372715c727b9250fd209c3e4e000a8000e8000000 (.node 899 0x171cad42d1d4a2e908f607bc0eda1250385d71b9d08a0b02ddce0380ea83a0e8000e80000 (.node 889 0x2e695c821800000000000000 .empty .empty) .empty) (.node 915 0x2a27d2198b250c55d0c39fe000000c832000000 (.node 914 0x10bd1c50b806c800000000000000 .empty .empty) .empty)) (.node 930 0x1cb8b7240000008800000000 (.node 921 0x58890000000000000800 (.node 920 0x2c31d79dad4f55aa10a420900000000000c8320 .empty .empty) .empty) (.node 936 0x1ff93fe70088000000000000 (.node 931 0x1fd33eb30000000000008800 .empty .empty) .empty))) (.node 978 0x2c72caa30000000440000000 (.node 946 0x1335e62a457ac100000000000000 (.node 939 0x25fa49cb0000000000000009 (.node 938 0x8fc724fa455c43086d4f6da210c308848cfee9ef2bdc97aacf045e033c0207c1f07c10000000 .empty .empty) .empty) (.node 972 0x94611b4a330c4530440000000044000 (.node 947 0x5872ace333de663d6f21410000000000003 .empty .empty) .empty)) (.node 1006 0x1f863afe5000000000000000 (.node 989 0x26b8cd620000012000000000 (.node 979 0x2e5bd9980000000000000440 .empty .empty) .empty) (.node 1007 0x2b91bfae0000000000050000 .empty .empty)))) (.node 1045 0x6eccdc3e0b7b70a6dbcd721df5352300000000000f03c0 (.node 1040 0x2c9059000000000000000060 (.node 1026 0x2359460e0000000000000006 (.node 1025 0x230243510180000000000000 (.node 1024 0x86830cce07e40b20000000060180000 .empty .empty) .empty) (.node 1039 0x2a2cc6c81800000000000000 (.node 1034 0x5daa0000400000000000 .empty .empty) .empty)) (.node 1043 0x6c86daf5b00b5956d70da99b43b53f6aead3f18792e436aa0c0056c7ab710000f03c0f03c000 (.node 1042 0x167a2fdf5fb0af095e52b670000000000000f03 (.node 1041 0x2ed8568aaeed5c6ab0c554caea551b2a6b5453701adf7dba9c0f03e0180000000 .empty .empty) .empty) (.node 1044 0x76c0ed15d5b377b6a12d3c9b743488f03c000000000000 .empty .empty))) (.node 1061 0x23fec45bc000000000000000 (.node 1058 0x82f3106dde2b7cd03c0000000000000 (.node 1057 0x10419fc2bd3f93b10b06116bdb17a5cf29dba3b7297a42efe5b4a3444000b03c0f03c0000 (.node 1046 0x6f5af0ade8eb69c782cedce439b79779151e0ddf33ab26898ddd9b6aad8500f03c0f03c00000 .empty .empty) .empty) (.node 1060 0x13422526c926921122d644147de000040701c000000 (.node 1059 0x2214c3a885c11f0e3bf475384d91d09fdabd500000000000b01c0f .empty .empty) .empty)) (.node 1073 0x1efebded7b9cf6f9eb9bd5e000000000d034000 (.node 1072 0xf2e9e1d37bc3400000000000000 (.node 1062 0x1735e452c8a10000000000000302 .empty .empty) .empty) (.node 1076 0x478b87f70f2613241918107077a0343d930000000d03400034 .empty .empty)))))

private def inverseRRLR : Lookup ℕ := (.node 1213 0xbbcb728ad39cafc0000300c00000000 (.node 1146 0x28804ef20000000220000000 (.node 1104 0x2873464f0008100000000000 (.node 1093 0x8300c1a980326e986210a060f5bff70381900000024000 (.node 1089 0x1fe3bad10000000000000009 (.node 1088 0x1cc1b9570000002400000000 .empty .empty) .empty) (.node 1095 0x492ba04b3f565894a720000000000000781 (.node 1094 0x881f25721633ca2e040000000000000 .empty .empty) .empty)) (.node 1136 0x27584e800000000000840000 (.node 1129 0x2737cddd0000000000210000 (.node 1128 0x26a549fe0000000840000000 .empty .empty) .empty) (.node 1145 0x2764ce880220000000000000 (.node 1137 0x2e8c529c0000000000000210 .empty .empty) .empty))) (.node 1197 0x2157c0450c00000000000000 (.node 1167 0x27b44f640900000000000000 (.node 1163 0x9e7733b6635c9010000240000009000 (.node 1152 0x53890000000000000020 .empty .empty) .empty) (.node 1180 0x2ddc504f0000002800000000 (.node 1168 0x28054faa0000000002400000 .empty .empty) .empty)) (.node 1206 0x5d990000004000000000 (.node 1199 0x9517277646148ba00000300c0000000 (.node 1198 0x236d43b50000000000000030 .empty .empty) .empty) (.node 1210 0xb83368ca9a3d00f0000002400000090 .empty .empty)))) (.node 1250 0x112d624a41a00000000000000301 (.node 1230 0x124e1c23b8370e00000000000000 (.node 1216 0x6eb2f461b7c346780e0000000000000 (.node 1215 0x2c3d6c7caf71ad3312c58ecacf9609ab21000000e0380e0000 (.node 1214 0x2ed7dcaa0009000000000000 .empty .empty) .empty) (.node 1218 0x35d889e8d6fe261444e85b6b1be080ac4e0000e0380e000000 (.node 1217 0x3e827cc2f52de9d378a0000000000000e03 .empty .empty) .empty)) (.node 1246 0x6e9edcfdb8fb70600a0000a00000000 (.node 1232 0x5062a0653eca7c8c12e82493b46013bea0000e0380e0000000 (.node 1231 0x2724cd9a957d25e5f18b872000000000000e038 .empty .empty) .empty) (.node 1249 0x705cdff5bd4b780a0000a0000000000 .empty .empty))) (.node 1295 0x27504dcc0000000000000104 (.node 1284 0x25d34b750010400000000000 (.node 1262 0x15ec2b48d4d20000030100000000 (.node 1251 0x2ba8d0c69c792f925dacb420000000c07010000 .empty .empty) .empty) (.node 1294 0x26ad4d290000000000001040 (.node 1285 0x260acc050001040000000000 .empty .empty) .empty)) (.node 1320 0x204840780000000000000110 (.node 1319 0x1fbebefb0000000110000000 (.node 1302 0x54cd0000000000000020 .empty .empty) .empty) (.node 1325 0x25d5c0bf0001100000000000 .empty .empty)))))

private def inverseRRL : Lookup ℕ := (.node 1077 0x25d0cacf9161223e40647eb3400034000000000 inverseRRLL inverseRRLR)

private def inverseRRRL : Lookup ℕ := (.node 1441 0x4ad40000000000000020 (.node 1382 0x1400a7cccf320000011000000001 (.node 1357 0x8aeb127220bc3ea0000014000140000 (.node 1341 0x1593aaf7d48b2000000480000000 (.node 1337 0x2a1353670000000000120000 (.node 1336 0x27afc2380048000000000000 .empty .empty) .empty) (.node 1354 0x86f90d1a15d42a20000000140001400 (.node 1342 0x56820000000000000001 .empty .empty) .empty)) (.node 1378 0x29c0d0b70000001040000000 (.node 1373 0x90c71fd63b744470000000000018060 (.node 1371 0x881507fe0e3c19b0000180600000000 .empty .empty) .empty) (.node 1381 0x4dbf1000000000000000 (.node 1379 0x2b6154210000000104000000 .empty .empty) .empty))) (.node 1390 0x704cdfd5b79b6d0000000c030000000 (.node 1387 0x2c19d7629649279e4e0c9871040000000180600 (.node 1385 0x90f121463b9c68d0001400014000000 (.node 1383 0x568c0000080000000000 .empty .empty) .empty) (.node 1389 0x1adbb45d000000000000000c (.node 1388 0x586aaf8e70dca3aaaff66225a6cb3d92af254ea51541403d4601400011000 .empty .empty) .empty)) (.node 1407 0x59250000040000000000 (.node 1406 0x2642c9ec84eaf835eb5b8f8000000000201c030 (.node 1404 0x71b0e321c2bb85200000c0300000000 .empty .empty) .empty) (.node 1440 0x4ac34000000000000000 .empty .empty)))) (.node 1493 0x8ac115421e9c28b0000880000000088 (.node 1459 0x2e79dbf70000000000820000 (.node 1452 0x52ec0000000000000002 (.node 1451 0x52dc0400000000000000 (.node 1442 0x2924d1f90000000000000810 .empty .empty) .empty) (.node 1458 0x2c9555870000000008200000 (.node 1453 0x2b3154310000000000000081 .empty .empty) .empty)) (.node 1483 0x1f553e7a0000002100000000 (.node 1476 0x1de03ade0000000840000000 (.node 1475 0x1cd7b9a20002100000000000 .empty .empty) .empty) (.node 1484 0x1f8ebebb0000000000840000 .empty .empty))) (.node 1530 0x1f61beaf0a00000000000000 (.node 1515 0x91cf232a421465c0000009000000240 (.node 1510 0x8c4b161223844380900000024000000 (.node 1499 0x8c6918262b8456b8800000000880000 .empty .empty) .empty) (.node 1528 0x1f373d8300000000000000a0 (.node 1527 0x1e94b862000a000000000000 .empty .empty) .empty)) (.node 1546 0x96b52c6a44cc7a300c0300000000000 (.node 1545 0x8a2b11ea202c31d00000000000c0300 (.node 1531 0x2003bfcf000000000000a000 .empty .empty) .empty) (.node 1550 0x2c9bd7f20000000020400000 .empty .empty)))))

private def inverseRRRR : Lookup ℕ := (.node 8743 0x2e96dd130000000000000088 (.node 5208 0x45b10000000000200000 (.node 1559 0x878b0c8a13ec2530000000000a0000a (.node 1555 0x281bcf070000008800000000 (.node 1554 0x27abcf530000084000000000 (.node 1553 0x27313fd70210000000000000 .empty .empty) .empty) (.node 1557 0x92e925924a1c9330009000000240000 (.node 1556 0x2ad2d2bc0000000000008800 .empty .empty) .empty)) (.node 1562 0x6f0b55d62574cb3b46f555eee5d565a80311b222fca9900000000fd300a02 (.node 1561 0x1274eb43d667a96d3e22eb45d584088210002040000 (.node 1560 0x9fc53d0e74dce4e0c03000000000000 .empty .empty) .empty) (.node 3472 0x44850000000000004000 .empty .empty))) (.node 7023 0x2ef05dd00000000008400000 (.node 6952 0x2e3d5c3a0000000000210000 (.node 6945 0x2d2e57080000000000084000 (.node 6944 0x1591aac7b7c80000000310000000 .empty .empty) .empty) (.node 7022 0x2ed2dd7e0000021000000000 (.node 6953 0x2eaedc8a0000000000000084 .empty .empty) .empty)) (.node 8686 0x2de85b290088000000000000 (.node 8681 0x2d375a490000000000008800 (.node 8680 0x16912ea1b7340000009800000000 .empty .empty) .empty) (.node 8687 0x2e7edcbc0000000088000000 .empty .empty)))) (.node 12155 0x241f45260a00000000000000 (.node 10463 0x2ebcdd740000002400000000 (.node 10419 0x2b3655240014000000000000 (.node 10417 0x16aa6d404d1f0000000000000901 (.node 10416 0x95df5736541b7da4000340000000000 .empty .empty) .empty) (.node 10421 0xba4771b6de25b700090000002400000 (.node 10420 0x2bc6d74c0000000000000140 .empty .empty) .empty)) (.node 12153 0x2280c4e000000000000000a0 (.node 12152 0x4fba9e43133e781383f180e000000000000 (.node 10464 0x2ee35d8f0000000000000009 .empty .empty) .empty) (.node 12154 0x4fd00000000000200000 .empty .empty))) (.node 12496 0x2edb5d9e0000000a00000000 (.node 12187 0x9cad38d6705cdd400000000a0000a00 (.node 12184 0x9b592db256fcacb0000000000a0000a (.node 12156 0x2501c8e3000000000000a000 .empty .empty) .empty) (.node 12468 0xb9d7716add9d0bf0000a0000a000000 (.node 12465 0x9f3d3e36794ceab000000a0000a0000 .empty .empty) .empty)) (.node 13890 0x57c20000000010000000 (.node 13889 0x2ba3d6b7000000000000000c (.node 13888 0x2b0438770300000000000000 .empty .empty) .empty) (.node 15624 0x37a18000000000000000 .empty .empty)))))

private def inverseRRR : Lookup ℕ := (.node 1551 0x2d34d9580000000810000000 inverseRRRL inverseRRRR)

private def inverseRR : Lookup ℕ := (.node 1326 0x261d4c1a0000000001100000 inverseRRL inverseRRR)

private def inverseR : Lookup ℕ := (.node 888 0x586d0000000000800000 inverseRL inverseRR)

private def inverse : Lookup ℕ := (.node 405 0x5c42b61b68a2cb458230000000900000224 inverseL inverseR)

private def orderedLargeL : Lookup ℕ := (.node 16147 0x14b230ce38 (.node 14899 0xb5172b0c71 (.node 14568 0x87a238 (.node 14463 0x76adf1 (.node 14275 0x5f5e0ff (.node 14258 0x98967f .empty .empty) (.node 14439 0x54c563 .empty .empty)) (.node 14557 0x43d11c (.node 14541 0x34fb5e3 .empty .empty) .empty)) (.node 14779 0x2e5bf271 (.node 14611 0x65b9aa (.node 14600 0x2a62b1c .empty .empty) (.node 14710 0x4a2cb71 .empty .empty)) (.node 14883 0x121beab471 (.node 14867 0x1cf977871 .empty .empty) .empty))) (.node 15932 0x27bc86aa (.node 15755 0x2540be3ff (.node 14936 0x108e8d71c (.node 14932 0x1a7daf1c .empty .empty) (.node 15739 0x3b9ac9ff .empty .empty)) (.node 15916 0x3f940aa (.node 15771 0x54c5638 .empty .empty) .empty)) (.node 16075 0xa5918671c (.node 16015 0x712e7ae7c71 (.node 16010 0x34fb5e38 .empty .empty) .empty) (.node 16096 0x46bd0cd0dc71 (.node 16083 0x211d1ae38 .empty .empty) .empty)))) (.node 17607 0x3287092778e38 (.node 16407 0xf85a49aaa (.node 16230 0x174876e7ff (.node 16196 0x8159b108e38 (.node 16173 0xcef5e80e38 .empty .empty) (.node 16212 0x50d80ea58e38 .empty .empty)) (.node 16383 0x677af4071c (.node 16354 0x18d5d42aa .empty .empty) .empty)) (.node 17198 0x9184e729fff (.node 17047 0xe8d4a50fff (.node 16533 0x2c36280289c71 .empty .empty) (.node 17063 0x9b386e0aaa .empty .empty)) (.node 17551 0x1ba1d901961c71 (.node 17546 0x5af3107a3fff .empty .empty) .empty))) (.node 17791 0x13bcbf936b38e38 (.node 17718 0x1f9465b8ab8e38 (.node 17690 0x21e88e (.node 17627 0x38d7ea4c67fff .empty .empty) (.node 17698 0x2386f26fc0ffff .empty .empty)) (.node 17731 0x114527a0fdd1c71 (.node 17723 0x153158e .empty .empty) .empty)) (.node 17953 0x610344c6aaa (.node 17831 0xc55f7bc23038e38 (.node 17826 0x16345785d89ffff .empty .empty) .empty) (.node 18004 0x32dcd5 (.node 17989 0xde0b6b3a763ffff .empty .empty) .empty)))))
private def orderedLargeR : Lookup ℕ := (.node 20458 0x40acd88471c (.node 19333 0x52c8c338e (.node 18701 0x25e546dd9aaaa (.node 18668 0x8ac7230489e7ffff (.node 18170 0xacb38c49ea31c71 (.node 18151 0x1fca055 .empty .empty) (.node 18651 0x7b5bad595e238e38 .empty .empty)) (.node 18684 0x56bc75e2d630fffff (.node 18676 0x3ca20afc2aaa .empty .empty) .empty)) (.node 19009 0x84746b8e (.node 18914 0x302fcfb6e8c5e38e38 (.node 18839 0x4d194c57dad638e38 .empty .empty) (.node 18932 0x17af4c4a80aaaa .empty .empty)) (.node 19325 0x13de4355 (.node 19312 0x3635c9adc5de9fffff .empty .empty) .empty))) (.node 19584 0x6bf037ae325f1c71 (.node 19423 0x12d2ad2372ed4ce38e38 (.node 19398 0x1e1de1d2517bae38e38 (.node 19356 0xc6aea155 .empty .empty) (.node 19406 0xecd8fae906aaaa .empty .empty)) (.node 19558 0x94079cd1a42aaaa (.node 19439 0xbc3ac3627d4500e38e38 .empty .empty) .empty)) (.node 19650 0x4d9c370555 (.node 19630 0x7c2d24d55 (.node 19597 0x5c84c203069aaaaa .empty .empty) .empty) (.node 20249 0x437622ccdf7b71c71 (.node 20241 0x75a4ba1d8e4b208e38e38 .empty .empty) .empty)))) (.node 22989 0x14b230ce3 (.node 22587 0x19438493bc71c (.node 21991 0x21e19e0c9bab23fffff (.node 20554 0x2a29d5c00bad271c71 (.node 20474 0x286c0752c71c .empty .empty) (.node 20993 0x211d1ae3 .empty .empty)) (.node 22558 0xd3c21bcecceda0ffffff (.node 22522 0x152d02c7e14af67fffff .empty .empty) .empty)) (.node 22844 0xfca32dc55c71c (.node 22792 0x3081a263555 (.node 22767 0x39d2f941e420aaaaa .empty .empty) .empty) (.node 22952 0x4986f45278eef458e38e38 (.node 22856 0x33bd7a038e .empty .empty) .empty))) (.node 23225 0x3dadd6acaf11c71c (.node 23160 0x1696695dbd1cc2aaaaa (.node 23008 0x2423dbc92e946aaaaa (.node 23000 0x20566c4238e .empty .empty) (.node 23024 0x9de5fc9b59c71c .empty .empty)) (.node 23204 0x62afbde1181c71c (.node 23194 0x143603a9638e .empty .empty) .empty)) (.node 23525 0xcef5e80e3 (.node 23509 0x52b7d2dcc80cd2e3ffffff (.node 23460 0x845951614014849ffffff .empty .empty) .empty) (.node 23995 0xca1c249de38e (.node 23553 0x8159b108e3 .empty .empty) .empty)))))
private def orderedLarge : Lookup ℕ := .node 18146 0xd3ed78e orderedLargeL orderedLargeR
private def inverseLargeL : Lookup ℕ := (.node 4444444444 0x3a59 (.node 77777777 0x3977 (.node 8888888 0x38e9 (.node 5555555 0x3868 (.node 3333333 0x4655 (.node 2222222 0x451b .empty .empty) (.node 4444444 0x38de .empty .empty)) (.node 7777777 0x3880 (.node 6666666 0x3914 .empty .empty) .empty)) (.node 44444444 0x3909 (.node 22222222 0x453c (.node 9999999 0x37b3 .empty .empty) (.node 33333333 0x46e8 .empty .empty)) (.node 66666666 0x3e2d (.node 55555555 0x38ce .empty .empty) .empty))) (.node 666666666 0x3e3d (.node 333333333 0x4b7e (.node 99999999 0x37c4 (.node 88888888 0x3d9c .empty .empty) (.node 222222222 0x46e3 .empty .empty)) (.node 555555555 0x5202 (.node 444444444 0x3a55 .empty .empty) .empty)) (.node 999999999 0x3d7c (.node 888888888 0x3e8b (.node 777777777 0x39bc .empty .empty) .empty) (.node 3333333333 0x4b9d (.node 2222222222 0x4a42 .empty .empty) .empty)))) (.node 222222222222 0x5949 (.node 33333333333 0x4caf (.node 8888888888 0x3ed4 (.node 6666666666 0x3fe3 (.node 5555555555 0x59ce .empty .empty) (.node 7777777777 0x3a14 .empty .empty)) (.node 22222222222 0x4b86 (.node 9999999999 0x3d8c .empty .empty) .empty)) (.node 77777777777 0x3a24 (.node 55555555555 0x5be6 (.node 44444444444 0x3ecc .empty .empty) (.node 66666666666 0x4018 .empty .empty)) (.node 99999999999 0x3f67 (.node 88888888888 0x3f14 .empty .empty) .empty))) (.node 999999999999 0x4298 (.node 666666666666 0x42a8 (.node 444444444444 0x4000 (.node 333333333333 0x4cc3 .empty .empty) (.node 555555555555 0x5c02 .empty .empty)) (.node 888888888888 0x3f2e (.node 777777777777 0x3a34 .empty .empty) .empty)) (.node 4444444444444 0x4feb (.node 3333333333333 0x5909 (.node 2222222222222 0x59d9 .empty .empty) .empty) (.node 7777777777777 0x3e90 (.node 6666666666666 0x4622 .empty .empty) .empty)))))
private def inverseLargeR : Lookup ℕ := (.node 888888888888888888 0x45a8 (.node 4444444444444444 0x593d (.node 99999999999999 0x448b (.node 66666666666666 0x48f5 (.node 22222222222222 0x5a9b (.node 9999999999999 0x432f .empty .empty) (.node 44444444444444 0x4ffb .empty .empty)) (.node 88888888888888 0x3f55 (.node 77777777777777 0x3ee1 .empty .empty) .empty)) (.node 777777777777777 0x4096 (.node 444444444444444 0x583c (.node 222222222222222 0x5dbc .empty .empty) (.node 666666666666666 0x490e .empty .empty)) (.node 999999999999999 0x44dc (.node 888888888888888 0x44c8 .empty .empty) .empty))) (.node 77777777777777777 0x4544 (.node 9999999999999999 0x4523 (.node 7777777777777777 0x4490 (.node 6666666666666666 0x49f5 .empty .empty) (.node 8888888888888888 0x4537 .empty .empty)) (.node 66666666666666666 0x4bcf (.node 44444444444444444 0x59f1 .empty .empty) .empty)) (.node 444444444444444444 0x5aa5 (.node 99999999999999999 0x45a3 (.node 88888888888888888 0x4580 .empty .empty) .empty) (.node 777777777777777777 0x46fb (.node 666666666666666666 0x4c67 .empty .empty) .empty)))) (.node 888888888888888888888 0x49e3 (.node 66666666666666666666 0x58f0 (.node 7777777777777777777 0x4c81 (.node 4444444444444444444 0x5aba (.node 999999999999999999 0x4646 .empty .empty) (.node 6666666666666666666 0x4c8e .empty .empty)) (.node 9999999999999999999 0x48ed (.node 8888888888888888888 0x48dc .empty .empty) .empty)) (.node 99999999999999999999 0x48fd (.node 88888888888888888888 0x4998 (.node 77777777777777777777 0x4f1a .empty .empty) .empty) (.node 777777777777777777777 0x504b (.node 666666666666666666666 0x59e1 .empty .empty) .empty))) (.node 888888888888888888888888 0x4bf0 (.node 9999999999999999999999 0x55e8 (.node 6666666666666666666666 0x5a79 (.node 999999999999999999999 0x4b71 .empty .empty) (.node 8888888888888888888888 0x4bc7 .empty .empty)) (.node 99999999999999999999999 0x57fb (.node 88888888888888888888888 0x4be0 .empty .empty) .empty)) (.node 9999999999999999999999999 0x5ba5 (.node 8888888888888888888888888 0x4f12 (.node 999999999999999999999999 0x581f .empty .empty) .empty) (.node 99999999999999999999999999 0x5bd6 (.node 88888888888888888888888888 0x59a9 .empty .empty) .empty)))))
private def inverseLarge : Lookup ℕ := .node 8888888888888 0x3f45 inverseLargeL inverseLargeR

/-- Count occupied positions preceding one index in a 64-bit block. -/
private def earlierSlots (mask j : ℕ) : ℕ :=
  let t := mask % (1 <<< j)
  let p := t - ((t >>> 1) &&& 0x5555555555555555)
  let q := (p &&& 0x3333333333333333) + ((p >>> 2) &&& 0x3333333333333333)
  let r := (q + (q >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((r * 0x0101010101010101) >>> 56) &&& 127

private def slot (b shift width : ℕ) : ℕ := (b >>> shift) % (1 <<< width)

/-- Store local corrections to the frontier and explicit values only when the frontier stays put. -/
private def readRow (i : ℕ) : CertificateRow :=
  let b := ordered.at (i/64)
  let j := i%64
  let w := slot b 15 4
  let floorAt k := b % 32768 + (5*k)/8 + slot b (92+k*w) w - 32
  let mask := slot b 28 64
  if mask.testBit j then
    let vw := slot b 19 5
    let dw := slot b 24 4
    let e := b >>> (92+65*w+(vw+dw)*earlierSlots mask j)
    let small := e % (1 <<< vw)
    let age := slot e vw dw
    ⟨if small=0 then orderedLarge.at i else small, floorAt (j+1), if age=0 then 0 else i-age⟩
  else ⟨floorAt j, floorAt (j+1), 0⟩

/-- Below the dense frontier, most inverse positions follow a short affine progression. -/
private def readPosition (x : ℕ) : Option ℕ :=
  if x < 1048576 then
    let b := inverse.at (x/64)
    let j := x%64
    if x < 18560 then
      let w := slot b 15 3
      let mask := slot b 18 64
      if mask.testBit j then some (slot b (82+64*w+15*earlierSlots mask j) 15)
      else some (b%32768+8*j/5+slot b (82+w*j) w - 128)
    else if b.testBit j then some (slot b (64+15*earlierSlots b j) 15)
    else none
  else
    let n := inverseLarge.at x
    if n=0 then none else some (n-1)

/-- Michael De Vlieger's table, with both lookup directions and checked range hints. -/
private def transcript : Certificate := ⟨readRow, readPosition⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked0 : (List.range' 0 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked1 : (List.range' 200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked2 : (List.range' 400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked3 : (List.range' 600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked4 : (List.range' 800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked5 : (List.range' 1000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked6 : (List.range' 1200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked7 : (List.range' 1400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked8 : (List.range' 1600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked9 : (List.range' 1800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked10 : (List.range' 2000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11 : (List.range' 2200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked12 : (List.range' 2400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked13 : (List.range' 2600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked14 : (List.range' 2800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked15 : (List.range' 3000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked16 : (List.range' 3200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked17 : (List.range' 3400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked18 : (List.range' 3600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked19 : (List.range' 3800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked20 : (List.range' 4000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked21 : (List.range' 4200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked22 : (List.range' 4400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked23 : (List.range' 4600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked24 : (List.range' 4800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked25 : (List.range' 5000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked26 : (List.range' 5200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked27 : (List.range' 5400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked28 : (List.range' 5600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked29 : (List.range' 5800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked30 : (List.range' 6000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked31 : (List.range' 6200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked32 : (List.range' 6400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked33 : (List.range' 6600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked34 : (List.range' 6800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked35 : (List.range' 7000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked36 : (List.range' 7200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked37 : (List.range' 7400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked38 : (List.range' 7600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked39 : (List.range' 7800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked40 : (List.range' 8000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked41 : (List.range' 8200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked42 : (List.range' 8400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked43 : (List.range' 8600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked44 : (List.range' 8800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked45 : (List.range' 9000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked46 : (List.range' 9200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked47 : (List.range' 9400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked48 : (List.range' 9600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked49 : (List.range' 9800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked50 : (List.range' 10000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked51 : (List.range' 10200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked52 : (List.range' 10400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked53 : (List.range' 10600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked54 : (List.range' 10800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked55 : (List.range' 11000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked56 : (List.range' 11200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked57 : (List.range' 11400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked58 : (List.range' 11600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked59 : (List.range' 11800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked60 : (List.range' 12000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked61 : (List.range' 12200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked62 : (List.range' 12400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked63 : (List.range' 12600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked64 : (List.range' 12800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked65 : (List.range' 13000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked66 : (List.range' 13200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked67 : (List.range' 13400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked68 : (List.range' 13600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked69 : (List.range' 13800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked70 : (List.range' 14000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked71 : (List.range' 14200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked72 : (List.range' 14400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked73 : (List.range' 14600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked74 : (List.range' 14800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked75 : (List.range' 15000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked76 : (List.range' 15200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked77 : (List.range' 15400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked78 : (List.range' 15600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked79 : (List.range' 15800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked80 : (List.range' 16000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked81 : (List.range' 16200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked82 : (List.range' 16400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked83 : (List.range' 16600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked84 : (List.range' 16800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked85 : (List.range' 17000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked86 : (List.range' 17200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked87 : (List.range' 17400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked88 : (List.range' 17600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked89 : (List.range' 17800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked90 : (List.range' 18000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked91 : (List.range' 18200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked92 : (List.range' 18400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked93 : (List.range' 18600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked94 : (List.range' 18800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked95 : (List.range' 19000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked96 : (List.range' 19200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked97 : (List.range' 19400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked98 : (List.range' 19600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked99 : (List.range' 19800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked100 : (List.range' 20000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked101 : (List.range' 20200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked102 : (List.range' 20400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked103 : (List.range' 20600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked104 : (List.range' 20800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked105 : (List.range' 21000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked106 : (List.range' 21200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked107 : (List.range' 21400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked108 : (List.range' 21600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked109 : (List.range' 21800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked110 : (List.range' 22000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked111 : (List.range' 22200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked112 : (List.range' 22400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked113 : (List.range' 22600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked114 : (List.range' 22800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked115 : (List.range' 23000 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked116 : (List.range' 23200 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked117 : (List.range' 23400 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked118 : (List.range' 23600 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked119 : (List.range' 23800 200).all transcript.check = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked120 : (List.range' 24000 40).all transcript.check = true := by decide +kernel

private theorem every_row (i : ℕ) (hi : i < 24040) : transcript.check i = true := by

  by_cases cut60 : i < 12000
  · by_cases cut30 : i < 6000
    · by_cases cut15 : i < 3000
      · by_cases cut7 : i < 1400
        · by_cases cut3 : i < 600
          · by_cases cut1 : i < 200
            · exact all_range_sound checked0 (by omega) (by omega)
            · by_cases cut2 : i < 400
              · exact all_range_sound checked1 (by omega) (by omega)
              · exact all_range_sound checked2 (by omega) (by omega)
          · by_cases cut5 : i < 1000
            · by_cases cut4 : i < 800
              · exact all_range_sound checked3 (by omega) (by omega)
              · exact all_range_sound checked4 (by omega) (by omega)
            · by_cases cut6 : i < 1200
              · exact all_range_sound checked5 (by omega) (by omega)
              · exact all_range_sound checked6 (by omega) (by omega)
        · by_cases cut11 : i < 2200
          · by_cases cut9 : i < 1800
            · by_cases cut8 : i < 1600
              · exact all_range_sound checked7 (by omega) (by omega)
              · exact all_range_sound checked8 (by omega) (by omega)
            · by_cases cut10 : i < 2000
              · exact all_range_sound checked9 (by omega) (by omega)
              · exact all_range_sound checked10 (by omega) (by omega)
          · by_cases cut13 : i < 2600
            · by_cases cut12 : i < 2400
              · exact all_range_sound checked11 (by omega) (by omega)
              · exact all_range_sound checked12 (by omega) (by omega)
            · by_cases cut14 : i < 2800
              · exact all_range_sound checked13 (by omega) (by omega)
              · exact all_range_sound checked14 (by omega) (by omega)
      · by_cases cut22 : i < 4400
        · by_cases cut18 : i < 3600
          · by_cases cut16 : i < 3200
            · exact all_range_sound checked15 (by omega) (by omega)
            · by_cases cut17 : i < 3400
              · exact all_range_sound checked16 (by omega) (by omega)
              · exact all_range_sound checked17 (by omega) (by omega)
          · by_cases cut20 : i < 4000
            · by_cases cut19 : i < 3800
              · exact all_range_sound checked18 (by omega) (by omega)
              · exact all_range_sound checked19 (by omega) (by omega)
            · by_cases cut21 : i < 4200
              · exact all_range_sound checked20 (by omega) (by omega)
              · exact all_range_sound checked21 (by omega) (by omega)
        · by_cases cut26 : i < 5200
          · by_cases cut24 : i < 4800
            · by_cases cut23 : i < 4600
              · exact all_range_sound checked22 (by omega) (by omega)
              · exact all_range_sound checked23 (by omega) (by omega)
            · by_cases cut25 : i < 5000
              · exact all_range_sound checked24 (by omega) (by omega)
              · exact all_range_sound checked25 (by omega) (by omega)
          · by_cases cut28 : i < 5600
            · by_cases cut27 : i < 5400
              · exact all_range_sound checked26 (by omega) (by omega)
              · exact all_range_sound checked27 (by omega) (by omega)
            · by_cases cut29 : i < 5800
              · exact all_range_sound checked28 (by omega) (by omega)
              · exact all_range_sound checked29 (by omega) (by omega)
    · by_cases cut45 : i < 9000
      · by_cases cut37 : i < 7400
        · by_cases cut33 : i < 6600
          · by_cases cut31 : i < 6200
            · exact all_range_sound checked30 (by omega) (by omega)
            · by_cases cut32 : i < 6400
              · exact all_range_sound checked31 (by omega) (by omega)
              · exact all_range_sound checked32 (by omega) (by omega)
          · by_cases cut35 : i < 7000
            · by_cases cut34 : i < 6800
              · exact all_range_sound checked33 (by omega) (by omega)
              · exact all_range_sound checked34 (by omega) (by omega)
            · by_cases cut36 : i < 7200
              · exact all_range_sound checked35 (by omega) (by omega)
              · exact all_range_sound checked36 (by omega) (by omega)
        · by_cases cut41 : i < 8200
          · by_cases cut39 : i < 7800
            · by_cases cut38 : i < 7600
              · exact all_range_sound checked37 (by omega) (by omega)
              · exact all_range_sound checked38 (by omega) (by omega)
            · by_cases cut40 : i < 8000
              · exact all_range_sound checked39 (by omega) (by omega)
              · exact all_range_sound checked40 (by omega) (by omega)
          · by_cases cut43 : i < 8600
            · by_cases cut42 : i < 8400
              · exact all_range_sound checked41 (by omega) (by omega)
              · exact all_range_sound checked42 (by omega) (by omega)
            · by_cases cut44 : i < 8800
              · exact all_range_sound checked43 (by omega) (by omega)
              · exact all_range_sound checked44 (by omega) (by omega)
      · by_cases cut52 : i < 10400
        · by_cases cut48 : i < 9600
          · by_cases cut46 : i < 9200
            · exact all_range_sound checked45 (by omega) (by omega)
            · by_cases cut47 : i < 9400
              · exact all_range_sound checked46 (by omega) (by omega)
              · exact all_range_sound checked47 (by omega) (by omega)
          · by_cases cut50 : i < 10000
            · by_cases cut49 : i < 9800
              · exact all_range_sound checked48 (by omega) (by omega)
              · exact all_range_sound checked49 (by omega) (by omega)
            · by_cases cut51 : i < 10200
              · exact all_range_sound checked50 (by omega) (by omega)
              · exact all_range_sound checked51 (by omega) (by omega)
        · by_cases cut56 : i < 11200
          · by_cases cut54 : i < 10800
            · by_cases cut53 : i < 10600
              · exact all_range_sound checked52 (by omega) (by omega)
              · exact all_range_sound checked53 (by omega) (by omega)
            · by_cases cut55 : i < 11000
              · exact all_range_sound checked54 (by omega) (by omega)
              · exact all_range_sound checked55 (by omega) (by omega)
          · by_cases cut58 : i < 11600
            · by_cases cut57 : i < 11400
              · exact all_range_sound checked56 (by omega) (by omega)
              · exact all_range_sound checked57 (by omega) (by omega)
            · by_cases cut59 : i < 11800
              · exact all_range_sound checked58 (by omega) (by omega)
              · exact all_range_sound checked59 (by omega) (by omega)
  · by_cases cut90 : i < 18000
    · by_cases cut75 : i < 15000
      · by_cases cut67 : i < 13400
        · by_cases cut63 : i < 12600
          · by_cases cut61 : i < 12200
            · exact all_range_sound checked60 (by omega) (by omega)
            · by_cases cut62 : i < 12400
              · exact all_range_sound checked61 (by omega) (by omega)
              · exact all_range_sound checked62 (by omega) (by omega)
          · by_cases cut65 : i < 13000
            · by_cases cut64 : i < 12800
              · exact all_range_sound checked63 (by omega) (by omega)
              · exact all_range_sound checked64 (by omega) (by omega)
            · by_cases cut66 : i < 13200
              · exact all_range_sound checked65 (by omega) (by omega)
              · exact all_range_sound checked66 (by omega) (by omega)
        · by_cases cut71 : i < 14200
          · by_cases cut69 : i < 13800
            · by_cases cut68 : i < 13600
              · exact all_range_sound checked67 (by omega) (by omega)
              · exact all_range_sound checked68 (by omega) (by omega)
            · by_cases cut70 : i < 14000
              · exact all_range_sound checked69 (by omega) (by omega)
              · exact all_range_sound checked70 (by omega) (by omega)
          · by_cases cut73 : i < 14600
            · by_cases cut72 : i < 14400
              · exact all_range_sound checked71 (by omega) (by omega)
              · exact all_range_sound checked72 (by omega) (by omega)
            · by_cases cut74 : i < 14800
              · exact all_range_sound checked73 (by omega) (by omega)
              · exact all_range_sound checked74 (by omega) (by omega)
      · by_cases cut82 : i < 16400
        · by_cases cut78 : i < 15600
          · by_cases cut76 : i < 15200
            · exact all_range_sound checked75 (by omega) (by omega)
            · by_cases cut77 : i < 15400
              · exact all_range_sound checked76 (by omega) (by omega)
              · exact all_range_sound checked77 (by omega) (by omega)
          · by_cases cut80 : i < 16000
            · by_cases cut79 : i < 15800
              · exact all_range_sound checked78 (by omega) (by omega)
              · exact all_range_sound checked79 (by omega) (by omega)
            · by_cases cut81 : i < 16200
              · exact all_range_sound checked80 (by omega) (by omega)
              · exact all_range_sound checked81 (by omega) (by omega)
        · by_cases cut86 : i < 17200
          · by_cases cut84 : i < 16800
            · by_cases cut83 : i < 16600
              · exact all_range_sound checked82 (by omega) (by omega)
              · exact all_range_sound checked83 (by omega) (by omega)
            · by_cases cut85 : i < 17000
              · exact all_range_sound checked84 (by omega) (by omega)
              · exact all_range_sound checked85 (by omega) (by omega)
          · by_cases cut88 : i < 17600
            · by_cases cut87 : i < 17400
              · exact all_range_sound checked86 (by omega) (by omega)
              · exact all_range_sound checked87 (by omega) (by omega)
            · by_cases cut89 : i < 17800
              · exact all_range_sound checked88 (by omega) (by omega)
              · exact all_range_sound checked89 (by omega) (by omega)
    · by_cases cut105 : i < 21000
      · by_cases cut97 : i < 19400
        · by_cases cut93 : i < 18600
          · by_cases cut91 : i < 18200
            · exact all_range_sound checked90 (by omega) (by omega)
            · by_cases cut92 : i < 18400
              · exact all_range_sound checked91 (by omega) (by omega)
              · exact all_range_sound checked92 (by omega) (by omega)
          · by_cases cut95 : i < 19000
            · by_cases cut94 : i < 18800
              · exact all_range_sound checked93 (by omega) (by omega)
              · exact all_range_sound checked94 (by omega) (by omega)
            · by_cases cut96 : i < 19200
              · exact all_range_sound checked95 (by omega) (by omega)
              · exact all_range_sound checked96 (by omega) (by omega)
        · by_cases cut101 : i < 20200
          · by_cases cut99 : i < 19800
            · by_cases cut98 : i < 19600
              · exact all_range_sound checked97 (by omega) (by omega)
              · exact all_range_sound checked98 (by omega) (by omega)
            · by_cases cut100 : i < 20000
              · exact all_range_sound checked99 (by omega) (by omega)
              · exact all_range_sound checked100 (by omega) (by omega)
          · by_cases cut103 : i < 20600
            · by_cases cut102 : i < 20400
              · exact all_range_sound checked101 (by omega) (by omega)
              · exact all_range_sound checked102 (by omega) (by omega)
            · by_cases cut104 : i < 20800
              · exact all_range_sound checked103 (by omega) (by omega)
              · exact all_range_sound checked104 (by omega) (by omega)
      · by_cases cut113 : i < 22600
        · by_cases cut109 : i < 21800
          · by_cases cut107 : i < 21400
            · by_cases cut106 : i < 21200
              · exact all_range_sound checked105 (by omega) (by omega)
              · exact all_range_sound checked106 (by omega) (by omega)
            · by_cases cut108 : i < 21600
              · exact all_range_sound checked107 (by omega) (by omega)
              · exact all_range_sound checked108 (by omega) (by omega)
          · by_cases cut111 : i < 22200
            · by_cases cut110 : i < 22000
              · exact all_range_sound checked109 (by omega) (by omega)
              · exact all_range_sound checked110 (by omega) (by omega)
            · by_cases cut112 : i < 22400
              · exact all_range_sound checked111 (by omega) (by omega)
              · exact all_range_sound checked112 (by omega) (by omega)
        · by_cases cut117 : i < 23400
          · by_cases cut115 : i < 23000
            · by_cases cut114 : i < 22800
              · exact all_range_sound checked113 (by omega) (by omega)
              · exact all_range_sound checked114 (by omega) (by omega)
            · by_cases cut116 : i < 23200
              · exact all_range_sound checked115 (by omega) (by omega)
              · exact all_range_sound checked116 (by omega) (by omega)
          · by_cases cut119 : i < 23800
            · by_cases cut118 : i < 23600
              · exact all_range_sound checked117 (by omega) (by omega)
              · exact all_range_sound checked118 (by omega) (by omega)
            · by_cases cut120 : i < 24000
              · exact all_range_sound checked119 (by omega) (by omega)
              · exact all_range_sound checked120 (by omega) (by omega)


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem result : ∃ n : ℕ, {k : ℕ | Adm (terms n) k} = ∅ := by
  have base : transcript.Correct 0 :=
    Certificate.correct_initial
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have final := Certificate.correct_through base every_row
  have h1 : (transcript.row 24041).value = 18592 := by decide +kernel
  have h2 : (transcript.row 24040).value = 23674 := by decide +kernel
  have mem : 0 ∈ transcript.history 24040 :=
    Certificate.mem_history.mpr ⟨0, by decide, by decide +kernel⟩
  refine ⟨24040, ?_⟩
  rw [final.exactTerms, show (24040 : ℕ) + 2 = (24040 + 1) + 1 by decide,
    transcript.history_succ, transcript.history_succ, h1, h2]
  exact forbidden_terminal _ mem

end A365625Replay

theorem OMA.solution : type_of% @OMA.S_oeis_a365625.main :=
  A365625Replay.result
