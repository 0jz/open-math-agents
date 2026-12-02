import OMAReductions.R_oeis_a167790_R1

open OMA.S_oeis_a167790

/-- Above 382, a number in our sieve range is prime precisely when coprime to 382!. -/
private def fac : ℕ := 1373817050823815649570746947716664073182055821939197447771542759695263579172443236471596634012191168895454558694830626610958997680623621771850364370087928520106027754932600178808745186558675333674600732640173238824615305793005947923959838989623086134388374030949983510191091469067200229710164440685072142734555276566766670422802877179033204732353833426241774365162741037207062836433750226823913882111151756546121702135824410409569651268291574113502291621376078936111085858441936659769302126430235632643695148484288057193547522138579391584386056303486465427646827641242754629583552962954377005267553443256268301215975504141179204010100252675807436684986660052404141430888074675890584415165271973298283582561457067991892128725729280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 10000 in
private theorem fac_eq : Nat.factorial 382 = fac := by decide +kernel

private def smallPrime (v : ℕ) : Bool :=
  if v ≤ 382 then decide v.Prime else v.gcd fac == 1

private theorem smallPrime_spec (v : ℕ) (hu : v < 145268) : smallPrime v = true ↔ v.Prime := by
  by_cases hs : v ≤ 382
  · simp [smallPrime, hs]
  simp only [smallPrime, if_neg hs, beq_iff_eq]
  constructor
  · intro hg
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro m hm hr hdiv
    have hroot : v.sqrt < 383 := Nat.sqrt_lt'.mpr (by omega)
    have hd : m ∣ Nat.factorial 382 := Nat.dvd_factorial (by omega) (by omega)
    rw [fac_eq] at hd
    have h := Nat.dvd_gcd hdiv hd
    rw [hg] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  · intro hp
    change v.Coprime fac
    rw [← fac_eq, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    exact hs

/-- The state just before examining integer v. -/
private noncomputable def reading (v : ℕ) : ℕ × ℕ :=
  (Nat.count Nat.Prime v, primePrefixSum (Nat.count Nat.Prime v))

private def addEntry (v : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if smallPrime v then (s.1 + 1, s.2 + v) else s

private theorem state_next (v : ℕ) (hv : v < 145268) :
    reading (v+1) = addEntry v (reading v) := by
  by_cases hp : v.Prime
  · have hn : prime (Nat.count Nat.Prime v + 1) = v := by
      simpa only [prime, Nat.add_sub_cancel] using Nat.nth_count hp
    have hyes := (smallPrime_spec v hv).mpr hp
    simp [reading, addEntry, hyes, Nat.count_succ, hp, primePrefixSum, Finset.sum_range_succ, hn]
  · have hno : smallPrime v = false := by
      cases h : smallPrime v
      · rfl
      · exact (hp ((smallPrime_spec v hv).mp h)).elim
    simp [reading, addEntry, hno, Nat.count_succ, hp]

private def scanBlock (lo : ℕ) (s : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => s
  | k+1 => addEntry (lo+k) (scanBlock lo s k)

private theorem block_correct {lo : ℕ} {s : ℕ × ℕ} (h : reading lo = s) (k : ℕ) :
    lo + k ≤ 145268 → reading (lo+k) = scanBlock lo s k := by
  induction k with
  | zero => intro _; exact h
  | succ k ih =>
    intro hlim
    change reading ((lo+k)+1) = addEntry (lo+k) (scanBlock lo s k)
    rw [state_next _ (by omega), ih (by omega)]

private theorem checkpoint {lo : ℕ} {s s' : ℕ × ℕ}
    (h : reading lo = s) (width : ℕ) (hu : lo + width ≤ 145268)
    (hc : scanBlock lo s width = s') : reading (lo+width) = s' :=
  (block_correct h width hu).trans hc

private def hasWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k

private theorem useWitness {n p before x k total : ℕ} (hp : p.Prime)
    (hi : reading p = (n-1,before)) (hs : reading x = (k,total))
    (hk : 1 ≤ k) (hd : p ∣ total) (hlt : p < total) : hasWitness n := by
  have hc : Nat.count Nat.Prime p = n-1 := congrArg Prod.fst hi
  have hpval : prime n = p := by
    unfold prime
    rw [← hc]
    exact Nat.nth_count hp
  have hc' : Nat.count Nat.Prime x = k := congrArg Prod.fst hs
  have hsum : primePrefixSum (Nat.count Nat.Prime x) = total := congrArg Prod.snd hs
  rw [hc'] at hsum
  refine ⟨k, hk, ?_, ?_⟩ <;> rw [hpval, hsum]
  · exact hd
  · exact hlt

private theorem c0 : reading 0 = (0,0) := by simp [reading, primePrefixSum]
private theorem c2 : reading 2 = (0,0) := checkpoint c0 2 (by decide) (by decide +kernel)
private theorem c3 : reading 3 = (1,2) := checkpoint c2 1 (by decide) (by decide +kernel)
private theorem c5 : reading 5 = (2,5) := checkpoint c3 2 (by decide) (by decide +kernel)
private theorem c6 : reading 6 = (3,10) := checkpoint c5 1 (by decide) (by decide +kernel)
private theorem c7 : reading 7 = (3,10) := checkpoint c6 1 (by decide) (by decide +kernel)
private theorem c11 : reading 11 = (4,17) := checkpoint c7 4 (by decide) (by decide +kernel)
private theorem c12 : reading 12 = (5,28) := checkpoint c11 1 (by decide) (by decide +kernel)
private theorem c13 : reading 13 = (5,28) := checkpoint c12 1 (by decide) (by decide +kernel)
private theorem c17 : reading 17 = (6,41) := checkpoint c13 4 (by decide) (by decide +kernel)
private theorem c18 : reading 18 = (7,58) := checkpoint c17 1 (by decide) (by decide +kernel)
private theorem c19 : reading 19 = (7,58) := checkpoint c18 1 (by decide) (by decide +kernel)
private theorem c20 : reading 20 = (8,77) := checkpoint c19 1 (by decide) (by decide +kernel)
private theorem c23 : reading 23 = (8,77) := checkpoint c20 3 (by decide) (by decide +kernel)
private theorem c29 : reading 29 = (9,100) := checkpoint c23 6 (by decide) (by decide +kernel)
private theorem c30 : reading 30 = (10,129) := checkpoint c29 1 (by decide) (by decide +kernel)
private theorem c31 : reading 31 = (10,129) := checkpoint c30 1 (by decide) (by decide +kernel)
private theorem c37 : reading 37 = (11,160) := checkpoint c31 6 (by decide) (by decide +kernel)
private theorem c41 : reading 41 = (12,197) := checkpoint c37 4 (by decide) (by decide +kernel)
private theorem c42 : reading 42 = (13,238) := checkpoint c41 1 (by decide) (by decide +kernel)
private theorem c43 : reading 43 = (13,238) := checkpoint c42 1 (by decide) (by decide +kernel)
private theorem c47 : reading 47 = (14,281) := checkpoint c43 4 (by decide) (by decide +kernel)
private theorem c48 : reading 48 = (15,328) := checkpoint c47 1 (by decide) (by decide +kernel)
private theorem c53 : reading 53 = (15,328) := checkpoint c48 5 (by decide) (by decide +kernel)
private theorem c54 : reading 54 = (16,381) := checkpoint c53 1 (by decide) (by decide +kernel)
private theorem c59 : reading 59 = (16,381) := checkpoint c54 5 (by decide) (by decide +kernel)
private theorem c61 : reading 61 = (17,440) := checkpoint c59 2 (by decide) (by decide +kernel)
private theorem c62 : reading 62 = (18,501) := checkpoint c61 1 (by decide) (by decide +kernel)
private theorem c67 : reading 67 = (18,501) := checkpoint c62 5 (by decide) (by decide +kernel)
private theorem c68 : reading 68 = (19,568) := checkpoint c67 1 (by decide) (by decide +kernel)
private theorem c71 : reading 71 = (19,568) := checkpoint c68 3 (by decide) (by decide +kernel)
private theorem c73 : reading 73 = (20,639) := checkpoint c71 2 (by decide) (by decide +kernel)
private theorem c74 : reading 74 = (21,712) := checkpoint c73 1 (by decide) (by decide +kernel)
private theorem c79 : reading 79 = (21,712) := checkpoint c74 5 (by decide) (by decide +kernel)
private theorem c80 : reading 80 = (22,791) := checkpoint c79 1 (by decide) (by decide +kernel)
private theorem c83 : reading 83 = (22,791) := checkpoint c80 3 (by decide) (by decide +kernel)
private theorem c84 : reading 84 = (23,874) := checkpoint c83 1 (by decide) (by decide +kernel)
private theorem c89 : reading 89 = (23,874) := checkpoint c84 5 (by decide) (by decide +kernel)
private theorem c90 : reading 90 = (24,963) := checkpoint c89 1 (by decide) (by decide +kernel)
private theorem c97 : reading 97 = (24,963) := checkpoint c90 7 (by decide) (by decide +kernel)
private theorem c98 : reading 98 = (25,1060) := checkpoint c97 1 (by decide) (by decide +kernel)
private theorem c101 : reading 101 = (25,1060) := checkpoint c98 3 (by decide) (by decide +kernel)
private theorem c103 : reading 103 = (26,1161) := checkpoint c101 2 (by decide) (by decide +kernel)
private theorem c104 : reading 104 = (27,1264) := checkpoint c103 1 (by decide) (by decide +kernel)
private theorem c107 : reading 107 = (27,1264) := checkpoint c104 3 (by decide) (by decide +kernel)
private theorem c108 : reading 108 = (28,1371) := checkpoint c107 1 (by decide) (by decide +kernel)
private theorem c109 : reading 109 = (28,1371) := checkpoint c108 1 (by decide) (by decide +kernel)
private theorem c110 : reading 110 = (29,1480) := checkpoint c109 1 (by decide) (by decide +kernel)
private theorem c113 : reading 113 = (29,1480) := checkpoint c110 3 (by decide) (by decide +kernel)
private theorem c114 : reading 114 = (30,1593) := checkpoint c113 1 (by decide) (by decide +kernel)
private theorem c127 : reading 127 = (30,1593) := checkpoint c114 13 (by decide) (by decide +kernel)
private theorem c131 : reading 131 = (31,1720) := checkpoint c127 4 (by decide) (by decide +kernel)
private theorem c132 : reading 132 = (32,1851) := checkpoint c131 1 (by decide) (by decide +kernel)
private theorem c137 : reading 137 = (32,1851) := checkpoint c132 5 (by decide) (by decide +kernel)
private theorem c139 : reading 139 = (33,1988) := checkpoint c137 2 (by decide) (by decide +kernel)
private theorem c140 : reading 140 = (34,2127) := checkpoint c139 1 (by decide) (by decide +kernel)
private theorem c149 : reading 149 = (34,2127) := checkpoint c140 9 (by decide) (by decide +kernel)
private theorem c150 : reading 150 = (35,2276) := checkpoint c149 1 (by decide) (by decide +kernel)
private theorem c151 : reading 151 = (35,2276) := checkpoint c150 1 (by decide) (by decide +kernel)
private theorem c152 : reading 152 = (36,2427) := checkpoint c151 1 (by decide) (by decide +kernel)
private theorem c157 : reading 157 = (36,2427) := checkpoint c152 5 (by decide) (by decide +kernel)
private theorem c163 : reading 163 = (37,2584) := checkpoint c157 6 (by decide) (by decide +kernel)
private theorem c164 : reading 164 = (38,2747) := checkpoint c163 1 (by decide) (by decide +kernel)
private theorem c167 : reading 167 = (38,2747) := checkpoint c164 3 (by decide) (by decide +kernel)
private theorem c168 : reading 168 = (39,2914) := checkpoint c167 1 (by decide) (by decide +kernel)
private theorem c173 : reading 173 = (39,2914) := checkpoint c168 5 (by decide) (by decide +kernel)
private theorem c179 : reading 179 = (40,3087) := checkpoint c173 6 (by decide) (by decide +kernel)
private theorem c181 : reading 181 = (41,3266) := checkpoint c179 2 (by decide) (by decide +kernel)
private theorem c182 : reading 182 = (42,3447) := checkpoint c181 1 (by decide) (by decide +kernel)
private theorem c191 : reading 191 = (42,3447) := checkpoint c182 9 (by decide) (by decide +kernel)
private theorem c193 : reading 193 = (43,3638) := checkpoint c191 2 (by decide) (by decide +kernel)
private theorem c194 : reading 194 = (44,3831) := checkpoint c193 1 (by decide) (by decide +kernel)
private theorem c197 : reading 197 = (44,3831) := checkpoint c194 3 (by decide) (by decide +kernel)
private theorem c199 : reading 199 = (45,4028) := checkpoint c197 2 (by decide) (by decide +kernel)
private theorem c200 : reading 200 = (46,4227) := checkpoint c199 1 (by decide) (by decide +kernel)
private theorem c211 : reading 211 = (46,4227) := checkpoint c200 11 (by decide) (by decide +kernel)
private theorem c212 : reading 212 = (47,4438) := checkpoint c211 1 (by decide) (by decide +kernel)
private theorem c223 : reading 223 = (47,4438) := checkpoint c212 11 (by decide) (by decide +kernel)
private theorem c227 : reading 227 = (48,4661) := checkpoint c223 4 (by decide) (by decide +kernel)
private theorem c228 : reading 228 = (49,4888) := checkpoint c227 1 (by decide) (by decide +kernel)
private theorem c229 : reading 229 = (49,4888) := checkpoint c228 1 (by decide) (by decide +kernel)
private theorem c233 : reading 233 = (50,5117) := checkpoint c229 4 (by decide) (by decide +kernel)
private theorem c239 : reading 239 = (51,5350) := checkpoint c233 6 (by decide) (by decide +kernel)
private theorem c241 : reading 241 = (52,5589) := checkpoint c239 2 (by decide) (by decide +kernel)
private theorem c251 : reading 251 = (53,5830) := checkpoint c241 10 (by decide) (by decide +kernel)
private theorem c252 : reading 252 = (54,6081) := checkpoint c251 1 (by decide) (by decide +kernel)
private theorem c257 : reading 257 = (54,6081) := checkpoint c252 5 (by decide) (by decide +kernel)
private theorem c258 : reading 258 = (55,6338) := checkpoint c257 1 (by decide) (by decide +kernel)
private theorem c263 : reading 263 = (55,6338) := checkpoint c258 5 (by decide) (by decide +kernel)
private theorem c269 : reading 269 = (56,6601) := checkpoint c263 6 (by decide) (by decide +kernel)
private theorem c270 : reading 270 = (57,6870) := checkpoint c269 1 (by decide) (by decide +kernel)
private theorem c271 : reading 271 = (57,6870) := checkpoint c270 1 (by decide) (by decide +kernel)
private theorem c272 : reading 272 = (58,7141) := checkpoint c271 1 (by decide) (by decide +kernel)
private theorem c277 : reading 277 = (58,7141) := checkpoint c272 5 (by decide) (by decide +kernel)
private theorem c281 : reading 281 = (59,7418) := checkpoint c277 4 (by decide) (by decide +kernel)
private theorem c283 : reading 283 = (60,7699) := checkpoint c281 2 (by decide) (by decide +kernel)
private theorem c284 : reading 284 = (61,7982) := checkpoint c283 1 (by decide) (by decide +kernel)
private theorem c293 : reading 293 = (61,7982) := checkpoint c284 9 (by decide) (by decide +kernel)
private theorem c294 : reading 294 = (62,8275) := checkpoint c293 1 (by decide) (by decide +kernel)
private theorem c307 : reading 307 = (62,8275) := checkpoint c294 13 (by decide) (by decide +kernel)
private theorem c308 : reading 308 = (63,8582) := checkpoint c307 1 (by decide) (by decide +kernel)
private theorem c311 : reading 311 = (63,8582) := checkpoint c308 3 (by decide) (by decide +kernel)
private theorem c313 : reading 313 = (64,8893) := checkpoint c311 2 (by decide) (by decide +kernel)
private theorem c317 : reading 317 = (65,9206) := checkpoint c313 4 (by decide) (by decide +kernel)
private theorem c331 : reading 331 = (66,9523) := checkpoint c317 14 (by decide) (by decide +kernel)
private theorem c332 : reading 332 = (67,9854) := checkpoint c331 1 (by decide) (by decide +kernel)
private theorem c337 : reading 337 = (67,9854) := checkpoint c332 5 (by decide) (by decide +kernel)
private theorem c347 : reading 347 = (68,10191) := checkpoint c337 10 (by decide) (by decide +kernel)
private theorem c348 : reading 348 = (69,10538) := checkpoint c347 1 (by decide) (by decide +kernel)
private theorem c349 : reading 349 = (69,10538) := checkpoint c348 1 (by decide) (by decide +kernel)
private theorem c350 : reading 350 = (70,10887) := checkpoint c349 1 (by decide) (by decide +kernel)
private theorem c353 : reading 353 = (70,10887) := checkpoint c350 3 (by decide) (by decide +kernel)
private theorem c354 : reading 354 = (71,11240) := checkpoint c353 1 (by decide) (by decide +kernel)
private theorem c359 : reading 359 = (71,11240) := checkpoint c354 5 (by decide) (by decide +kernel)
private theorem c360 : reading 360 = (72,11599) := checkpoint c359 1 (by decide) (by decide +kernel)
private theorem c367 : reading 367 = (72,11599) := checkpoint c360 7 (by decide) (by decide +kernel)
private theorem c373 : reading 373 = (73,11966) := checkpoint c367 6 (by decide) (by decide +kernel)
private theorem c379 : reading 379 = (74,12339) := checkpoint c373 6 (by decide) (by decide +kernel)
private theorem c383 : reading 383 = (75,12718) := checkpoint c379 4 (by decide) (by decide +kernel)
private theorem c384 : reading 384 = (76,13101) := checkpoint c383 1 (by decide) (by decide +kernel)
private theorem c389 : reading 389 = (76,13101) := checkpoint c384 5 (by decide) (by decide +kernel)
private theorem c397 : reading 397 = (77,13490) := checkpoint c389 8 (by decide) (by decide +kernel)
private theorem c398 : reading 398 = (78,13887) := checkpoint c397 1 (by decide) (by decide +kernel)
private theorem c401 : reading 401 = (78,13887) := checkpoint c398 3 (by decide) (by decide +kernel)
private theorem c409 : reading 409 = (79,14288) := checkpoint c401 8 (by decide) (by decide +kernel)
private theorem c419 : reading 419 = (80,14697) := checkpoint c409 10 (by decide) (by decide +kernel)
private theorem c421 : reading 421 = (81,15116) := checkpoint c419 2 (by decide) (by decide +kernel)
private theorem c431 : reading 431 = (82,15537) := checkpoint c421 10 (by decide) (by decide +kernel)
private theorem c432 : reading 432 = (83,15968) := checkpoint c431 1 (by decide) (by decide +kernel)
private theorem c433 : reading 433 = (83,15968) := checkpoint c432 1 (by decide) (by decide +kernel)
private theorem c439 : reading 439 = (84,16401) := checkpoint c433 6 (by decide) (by decide +kernel)
private theorem c440 : reading 440 = (85,16840) := checkpoint c439 1 (by decide) (by decide +kernel)
private theorem c443 : reading 443 = (85,16840) := checkpoint c440 3 (by decide) (by decide +kernel)
private theorem c444 : reading 444 = (86,17283) := checkpoint c443 1 (by decide) (by decide +kernel)
private theorem c449 : reading 449 = (86,17283) := checkpoint c444 5 (by decide) (by decide +kernel)
private theorem c457 : reading 457 = (87,17732) := checkpoint c449 8 (by decide) (by decide +kernel)
private theorem c461 : reading 461 = (88,18189) := checkpoint c457 4 (by decide) (by decide +kernel)
private theorem c462 : reading 462 = (89,18650) := checkpoint c461 1 (by decide) (by decide +kernel)
private theorem c463 : reading 463 = (89,18650) := checkpoint c462 1 (by decide) (by decide +kernel)
private theorem c464 : reading 464 = (90,19113) := checkpoint c463 1 (by decide) (by decide +kernel)
private theorem c467 : reading 467 = (90,19113) := checkpoint c464 3 (by decide) (by decide +kernel)
private theorem c479 : reading 479 = (91,19580) := checkpoint c467 12 (by decide) (by decide +kernel)
private theorem c487 : reading 487 = (92,20059) := checkpoint c479 8 (by decide) (by decide +kernel)
private theorem c491 : reading 491 = (93,20546) := checkpoint c487 4 (by decide) (by decide +kernel)
private theorem c492 : reading 492 = (94,21037) := checkpoint c491 1 (by decide) (by decide +kernel)
private theorem c499 : reading 499 = (94,21037) := checkpoint c492 7 (by decide) (by decide +kernel)
private theorem c500 : reading 500 = (95,21536) := checkpoint c499 1 (by decide) (by decide +kernel)
private theorem c503 : reading 503 = (95,21536) := checkpoint c500 3 (by decide) (by decide +kernel)
private theorem c509 : reading 509 = (96,22039) := checkpoint c503 6 (by decide) (by decide +kernel)
private theorem c510 : reading 510 = (97,22548) := checkpoint c509 1 (by decide) (by decide +kernel)
private theorem c521 : reading 521 = (97,22548) := checkpoint c510 11 (by decide) (by decide +kernel)
private theorem c523 : reading 523 = (98,23069) := checkpoint c521 2 (by decide) (by decide +kernel)
private theorem c524 : reading 524 = (99,23592) := checkpoint c523 1 (by decide) (by decide +kernel)
private theorem c541 : reading 541 = (99,23592) := checkpoint c524 17 (by decide) (by decide +kernel)
private theorem c547 : reading 547 = (100,24133) := checkpoint c541 6 (by decide) (by decide +kernel)
private theorem c557 : reading 557 = (101,24680) := checkpoint c547 10 (by decide) (by decide +kernel)
private theorem c563 : reading 563 = (102,25237) := checkpoint c557 6 (by decide) (by decide +kernel)
private theorem c569 : reading 569 = (103,25800) := checkpoint c563 6 (by decide) (by decide +kernel)
private theorem c571 : reading 571 = (104,26369) := checkpoint c569 2 (by decide) (by decide +kernel)
private theorem c572 : reading 572 = (105,26940) := checkpoint c571 1 (by decide) (by decide +kernel)
private theorem c577 : reading 577 = (105,26940) := checkpoint c572 5 (by decide) (by decide +kernel)
private theorem c587 : reading 587 = (106,27517) := checkpoint c577 10 (by decide) (by decide +kernel)
private theorem c588 : reading 588 = (107,28104) := checkpoint c587 1 (by decide) (by decide +kernel)
private theorem c593 : reading 593 = (107,28104) := checkpoint c588 5 (by decide) (by decide +kernel)
private theorem c599 : reading 599 = (108,28697) := checkpoint c593 6 (by decide) (by decide +kernel)
private theorem c600 : reading 600 = (109,29296) := checkpoint c599 1 (by decide) (by decide +kernel)
private theorem c601 : reading 601 = (109,29296) := checkpoint c600 1 (by decide) (by decide +kernel)
private theorem c607 : reading 607 = (110,29897) := checkpoint c601 6 (by decide) (by decide +kernel)
private theorem c613 : reading 613 = (111,30504) := checkpoint c607 6 (by decide) (by decide +kernel)
private theorem c617 : reading 617 = (112,31117) := checkpoint c613 4 (by decide) (by decide +kernel)
private theorem c619 : reading 619 = (113,31734) := checkpoint c617 2 (by decide) (by decide +kernel)
private theorem c631 : reading 631 = (114,32353) := checkpoint c619 12 (by decide) (by decide +kernel)
private theorem c641 : reading 641 = (115,32984) := checkpoint c631 10 (by decide) (by decide +kernel)
private theorem c642 : reading 642 = (116,33625) := checkpoint c641 1 (by decide) (by decide +kernel)
private theorem c643 : reading 643 = (116,33625) := checkpoint c642 1 (by decide) (by decide +kernel)
private theorem c644 : reading 644 = (117,34268) := checkpoint c643 1 (by decide) (by decide +kernel)
private theorem c647 : reading 647 = (117,34268) := checkpoint c644 3 (by decide) (by decide +kernel)
private theorem c653 : reading 653 = (118,34915) := checkpoint c647 6 (by decide) (by decide +kernel)
private theorem c659 : reading 659 = (119,35568) := checkpoint c653 6 (by decide) (by decide +kernel)
private theorem c660 : reading 660 = (120,36227) := checkpoint c659 1 (by decide) (by decide +kernel)
private theorem c661 : reading 661 = (120,36227) := checkpoint c660 1 (by decide) (by decide +kernel)
private theorem c673 : reading 673 = (121,36888) := checkpoint c661 12 (by decide) (by decide +kernel)
private theorem c677 : reading 677 = (122,37561) := checkpoint c673 4 (by decide) (by decide +kernel)
private theorem c683 : reading 683 = (123,38238) := checkpoint c677 6 (by decide) (by decide +kernel)
private theorem c691 : reading 691 = (124,38921) := checkpoint c683 8 (by decide) (by decide +kernel)
private theorem c692 : reading 692 = (125,39612) := checkpoint c691 1 (by decide) (by decide +kernel)
private theorem c701 : reading 701 = (125,39612) := checkpoint c692 9 (by decide) (by decide +kernel)
private theorem c702 : reading 702 = (126,40313) := checkpoint c701 1 (by decide) (by decide +kernel)
private theorem c709 : reading 709 = (126,40313) := checkpoint c702 7 (by decide) (by decide +kernel)
private theorem c719 : reading 719 = (127,41022) := checkpoint c709 10 (by decide) (by decide +kernel)
private theorem c727 : reading 727 = (128,41741) := checkpoint c719 8 (by decide) (by decide +kernel)
private theorem c728 : reading 728 = (129,42468) := checkpoint c727 1 (by decide) (by decide +kernel)
private theorem c733 : reading 733 = (129,42468) := checkpoint c728 5 (by decide) (by decide +kernel)
private theorem c739 : reading 739 = (130,43201) := checkpoint c733 6 (by decide) (by decide +kernel)
private theorem c743 : reading 743 = (131,43940) := checkpoint c739 4 (by decide) (by decide +kernel)
private theorem c751 : reading 751 = (132,44683) := checkpoint c743 8 (by decide) (by decide +kernel)
private theorem c757 : reading 757 = (133,45434) := checkpoint c751 6 (by decide) (by decide +kernel)
private theorem c758 : reading 758 = (134,46191) := checkpoint c757 1 (by decide) (by decide +kernel)
private theorem c761 : reading 761 = (134,46191) := checkpoint c758 3 (by decide) (by decide +kernel)
private theorem c769 : reading 769 = (135,46952) := checkpoint c761 8 (by decide) (by decide +kernel)
private theorem c773 : reading 773 = (136,47721) := checkpoint c769 4 (by decide) (by decide +kernel)
private theorem c787 : reading 787 = (137,48494) := checkpoint c773 14 (by decide) (by decide +kernel)
private theorem c797 : reading 797 = (138,49281) := checkpoint c787 10 (by decide) (by decide +kernel)
private theorem c798 : reading 798 = (139,50078) := checkpoint c797 1 (by decide) (by decide +kernel)
private theorem c809 : reading 809 = (139,50078) := checkpoint c798 11 (by decide) (by decide +kernel)
private theorem c810 : reading 810 = (140,50887) := checkpoint c809 1 (by decide) (by decide +kernel)
private theorem c811 : reading 811 = (140,50887) := checkpoint c810 1 (by decide) (by decide +kernel)
private theorem c821 : reading 821 = (141,51698) := checkpoint c811 10 (by decide) (by decide +kernel)
private theorem c822 : reading 822 = (142,52519) := checkpoint c821 1 (by decide) (by decide +kernel)
private theorem c823 : reading 823 = (142,52519) := checkpoint c822 1 (by decide) (by decide +kernel)
private theorem c824 : reading 824 = (143,53342) := checkpoint c823 1 (by decide) (by decide +kernel)
private theorem c827 : reading 827 = (143,53342) := checkpoint c824 3 (by decide) (by decide +kernel)
private theorem c828 : reading 828 = (144,54169) := checkpoint c827 1 (by decide) (by decide +kernel)
private theorem c829 : reading 829 = (144,54169) := checkpoint c828 1 (by decide) (by decide +kernel)
private theorem c830 : reading 830 = (145,54998) := checkpoint c829 1 (by decide) (by decide +kernel)
private theorem c839 : reading 839 = (145,54998) := checkpoint c830 9 (by decide) (by decide +kernel)
private theorem c853 : reading 853 = (146,55837) := checkpoint c839 14 (by decide) (by decide +kernel)
private theorem c857 : reading 857 = (147,56690) := checkpoint c853 4 (by decide) (by decide +kernel)
private theorem c859 : reading 859 = (148,57547) := checkpoint c857 2 (by decide) (by decide +kernel)
private theorem c863 : reading 863 = (149,58406) := checkpoint c859 4 (by decide) (by decide +kernel)
private theorem c877 : reading 877 = (150,59269) := checkpoint c863 14 (by decide) (by decide +kernel)
private theorem c878 : reading 878 = (151,60146) := checkpoint c877 1 (by decide) (by decide +kernel)
private theorem c881 : reading 881 = (151,60146) := checkpoint c878 3 (by decide) (by decide +kernel)
private theorem c883 : reading 883 = (152,61027) := checkpoint c881 2 (by decide) (by decide +kernel)
private theorem c887 : reading 887 = (153,61910) := checkpoint c883 4 (by decide) (by decide +kernel)
private theorem c907 : reading 907 = (154,62797) := checkpoint c887 20 (by decide) (by decide +kernel)
private theorem c911 : reading 911 = (155,63704) := checkpoint c907 4 (by decide) (by decide +kernel)
private theorem c919 : reading 919 = (156,64615) := checkpoint c911 8 (by decide) (by decide +kernel)
private theorem c929 : reading 929 = (157,65534) := checkpoint c919 10 (by decide) (by decide +kernel)
private theorem c937 : reading 937 = (158,66463) := checkpoint c929 8 (by decide) (by decide +kernel)
private theorem c941 : reading 941 = (159,67400) := checkpoint c937 4 (by decide) (by decide +kernel)
private theorem c942 : reading 942 = (160,68341) := checkpoint c941 1 (by decide) (by decide +kernel)
private theorem c947 : reading 947 = (160,68341) := checkpoint c942 5 (by decide) (by decide +kernel)
private theorem c948 : reading 948 = (161,69288) := checkpoint c947 1 (by decide) (by decide +kernel)
private theorem c953 : reading 953 = (161,69288) := checkpoint c948 5 (by decide) (by decide +kernel)
private theorem c967 : reading 967 = (162,70241) := checkpoint c953 14 (by decide) (by decide +kernel)
private theorem c971 : reading 971 = (163,71208) := checkpoint c967 4 (by decide) (by decide +kernel)
private theorem c972 : reading 972 = (164,72179) := checkpoint c971 1 (by decide) (by decide +kernel)
private theorem c977 : reading 977 = (164,72179) := checkpoint c972 5 (by decide) (by decide +kernel)
private theorem c983 : reading 983 = (165,73156) := checkpoint c977 6 (by decide) (by decide +kernel)
private theorem c984 : reading 984 = (166,74139) := checkpoint c983 1 (by decide) (by decide +kernel)
private theorem c991 : reading 991 = (166,74139) := checkpoint c984 7 (by decide) (by decide +kernel)
private theorem c992 : reading 992 = (167,75130) := checkpoint c991 1 (by decide) (by decide +kernel)
private theorem c997 : reading 997 = (167,75130) := checkpoint c992 5 (by decide) (by decide +kernel)
private theorem c998 : reading 998 = (168,76127) := checkpoint c997 1 (by decide) (by decide +kernel)
private theorem c1009 : reading 1009 = (168,76127) := checkpoint c998 11 (by decide) (by decide +kernel)
private theorem c1010 : reading 1010 = (169,77136) := checkpoint c1009 1 (by decide) (by decide +kernel)
private theorem c1013 : reading 1013 = (169,77136) := checkpoint c1010 3 (by decide) (by decide +kernel)
private theorem c1019 : reading 1019 = (170,78149) := checkpoint c1013 6 (by decide) (by decide +kernel)
private theorem c1020 : reading 1020 = (171,79168) := checkpoint c1019 1 (by decide) (by decide +kernel)
private theorem c1021 : reading 1021 = (171,79168) := checkpoint c1020 1 (by decide) (by decide +kernel)
private theorem c1031 : reading 1031 = (172,80189) := checkpoint c1021 10 (by decide) (by decide +kernel)
private theorem c1032 : reading 1032 = (173,81220) := checkpoint c1031 1 (by decide) (by decide +kernel)
private theorem c1033 : reading 1033 = (173,81220) := checkpoint c1032 1 (by decide) (by decide +kernel)
private theorem c1034 : reading 1034 = (174,82253) := checkpoint c1033 1 (by decide) (by decide +kernel)
private theorem c1039 : reading 1039 = (174,82253) := checkpoint c1034 5 (by decide) (by decide +kernel)
private theorem c1040 : reading 1040 = (175,83292) := checkpoint c1039 1 (by decide) (by decide +kernel)
private theorem c1049 : reading 1049 = (175,83292) := checkpoint c1040 9 (by decide) (by decide +kernel)
private theorem c1051 : reading 1051 = (176,84341) := checkpoint c1049 2 (by decide) (by decide +kernel)
private theorem c1052 : reading 1052 = (177,85392) := checkpoint c1051 1 (by decide) (by decide +kernel)
private theorem c1061 : reading 1061 = (177,85392) := checkpoint c1052 9 (by decide) (by decide +kernel)
private theorem c1063 : reading 1063 = (178,86453) := checkpoint c1061 2 (by decide) (by decide +kernel)
private theorem c1069 : reading 1069 = (179,87516) := checkpoint c1063 6 (by decide) (by decide +kernel)
private theorem c1070 : reading 1070 = (180,88585) := checkpoint c1069 1 (by decide) (by decide +kernel)
private theorem c1087 : reading 1087 = (180,88585) := checkpoint c1070 17 (by decide) (by decide +kernel)
private theorem c1088 : reading 1088 = (181,89672) := checkpoint c1087 1 (by decide) (by decide +kernel)
private theorem c1091 : reading 1091 = (181,89672) := checkpoint c1088 3 (by decide) (by decide +kernel)
private theorem c1093 : reading 1093 = (182,90763) := checkpoint c1091 2 (by decide) (by decide +kernel)
private theorem c1097 : reading 1097 = (183,91856) := checkpoint c1093 4 (by decide) (by decide +kernel)
private theorem c1098 : reading 1098 = (184,92953) := checkpoint c1097 1 (by decide) (by decide +kernel)
private theorem c1103 : reading 1103 = (184,92953) := checkpoint c1098 5 (by decide) (by decide +kernel)
private theorem c1109 : reading 1109 = (185,94056) := checkpoint c1103 6 (by decide) (by decide +kernel)
private theorem c1110 : reading 1110 = (186,95165) := checkpoint c1109 1 (by decide) (by decide +kernel)
private theorem c1117 : reading 1117 = (186,95165) := checkpoint c1110 7 (by decide) (by decide +kernel)
private theorem c1118 : reading 1118 = (187,96282) := checkpoint c1117 1 (by decide) (by decide +kernel)
private theorem c1123 : reading 1123 = (187,96282) := checkpoint c1118 5 (by decide) (by decide +kernel)
private theorem c1129 : reading 1129 = (188,97405) := checkpoint c1123 6 (by decide) (by decide +kernel)
private theorem c1130 : reading 1130 = (189,98534) := checkpoint c1129 1 (by decide) (by decide +kernel)
private theorem c1151 : reading 1151 = (189,98534) := checkpoint c1130 21 (by decide) (by decide +kernel)
private theorem c1153 : reading 1153 = (190,99685) := checkpoint c1151 2 (by decide) (by decide +kernel)
private theorem c1163 : reading 1163 = (191,100838) := checkpoint c1153 10 (by decide) (by decide +kernel)
private theorem c1171 : reading 1171 = (192,102001) := checkpoint c1163 8 (by decide) (by decide +kernel)
private theorem c1181 : reading 1181 = (193,103172) := checkpoint c1171 10 (by decide) (by decide +kernel)
private theorem c1182 : reading 1182 = (194,104353) := checkpoint c1181 1 (by decide) (by decide +kernel)
private theorem c1187 : reading 1187 = (194,104353) := checkpoint c1182 5 (by decide) (by decide +kernel)
private theorem c1188 : reading 1188 = (195,105540) := checkpoint c1187 1 (by decide) (by decide +kernel)
private theorem c1193 : reading 1193 = (195,105540) := checkpoint c1188 5 (by decide) (by decide +kernel)
private theorem c1194 : reading 1194 = (196,106733) := checkpoint c1193 1 (by decide) (by decide +kernel)
private theorem c1201 : reading 1201 = (196,106733) := checkpoint c1194 7 (by decide) (by decide +kernel)
private theorem c1213 : reading 1213 = (197,107934) := checkpoint c1201 12 (by decide) (by decide +kernel)
private theorem c1217 : reading 1217 = (198,109147) := checkpoint c1213 4 (by decide) (by decide +kernel)
private theorem c1218 : reading 1218 = (199,110364) := checkpoint c1217 1 (by decide) (by decide +kernel)
private theorem c1223 : reading 1223 = (199,110364) := checkpoint c1218 5 (by decide) (by decide +kernel)
private theorem c1224 : reading 1224 = (200,111587) := checkpoint c1223 1 (by decide) (by decide +kernel)
private theorem c1229 : reading 1229 = (200,111587) := checkpoint c1224 5 (by decide) (by decide +kernel)
private theorem c1230 : reading 1230 = (201,112816) := checkpoint c1229 1 (by decide) (by decide +kernel)
private theorem c1231 : reading 1231 = (201,112816) := checkpoint c1230 1 (by decide) (by decide +kernel)
private theorem c1232 : reading 1232 = (202,114047) := checkpoint c1231 1 (by decide) (by decide +kernel)
private theorem c1237 : reading 1237 = (202,114047) := checkpoint c1232 5 (by decide) (by decide +kernel)
private theorem c1238 : reading 1238 = (203,115284) := checkpoint c1237 1 (by decide) (by decide +kernel)
private theorem c1249 : reading 1249 = (203,115284) := checkpoint c1238 11 (by decide) (by decide +kernel)
private theorem c1259 : reading 1259 = (204,116533) := checkpoint c1249 10 (by decide) (by decide +kernel)
private theorem c1260 : reading 1260 = (205,117792) := checkpoint c1259 1 (by decide) (by decide +kernel)
private theorem c1277 : reading 1277 = (205,117792) := checkpoint c1260 17 (by decide) (by decide +kernel)
private theorem c1279 : reading 1279 = (206,119069) := checkpoint c1277 2 (by decide) (by decide +kernel)
private theorem c1280 : reading 1280 = (207,120348) := checkpoint c1279 1 (by decide) (by decide +kernel)
private theorem c1283 : reading 1283 = (207,120348) := checkpoint c1280 3 (by decide) (by decide +kernel)
private theorem c1289 : reading 1289 = (208,121631) := checkpoint c1283 6 (by decide) (by decide +kernel)
private theorem c1290 : reading 1290 = (209,122920) := checkpoint c1289 1 (by decide) (by decide +kernel)
private theorem c1291 : reading 1291 = (209,122920) := checkpoint c1290 1 (by decide) (by decide +kernel)
private theorem c1292 : reading 1292 = (210,124211) := checkpoint c1291 1 (by decide) (by decide +kernel)
private theorem c1297 : reading 1297 = (210,124211) := checkpoint c1292 5 (by decide) (by decide +kernel)
private theorem c1301 : reading 1301 = (211,125508) := checkpoint c1297 4 (by decide) (by decide +kernel)
private theorem c1302 : reading 1302 = (212,126809) := checkpoint c1301 1 (by decide) (by decide +kernel)
private theorem c1303 : reading 1303 = (212,126809) := checkpoint c1302 1 (by decide) (by decide +kernel)
private theorem c1304 : reading 1304 = (213,128112) := checkpoint c1303 1 (by decide) (by decide +kernel)
private theorem c1307 : reading 1307 = (213,128112) := checkpoint c1304 3 (by decide) (by decide +kernel)
private theorem c1319 : reading 1319 = (214,129419) := checkpoint c1307 12 (by decide) (by decide +kernel)
private theorem c1321 : reading 1321 = (215,130738) := checkpoint c1319 2 (by decide) (by decide +kernel)
private theorem c1327 : reading 1327 = (216,132059) := checkpoint c1321 6 (by decide) (by decide +kernel)
private theorem c1361 : reading 1361 = (217,133386) := checkpoint c1327 34 (by decide) (by decide +kernel)
private theorem c1362 : reading 1362 = (218,134747) := checkpoint c1361 1 (by decide) (by decide +kernel)
private theorem c1367 : reading 1367 = (218,134747) := checkpoint c1362 5 (by decide) (by decide +kernel)
private theorem c1373 : reading 1373 = (219,136114) := checkpoint c1367 6 (by decide) (by decide +kernel)
private theorem c1381 : reading 1381 = (220,137487) := checkpoint c1373 8 (by decide) (by decide +kernel)
private theorem c1382 : reading 1382 = (221,138868) := checkpoint c1381 1 (by decide) (by decide +kernel)
private theorem c1399 : reading 1399 = (221,138868) := checkpoint c1382 17 (by decide) (by decide +kernel)
private theorem c1409 : reading 1409 = (222,140267) := checkpoint c1399 10 (by decide) (by decide +kernel)
private theorem c1423 : reading 1423 = (223,141676) := checkpoint c1409 14 (by decide) (by decide +kernel)
private theorem c1427 : reading 1427 = (224,143099) := checkpoint c1423 4 (by decide) (by decide +kernel)
private theorem c1429 : reading 1429 = (225,144526) := checkpoint c1427 2 (by decide) (by decide +kernel)
private theorem c1433 : reading 1433 = (226,145955) := checkpoint c1429 4 (by decide) (by decide +kernel)
private theorem c1439 : reading 1439 = (227,147388) := checkpoint c1433 6 (by decide) (by decide +kernel)
private theorem c1447 : reading 1447 = (228,148827) := checkpoint c1439 8 (by decide) (by decide +kernel)
private theorem c1448 : reading 1448 = (229,150274) := checkpoint c1447 1 (by decide) (by decide +kernel)
private theorem c1451 : reading 1451 = (229,150274) := checkpoint c1448 3 (by decide) (by decide +kernel)
private theorem c1453 : reading 1453 = (230,151725) := checkpoint c1451 2 (by decide) (by decide +kernel)
private theorem c1454 : reading 1454 = (231,153178) := checkpoint c1453 1 (by decide) (by decide +kernel)
private theorem c1459 : reading 1459 = (231,153178) := checkpoint c1454 5 (by decide) (by decide +kernel)
private theorem c1471 : reading 1471 = (232,154637) := checkpoint c1459 12 (by decide) (by decide +kernel)
private theorem c1481 : reading 1481 = (233,156108) := checkpoint c1471 10 (by decide) (by decide +kernel)
private theorem c1482 : reading 1482 = (234,157589) := checkpoint c1481 1 (by decide) (by decide +kernel)
private theorem c1483 : reading 1483 = (234,157589) := checkpoint c1482 1 (by decide) (by decide +kernel)
private theorem c1487 : reading 1487 = (235,159072) := checkpoint c1483 4 (by decide) (by decide +kernel)
private theorem c1489 : reading 1489 = (236,160559) := checkpoint c1487 2 (by decide) (by decide +kernel)
private theorem c1490 : reading 1490 = (237,162048) := checkpoint c1489 1 (by decide) (by decide +kernel)
private theorem c1493 : reading 1493 = (237,162048) := checkpoint c1490 3 (by decide) (by decide +kernel)
private theorem c1499 : reading 1499 = (238,163541) := checkpoint c1493 6 (by decide) (by decide +kernel)
private theorem c1500 : reading 1500 = (239,165040) := checkpoint c1499 1 (by decide) (by decide +kernel)
private theorem c1511 : reading 1511 = (239,165040) := checkpoint c1500 11 (by decide) (by decide +kernel)
private theorem c1512 : reading 1512 = (240,166551) := checkpoint c1511 1 (by decide) (by decide +kernel)
private theorem c1523 : reading 1523 = (240,166551) := checkpoint c1512 11 (by decide) (by decide +kernel)
private theorem c1531 : reading 1531 = (241,168074) := checkpoint c1523 8 (by decide) (by decide +kernel)
private theorem c1543 : reading 1543 = (242,169605) := checkpoint c1531 12 (by decide) (by decide +kernel)
private theorem c1549 : reading 1549 = (243,171148) := checkpoint c1543 6 (by decide) (by decide +kernel)
private theorem c1553 : reading 1553 = (244,172697) := checkpoint c1549 4 (by decide) (by decide +kernel)
private theorem c1559 : reading 1559 = (245,174250) := checkpoint c1553 6 (by decide) (by decide +kernel)
private theorem c1567 : reading 1567 = (246,175809) := checkpoint c1559 8 (by decide) (by decide +kernel)
private theorem c1571 : reading 1571 = (247,177376) := checkpoint c1567 4 (by decide) (by decide +kernel)
private theorem c1579 : reading 1579 = (248,178947) := checkpoint c1571 8 (by decide) (by decide +kernel)
private theorem c1583 : reading 1583 = (249,180526) := checkpoint c1579 4 (by decide) (by decide +kernel)
private theorem c1597 : reading 1597 = (250,182109) := checkpoint c1583 14 (by decide) (by decide +kernel)
private theorem c1598 : reading 1598 = (251,183706) := checkpoint c1597 1 (by decide) (by decide +kernel)
private theorem c1601 : reading 1601 = (251,183706) := checkpoint c1598 3 (by decide) (by decide +kernel)
private theorem c1602 : reading 1602 = (252,185307) := checkpoint c1601 1 (by decide) (by decide +kernel)
private theorem c1607 : reading 1607 = (252,185307) := checkpoint c1602 5 (by decide) (by decide +kernel)
private theorem c1609 : reading 1609 = (253,186914) := checkpoint c1607 2 (by decide) (by decide +kernel)
private theorem c1613 : reading 1613 = (254,188523) := checkpoint c1609 4 (by decide) (by decide +kernel)
private theorem c1619 : reading 1619 = (255,190136) := checkpoint c1613 6 (by decide) (by decide +kernel)
private theorem c1621 : reading 1621 = (256,191755) := checkpoint c1619 2 (by decide) (by decide +kernel)
private theorem c1627 : reading 1627 = (257,193376) := checkpoint c1621 6 (by decide) (by decide +kernel)
private theorem c1628 : reading 1628 = (258,195003) := checkpoint c1627 1 (by decide) (by decide +kernel)
private theorem c1637 : reading 1637 = (258,195003) := checkpoint c1628 9 (by decide) (by decide +kernel)
private theorem c1638 : reading 1638 = (259,196640) := checkpoint c1637 1 (by decide) (by decide +kernel)
private theorem c1657 : reading 1657 = (259,196640) := checkpoint c1638 19 (by decide) (by decide +kernel)
private theorem c1658 : reading 1658 = (260,198297) := checkpoint c1657 1 (by decide) (by decide +kernel)
private theorem c1663 : reading 1663 = (260,198297) := checkpoint c1658 5 (by decide) (by decide +kernel)
private theorem c1667 : reading 1667 = (261,199960) := checkpoint c1663 4 (by decide) (by decide +kernel)
private theorem c1668 : reading 1668 = (262,201627) := checkpoint c1667 1 (by decide) (by decide +kernel)
private theorem c1669 : reading 1669 = (262,201627) := checkpoint c1668 1 (by decide) (by decide +kernel)
private theorem c1693 : reading 1693 = (263,203296) := checkpoint c1669 24 (by decide) (by decide +kernel)
private theorem c1694 : reading 1694 = (264,204989) := checkpoint c1693 1 (by decide) (by decide +kernel)
private theorem c1697 : reading 1697 = (264,204989) := checkpoint c1694 3 (by decide) (by decide +kernel)
private theorem c1699 : reading 1699 = (265,206686) := checkpoint c1697 2 (by decide) (by decide +kernel)
private theorem c1700 : reading 1700 = (266,208385) := checkpoint c1699 1 (by decide) (by decide +kernel)
private theorem c1709 : reading 1709 = (266,208385) := checkpoint c1700 9 (by decide) (by decide +kernel)
private theorem c1710 : reading 1710 = (267,210094) := checkpoint c1709 1 (by decide) (by decide +kernel)
private theorem c1721 : reading 1721 = (267,210094) := checkpoint c1710 11 (by decide) (by decide +kernel)
private theorem c1722 : reading 1722 = (268,211815) := checkpoint c1721 1 (by decide) (by decide +kernel)
private theorem c1723 : reading 1723 = (268,211815) := checkpoint c1722 1 (by decide) (by decide +kernel)
private theorem c1733 : reading 1733 = (269,213538) := checkpoint c1723 10 (by decide) (by decide +kernel)
private theorem c1741 : reading 1741 = (270,215271) := checkpoint c1733 8 (by decide) (by decide +kernel)
private theorem c1742 : reading 1742 = (271,217012) := checkpoint c1741 1 (by decide) (by decide +kernel)
private theorem c1747 : reading 1747 = (271,217012) := checkpoint c1742 5 (by decide) (by decide +kernel)
private theorem c1748 : reading 1748 = (272,218759) := checkpoint c1747 1 (by decide) (by decide +kernel)
private theorem c1753 : reading 1753 = (272,218759) := checkpoint c1748 5 (by decide) (by decide +kernel)
private theorem c1754 : reading 1754 = (273,220512) := checkpoint c1753 1 (by decide) (by decide +kernel)
private theorem c1759 : reading 1759 = (273,220512) := checkpoint c1754 5 (by decide) (by decide +kernel)
private theorem c1777 : reading 1777 = (274,222271) := checkpoint c1759 18 (by decide) (by decide +kernel)
private theorem c1783 : reading 1783 = (275,224048) := checkpoint c1777 6 (by decide) (by decide +kernel)
private theorem c1787 : reading 1787 = (276,225831) := checkpoint c1783 4 (by decide) (by decide +kernel)
private theorem c1789 : reading 1789 = (277,227618) := checkpoint c1787 2 (by decide) (by decide +kernel)
private theorem c1790 : reading 1790 = (278,229407) := checkpoint c1789 1 (by decide) (by decide +kernel)
private theorem c1801 : reading 1801 = (278,229407) := checkpoint c1790 11 (by decide) (by decide +kernel)
private theorem c1811 : reading 1811 = (279,231208) := checkpoint c1801 10 (by decide) (by decide +kernel)
private theorem c1812 : reading 1812 = (280,233019) := checkpoint c1811 1 (by decide) (by decide +kernel)
private theorem c1823 : reading 1823 = (280,233019) := checkpoint c1812 11 (by decide) (by decide +kernel)
private theorem c1831 : reading 1831 = (281,234842) := checkpoint c1823 8 (by decide) (by decide +kernel)
private theorem c1847 : reading 1847 = (282,236673) := checkpoint c1831 16 (by decide) (by decide +kernel)
private theorem c1861 : reading 1861 = (283,238520) := checkpoint c1847 14 (by decide) (by decide +kernel)
private theorem c1867 : reading 1867 = (284,240381) := checkpoint c1861 6 (by decide) (by decide +kernel)
private theorem c1871 : reading 1871 = (285,242248) := checkpoint c1867 4 (by decide) (by decide +kernel)
private theorem c1873 : reading 1873 = (286,244119) := checkpoint c1871 2 (by decide) (by decide +kernel)
private theorem c1874 : reading 1874 = (287,245992) := checkpoint c1873 1 (by decide) (by decide +kernel)
private theorem c1877 : reading 1877 = (287,245992) := checkpoint c1874 3 (by decide) (by decide +kernel)
private theorem c1879 : reading 1879 = (288,247869) := checkpoint c1877 2 (by decide) (by decide +kernel)
private theorem c1880 : reading 1880 = (289,249748) := checkpoint c1879 1 (by decide) (by decide +kernel)
private theorem c1889 : reading 1889 = (289,249748) := checkpoint c1880 9 (by decide) (by decide +kernel)
private theorem c1890 : reading 1890 = (290,251637) := checkpoint c1889 1 (by decide) (by decide +kernel)
private theorem c1901 : reading 1901 = (290,251637) := checkpoint c1890 11 (by decide) (by decide +kernel)
private theorem c1907 : reading 1907 = (291,253538) := checkpoint c1901 6 (by decide) (by decide +kernel)
private theorem c1908 : reading 1908 = (292,255445) := checkpoint c1907 1 (by decide) (by decide +kernel)
private theorem c1913 : reading 1913 = (292,255445) := checkpoint c1908 5 (by decide) (by decide +kernel)
private theorem c1914 : reading 1914 = (293,257358) := checkpoint c1913 1 (by decide) (by decide +kernel)
private theorem c1931 : reading 1931 = (293,257358) := checkpoint c1914 17 (by decide) (by decide +kernel)
private theorem c1933 : reading 1933 = (294,259289) := checkpoint c1931 2 (by decide) (by decide +kernel)
private theorem c1934 : reading 1934 = (295,261222) := checkpoint c1933 1 (by decide) (by decide +kernel)
private theorem c1949 : reading 1949 = (295,261222) := checkpoint c1934 15 (by decide) (by decide +kernel)
private theorem c1951 : reading 1951 = (296,263171) := checkpoint c1949 2 (by decide) (by decide +kernel)
private theorem c1973 : reading 1973 = (297,265122) := checkpoint c1951 22 (by decide) (by decide +kernel)
private theorem c1979 : reading 1979 = (298,267095) := checkpoint c1973 6 (by decide) (by decide +kernel)
private theorem c1987 : reading 1987 = (299,269074) := checkpoint c1979 8 (by decide) (by decide +kernel)
private theorem c1993 : reading 1993 = (300,271061) := checkpoint c1987 6 (by decide) (by decide +kernel)
private theorem c1994 : reading 1994 = (301,273054) := checkpoint c1993 1 (by decide) (by decide +kernel)
private theorem c1997 : reading 1997 = (301,273054) := checkpoint c1994 3 (by decide) (by decide +kernel)
private theorem c1999 : reading 1999 = (302,275051) := checkpoint c1997 2 (by decide) (by decide +kernel)
private theorem c2000 : reading 2000 = (303,277050) := checkpoint c1999 1 (by decide) (by decide +kernel)
private theorem c2003 : reading 2003 = (303,277050) := checkpoint c2000 3 (by decide) (by decide +kernel)
private theorem c2011 : reading 2011 = (304,279053) := checkpoint c2003 8 (by decide) (by decide +kernel)
private theorem c2017 : reading 2017 = (305,281064) := checkpoint c2011 6 (by decide) (by decide +kernel)
private theorem c2027 : reading 2027 = (306,283081) := checkpoint c2017 10 (by decide) (by decide +kernel)
private theorem c2028 : reading 2028 = (307,285108) := checkpoint c2027 1 (by decide) (by decide +kernel)
private theorem c2029 : reading 2029 = (307,285108) := checkpoint c2028 1 (by decide) (by decide +kernel)
private theorem c2039 : reading 2039 = (308,287137) := checkpoint c2029 10 (by decide) (by decide +kernel)
private theorem c2053 : reading 2053 = (309,289176) := checkpoint c2039 14 (by decide) (by decide +kernel)
private theorem c2054 : reading 2054 = (310,291229) := checkpoint c2053 1 (by decide) (by decide +kernel)
private theorem c2063 : reading 2063 = (310,291229) := checkpoint c2054 9 (by decide) (by decide +kernel)
private theorem c2069 : reading 2069 = (311,293292) := checkpoint c2063 6 (by decide) (by decide +kernel)
private theorem c2070 : reading 2070 = (312,295361) := checkpoint c2069 1 (by decide) (by decide +kernel)
private theorem c2081 : reading 2081 = (312,295361) := checkpoint c2070 11 (by decide) (by decide +kernel)
private theorem c2083 : reading 2083 = (313,297442) := checkpoint c2081 2 (by decide) (by decide +kernel)
private theorem c2087 : reading 2087 = (314,299525) := checkpoint c2083 4 (by decide) (by decide +kernel)
private theorem c2089 : reading 2089 = (315,301612) := checkpoint c2087 2 (by decide) (by decide +kernel)
private theorem c2090 : reading 2090 = (316,303701) := checkpoint c2089 1 (by decide) (by decide +kernel)
private theorem c2099 : reading 2099 = (316,303701) := checkpoint c2090 9 (by decide) (by decide +kernel)
private theorem c2111 : reading 2111 = (317,305800) := checkpoint c2099 12 (by decide) (by decide +kernel)
private theorem c2113 : reading 2113 = (318,307911) := checkpoint c2111 2 (by decide) (by decide +kernel)
private theorem c2129 : reading 2129 = (319,310024) := checkpoint c2113 16 (by decide) (by decide +kernel)
private theorem c2130 : reading 2130 = (320,312153) := checkpoint c2129 1 (by decide) (by decide +kernel)
private theorem c2131 : reading 2131 = (320,312153) := checkpoint c2130 1 (by decide) (by decide +kernel)
private theorem c2137 : reading 2137 = (321,314284) := checkpoint c2131 6 (by decide) (by decide +kernel)
private theorem c2138 : reading 2138 = (322,316421) := checkpoint c2137 1 (by decide) (by decide +kernel)
private theorem c2141 : reading 2141 = (322,316421) := checkpoint c2138 3 (by decide) (by decide +kernel)
private theorem c2142 : reading 2142 = (323,318562) := checkpoint c2141 1 (by decide) (by decide +kernel)
private theorem c2143 : reading 2143 = (323,318562) := checkpoint c2142 1 (by decide) (by decide +kernel)
private theorem c2153 : reading 2153 = (324,320705) := checkpoint c2143 10 (by decide) (by decide +kernel)
private theorem c2154 : reading 2154 = (325,322858) := checkpoint c2153 1 (by decide) (by decide +kernel)
private theorem c2161 : reading 2161 = (325,322858) := checkpoint c2154 7 (by decide) (by decide +kernel)
private theorem c2179 : reading 2179 = (326,325019) := checkpoint c2161 18 (by decide) (by decide +kernel)
private theorem c2180 : reading 2180 = (327,327198) := checkpoint c2179 1 (by decide) (by decide +kernel)
private theorem c2203 : reading 2203 = (327,327198) := checkpoint c2180 23 (by decide) (by decide +kernel)
private theorem c2207 : reading 2207 = (328,329401) := checkpoint c2203 4 (by decide) (by decide +kernel)
private theorem c2213 : reading 2213 = (329,331608) := checkpoint c2207 6 (by decide) (by decide +kernel)
private theorem c2221 : reading 2221 = (330,333821) := checkpoint c2213 8 (by decide) (by decide +kernel)
private theorem c2237 : reading 2237 = (331,336042) := checkpoint c2221 16 (by decide) (by decide +kernel)
private theorem c2239 : reading 2239 = (332,338279) := checkpoint c2237 2 (by decide) (by decide +kernel)
private theorem c2243 : reading 2243 = (333,340518) := checkpoint c2239 4 (by decide) (by decide +kernel)
private theorem c2251 : reading 2251 = (334,342761) := checkpoint c2243 8 (by decide) (by decide +kernel)
private theorem c2267 : reading 2267 = (335,345012) := checkpoint c2251 16 (by decide) (by decide +kernel)
private theorem c2268 : reading 2268 = (336,347279) := checkpoint c2267 1 (by decide) (by decide +kernel)
private theorem c2269 : reading 2269 = (336,347279) := checkpoint c2268 1 (by decide) (by decide +kernel)
private theorem c2273 : reading 2273 = (337,349548) := checkpoint c2269 4 (by decide) (by decide +kernel)
private theorem c2281 : reading 2281 = (338,351821) := checkpoint c2273 8 (by decide) (by decide +kernel)
private theorem c2287 : reading 2287 = (339,354102) := checkpoint c2281 6 (by decide) (by decide +kernel)
private theorem c2293 : reading 2293 = (340,356389) := checkpoint c2287 6 (by decide) (by decide +kernel)
private theorem c2297 : reading 2297 = (341,358682) := checkpoint c2293 4 (by decide) (by decide +kernel)
private theorem c2309 : reading 2309 = (342,360979) := checkpoint c2297 12 (by decide) (by decide +kernel)
private theorem c2311 : reading 2311 = (343,363288) := checkpoint c2309 2 (by decide) (by decide +kernel)
private theorem c2333 : reading 2333 = (344,365599) := checkpoint c2311 22 (by decide) (by decide +kernel)
private theorem c2339 : reading 2339 = (345,367932) := checkpoint c2333 6 (by decide) (by decide +kernel)
private theorem c2340 : reading 2340 = (346,370271) := checkpoint c2339 1 (by decide) (by decide +kernel)
private theorem c2341 : reading 2341 = (346,370271) := checkpoint c2340 1 (by decide) (by decide +kernel)
private theorem c2347 : reading 2347 = (347,372612) := checkpoint c2341 6 (by decide) (by decide +kernel)
private theorem c2351 : reading 2351 = (348,374959) := checkpoint c2347 4 (by decide) (by decide +kernel)
private theorem c2357 : reading 2357 = (349,377310) := checkpoint c2351 6 (by decide) (by decide +kernel)
private theorem c2371 : reading 2371 = (350,379667) := checkpoint c2357 14 (by decide) (by decide +kernel)
private theorem c2377 : reading 2377 = (351,382038) := checkpoint c2371 6 (by decide) (by decide +kernel)
private theorem c2381 : reading 2381 = (352,384415) := checkpoint c2377 4 (by decide) (by decide +kernel)
private theorem c2383 : reading 2383 = (353,386796) := checkpoint c2381 2 (by decide) (by decide +kernel)
private theorem c2384 : reading 2384 = (354,389179) := checkpoint c2383 1 (by decide) (by decide +kernel)
private theorem c2389 : reading 2389 = (354,389179) := checkpoint c2384 5 (by decide) (by decide +kernel)
private theorem c2393 : reading 2393 = (355,391568) := checkpoint c2389 4 (by decide) (by decide +kernel)
private theorem c2399 : reading 2399 = (356,393961) := checkpoint c2393 6 (by decide) (by decide +kernel)
private theorem c2400 : reading 2400 = (357,396360) := checkpoint c2399 1 (by decide) (by decide +kernel)
private theorem c2411 : reading 2411 = (357,396360) := checkpoint c2400 11 (by decide) (by decide +kernel)
private theorem c2417 : reading 2417 = (358,398771) := checkpoint c2411 6 (by decide) (by decide +kernel)
private theorem c2423 : reading 2423 = (359,401188) := checkpoint c2417 6 (by decide) (by decide +kernel)
private theorem c2437 : reading 2437 = (360,403611) := checkpoint c2423 14 (by decide) (by decide +kernel)
private theorem c2441 : reading 2441 = (361,406048) := checkpoint c2437 4 (by decide) (by decide +kernel)
private theorem c2447 : reading 2447 = (362,408489) := checkpoint c2441 6 (by decide) (by decide +kernel)
private theorem c2459 : reading 2459 = (363,410936) := checkpoint c2447 12 (by decide) (by decide +kernel)
private theorem c2467 : reading 2467 = (364,413395) := checkpoint c2459 8 (by decide) (by decide +kernel)
private theorem c2473 : reading 2473 = (365,415862) := checkpoint c2467 6 (by decide) (by decide +kernel)
private theorem c2477 : reading 2477 = (366,418335) := checkpoint c2473 4 (by decide) (by decide +kernel)
private theorem c2503 : reading 2503 = (367,420812) := checkpoint c2477 26 (by decide) (by decide +kernel)
private theorem c2521 : reading 2521 = (368,423315) := checkpoint c2503 18 (by decide) (by decide +kernel)
private theorem c2531 : reading 2531 = (369,425836) := checkpoint c2521 10 (by decide) (by decide +kernel)
private theorem c2539 : reading 2539 = (370,428367) := checkpoint c2531 8 (by decide) (by decide +kernel)
private theorem c2543 : reading 2543 = (371,430906) := checkpoint c2539 4 (by decide) (by decide +kernel)
private theorem c2544 : reading 2544 = (372,433449) := checkpoint c2543 1 (by decide) (by decide +kernel)
private theorem c2549 : reading 2549 = (372,433449) := checkpoint c2544 5 (by decide) (by decide +kernel)
private theorem c2550 : reading 2550 = (373,435998) := checkpoint c2549 1 (by decide) (by decide +kernel)
private theorem c2551 : reading 2551 = (373,435998) := checkpoint c2550 1 (by decide) (by decide +kernel)
private theorem c2557 : reading 2557 = (374,438549) := checkpoint c2551 6 (by decide) (by decide +kernel)
private theorem c2579 : reading 2579 = (375,441106) := checkpoint c2557 22 (by decide) (by decide +kernel)
private theorem c2580 : reading 2580 = (376,443685) := checkpoint c2579 1 (by decide) (by decide +kernel)
private theorem c2591 : reading 2591 = (376,443685) := checkpoint c2580 11 (by decide) (by decide +kernel)
private theorem c2593 : reading 2593 = (377,446276) := checkpoint c2591 2 (by decide) (by decide +kernel)
private theorem c2609 : reading 2609 = (378,448869) := checkpoint c2593 16 (by decide) (by decide +kernel)
private theorem c2617 : reading 2617 = (379,451478) := checkpoint c2609 8 (by decide) (by decide +kernel)
private theorem c2621 : reading 2621 = (380,454095) := checkpoint c2617 4 (by decide) (by decide +kernel)
private theorem c2633 : reading 2633 = (381,456716) := checkpoint c2621 12 (by decide) (by decide +kernel)
private theorem c2647 : reading 2647 = (382,459349) := checkpoint c2633 14 (by decide) (by decide +kernel)
private theorem c2657 : reading 2657 = (383,461996) := checkpoint c2647 10 (by decide) (by decide +kernel)
private theorem c2658 : reading 2658 = (384,464653) := checkpoint c2657 1 (by decide) (by decide +kernel)
private theorem c2659 : reading 2659 = (384,464653) := checkpoint c2658 1 (by decide) (by decide +kernel)
private theorem c2663 : reading 2663 = (385,467312) := checkpoint c2659 4 (by decide) (by decide +kernel)
private theorem c2664 : reading 2664 = (386,469975) := checkpoint c2663 1 (by decide) (by decide +kernel)
private theorem c2671 : reading 2671 = (386,469975) := checkpoint c2664 7 (by decide) (by decide +kernel)
private theorem c2677 : reading 2677 = (387,472646) := checkpoint c2671 6 (by decide) (by decide +kernel)
private theorem c2683 : reading 2683 = (388,475323) := checkpoint c2677 6 (by decide) (by decide +kernel)
private theorem c2684 : reading 2684 = (389,478006) := checkpoint c2683 1 (by decide) (by decide +kernel)
private theorem c2687 : reading 2687 = (389,478006) := checkpoint c2684 3 (by decide) (by decide +kernel)
private theorem c2689 : reading 2689 = (390,480693) := checkpoint c2687 2 (by decide) (by decide +kernel)
private theorem c2693 : reading 2693 = (391,483382) := checkpoint c2689 4 (by decide) (by decide +kernel)
private theorem c2699 : reading 2699 = (392,486075) := checkpoint c2693 6 (by decide) (by decide +kernel)
private theorem c2707 : reading 2707 = (393,488774) := checkpoint c2699 8 (by decide) (by decide +kernel)
private theorem c2711 : reading 2711 = (394,491481) := checkpoint c2707 4 (by decide) (by decide +kernel)
private theorem c2713 : reading 2713 = (395,494192) := checkpoint c2711 2 (by decide) (by decide +kernel)
private theorem c2719 : reading 2719 = (396,496905) := checkpoint c2713 6 (by decide) (by decide +kernel)
private theorem c2729 : reading 2729 = (397,499624) := checkpoint c2719 10 (by decide) (by decide +kernel)
private theorem c2731 : reading 2731 = (398,502353) := checkpoint c2729 2 (by decide) (by decide +kernel)
private theorem c2741 : reading 2741 = (399,505084) := checkpoint c2731 10 (by decide) (by decide +kernel)
private theorem c2749 : reading 2749 = (400,507825) := checkpoint c2741 8 (by decide) (by decide +kernel)
private theorem c2753 : reading 2753 = (401,510574) := checkpoint c2749 4 (by decide) (by decide +kernel)
private theorem c2754 : reading 2754 = (402,513327) := checkpoint c2753 1 (by decide) (by decide +kernel)
private theorem c2767 : reading 2767 = (402,513327) := checkpoint c2754 13 (by decide) (by decide +kernel)
private theorem c2768 : reading 2768 = (403,516094) := checkpoint c2767 1 (by decide) (by decide +kernel)
private theorem c2777 : reading 2777 = (403,516094) := checkpoint c2768 9 (by decide) (by decide +kernel)
private theorem c2789 : reading 2789 = (404,518871) := checkpoint c2777 12 (by decide) (by decide +kernel)
private theorem c2791 : reading 2791 = (405,521660) := checkpoint c2789 2 (by decide) (by decide +kernel)
private theorem c2797 : reading 2797 = (406,524451) := checkpoint c2791 6 (by decide) (by decide +kernel)
private theorem c2798 : reading 2798 = (407,527248) := checkpoint c2797 1 (by decide) (by decide +kernel)
private theorem c2801 : reading 2801 = (407,527248) := checkpoint c2798 3 (by decide) (by decide +kernel)
private theorem c2803 : reading 2803 = (408,530049) := checkpoint c2801 2 (by decide) (by decide +kernel)
private theorem c2819 : reading 2819 = (409,532852) := checkpoint c2803 16 (by decide) (by decide +kernel)
private theorem c2820 : reading 2820 = (410,535671) := checkpoint c2819 1 (by decide) (by decide +kernel)
private theorem c2833 : reading 2833 = (410,535671) := checkpoint c2820 13 (by decide) (by decide +kernel)
private theorem c2837 : reading 2837 = (411,538504) := checkpoint c2833 4 (by decide) (by decide +kernel)
private theorem c2843 : reading 2843 = (412,541341) := checkpoint c2837 6 (by decide) (by decide +kernel)
private theorem c2851 : reading 2851 = (413,544184) := checkpoint c2843 8 (by decide) (by decide +kernel)
private theorem c2857 : reading 2857 = (414,547035) := checkpoint c2851 6 (by decide) (by decide +kernel)
private theorem c2861 : reading 2861 = (415,549892) := checkpoint c2857 4 (by decide) (by decide +kernel)
private theorem c2879 : reading 2879 = (416,552753) := checkpoint c2861 18 (by decide) (by decide +kernel)
private theorem c2887 : reading 2887 = (417,555632) := checkpoint c2879 8 (by decide) (by decide +kernel)
private theorem c2897 : reading 2897 = (418,558519) := checkpoint c2887 10 (by decide) (by decide +kernel)
private theorem c2903 : reading 2903 = (419,561416) := checkpoint c2897 6 (by decide) (by decide +kernel)
private theorem c2909 : reading 2909 = (420,564319) := checkpoint c2903 6 (by decide) (by decide +kernel)
private theorem c2917 : reading 2917 = (421,567228) := checkpoint c2909 8 (by decide) (by decide +kernel)
private theorem c2918 : reading 2918 = (422,570145) := checkpoint c2917 1 (by decide) (by decide +kernel)
private theorem c2927 : reading 2927 = (422,570145) := checkpoint c2918 9 (by decide) (by decide +kernel)
private theorem c2939 : reading 2939 = (423,573072) := checkpoint c2927 12 (by decide) (by decide +kernel)
private theorem c2940 : reading 2940 = (424,576011) := checkpoint c2939 1 (by decide) (by decide +kernel)
private theorem c2953 : reading 2953 = (424,576011) := checkpoint c2940 13 (by decide) (by decide +kernel)
private theorem c2957 : reading 2957 = (425,578964) := checkpoint c2953 4 (by decide) (by decide +kernel)
private theorem c2963 : reading 2963 = (426,581921) := checkpoint c2957 6 (by decide) (by decide +kernel)
private theorem c2969 : reading 2969 = (427,584884) := checkpoint c2963 6 (by decide) (by decide +kernel)
private theorem c2971 : reading 2971 = (428,587853) := checkpoint c2969 2 (by decide) (by decide +kernel)
private theorem c2999 : reading 2999 = (429,590824) := checkpoint c2971 28 (by decide) (by decide +kernel)
private theorem c3000 : reading 3000 = (430,593823) := checkpoint c2999 1 (by decide) (by decide +kernel)
private theorem c3001 : reading 3001 = (430,593823) := checkpoint c3000 1 (by decide) (by decide +kernel)
private theorem c3002 : reading 3002 = (431,596824) := checkpoint c3001 1 (by decide) (by decide +kernel)
private theorem c3011 : reading 3011 = (431,596824) := checkpoint c3002 9 (by decide) (by decide +kernel)
private theorem c3019 : reading 3019 = (432,599835) := checkpoint c3011 8 (by decide) (by decide +kernel)
private theorem c3023 : reading 3023 = (433,602854) := checkpoint c3019 4 (by decide) (by decide +kernel)
private theorem c3037 : reading 3037 = (434,605877) := checkpoint c3023 14 (by decide) (by decide +kernel)
private theorem c3041 : reading 3041 = (435,608914) := checkpoint c3037 4 (by decide) (by decide +kernel)
private theorem c3049 : reading 3049 = (436,611955) := checkpoint c3041 8 (by decide) (by decide +kernel)
private theorem c3061 : reading 3061 = (437,615004) := checkpoint c3049 12 (by decide) (by decide +kernel)
private theorem c3067 : reading 3067 = (438,618065) := checkpoint c3061 6 (by decide) (by decide +kernel)
private theorem c3079 : reading 3079 = (439,621132) := checkpoint c3067 12 (by decide) (by decide +kernel)
private theorem c3083 : reading 3083 = (440,624211) := checkpoint c3079 4 (by decide) (by decide +kernel)
private theorem c3089 : reading 3089 = (441,627294) := checkpoint c3083 6 (by decide) (by decide +kernel)
private theorem c3109 : reading 3109 = (442,630383) := checkpoint c3089 20 (by decide) (by decide +kernel)
private theorem c3119 : reading 3119 = (443,633492) := checkpoint c3109 10 (by decide) (by decide +kernel)
private theorem c3121 : reading 3121 = (444,636611) := checkpoint c3119 2 (by decide) (by decide +kernel)
private theorem c3122 : reading 3122 = (445,639732) := checkpoint c3121 1 (by decide) (by decide +kernel)
private theorem c3137 : reading 3137 = (445,639732) := checkpoint c3122 15 (by decide) (by decide +kernel)
private theorem c3163 : reading 3163 = (446,642869) := checkpoint c3137 26 (by decide) (by decide +kernel)
private theorem c3167 : reading 3167 = (447,646032) := checkpoint c3163 4 (by decide) (by decide +kernel)
private theorem c3168 : reading 3168 = (448,649199) := checkpoint c3167 1 (by decide) (by decide +kernel)
private theorem c3169 : reading 3169 = (448,649199) := checkpoint c3168 1 (by decide) (by decide +kernel)
private theorem c3181 : reading 3181 = (449,652368) := checkpoint c3169 12 (by decide) (by decide +kernel)
private theorem c3187 : reading 3187 = (450,655549) := checkpoint c3181 6 (by decide) (by decide +kernel)
private theorem c3188 : reading 3188 = (451,658736) := checkpoint c3187 1 (by decide) (by decide +kernel)
private theorem c3191 : reading 3191 = (451,658736) := checkpoint c3188 3 (by decide) (by decide +kernel)
private theorem c3203 : reading 3203 = (452,661927) := checkpoint c3191 12 (by decide) (by decide +kernel)
private theorem c3209 : reading 3209 = (453,665130) := checkpoint c3203 6 (by decide) (by decide +kernel)
private theorem c3210 : reading 3210 = (454,668339) := checkpoint c3209 1 (by decide) (by decide +kernel)
private theorem c3217 : reading 3217 = (454,668339) := checkpoint c3210 7 (by decide) (by decide +kernel)
private theorem c3218 : reading 3218 = (455,671556) := checkpoint c3217 1 (by decide) (by decide +kernel)
private theorem c3221 : reading 3221 = (455,671556) := checkpoint c3218 3 (by decide) (by decide +kernel)
private theorem c3229 : reading 3229 = (456,674777) := checkpoint c3221 8 (by decide) (by decide +kernel)
private theorem c3251 : reading 3251 = (457,678006) := checkpoint c3229 22 (by decide) (by decide +kernel)
private theorem c3253 : reading 3253 = (458,681257) := checkpoint c3251 2 (by decide) (by decide +kernel)
private theorem c3257 : reading 3257 = (459,684510) := checkpoint c3253 4 (by decide) (by decide +kernel)
private theorem c3259 : reading 3259 = (460,687767) := checkpoint c3257 2 (by decide) (by decide +kernel)
private theorem c3271 : reading 3271 = (461,691026) := checkpoint c3259 12 (by decide) (by decide +kernel)
private theorem c3299 : reading 3299 = (462,694297) := checkpoint c3271 28 (by decide) (by decide +kernel)
private theorem c3300 : reading 3300 = (463,697596) := checkpoint c3299 1 (by decide) (by decide +kernel)
private theorem c3301 : reading 3301 = (463,697596) := checkpoint c3300 1 (by decide) (by decide +kernel)
private theorem c3307 : reading 3307 = (464,700897) := checkpoint c3301 6 (by decide) (by decide +kernel)
private theorem c3313 : reading 3313 = (465,704204) := checkpoint c3307 6 (by decide) (by decide +kernel)
private theorem c3314 : reading 3314 = (466,707517) := checkpoint c3313 1 (by decide) (by decide +kernel)
private theorem c3319 : reading 3319 = (466,707517) := checkpoint c3314 5 (by decide) (by decide +kernel)
private theorem c3323 : reading 3323 = (467,710836) := checkpoint c3319 4 (by decide) (by decide +kernel)
private theorem c3329 : reading 3329 = (468,714159) := checkpoint c3323 6 (by decide) (by decide +kernel)
private theorem c3331 : reading 3331 = (469,717488) := checkpoint c3329 2 (by decide) (by decide +kernel)
private theorem c3343 : reading 3343 = (470,720819) := checkpoint c3331 12 (by decide) (by decide +kernel)
private theorem c3347 : reading 3347 = (471,724162) := checkpoint c3343 4 (by decide) (by decide +kernel)
private theorem c3348 : reading 3348 = (472,727509) := checkpoint c3347 1 (by decide) (by decide +kernel)
private theorem c3359 : reading 3359 = (472,727509) := checkpoint c3348 11 (by decide) (by decide +kernel)
private theorem c3360 : reading 3360 = (473,730868) := checkpoint c3359 1 (by decide) (by decide +kernel)
private theorem c3361 : reading 3361 = (473,730868) := checkpoint c3360 1 (by decide) (by decide +kernel)
private theorem c3362 : reading 3362 = (474,734229) := checkpoint c3361 1 (by decide) (by decide +kernel)
private theorem c3371 : reading 3371 = (474,734229) := checkpoint c3362 9 (by decide) (by decide +kernel)
private theorem c3373 : reading 3373 = (475,737600) := checkpoint c3371 2 (by decide) (by decide +kernel)
private theorem c3389 : reading 3389 = (476,740973) := checkpoint c3373 16 (by decide) (by decide +kernel)
private theorem c3391 : reading 3391 = (477,744362) := checkpoint c3389 2 (by decide) (by decide +kernel)
private theorem c3407 : reading 3407 = (478,747753) := checkpoint c3391 16 (by decide) (by decide +kernel)
private theorem c3413 : reading 3413 = (479,751160) := checkpoint c3407 6 (by decide) (by decide +kernel)
private theorem c3433 : reading 3433 = (480,754573) := checkpoint c3413 20 (by decide) (by decide +kernel)
private theorem c3449 : reading 3449 = (481,758006) := checkpoint c3433 16 (by decide) (by decide +kernel)
private theorem c3450 : reading 3450 = (482,761455) := checkpoint c3449 1 (by decide) (by decide +kernel)
private theorem c3457 : reading 3457 = (482,761455) := checkpoint c3450 7 (by decide) (by decide +kernel)
private theorem c3461 : reading 3461 = (483,764912) := checkpoint c3457 4 (by decide) (by decide +kernel)
private theorem c3463 : reading 3463 = (484,768373) := checkpoint c3461 2 (by decide) (by decide +kernel)
private theorem c3467 : reading 3467 = (485,771836) := checkpoint c3463 4 (by decide) (by decide +kernel)
private theorem c3469 : reading 3469 = (486,775303) := checkpoint c3467 2 (by decide) (by decide +kernel)
private theorem c3491 : reading 3491 = (487,778772) := checkpoint c3469 22 (by decide) (by decide +kernel)
private theorem c3499 : reading 3499 = (488,782263) := checkpoint c3491 8 (by decide) (by decide +kernel)
private theorem c3511 : reading 3511 = (489,785762) := checkpoint c3499 12 (by decide) (by decide +kernel)
private theorem c3517 : reading 3517 = (490,789273) := checkpoint c3511 6 (by decide) (by decide +kernel)
private theorem c3527 : reading 3527 = (491,792790) := checkpoint c3517 10 (by decide) (by decide +kernel)
private theorem c3529 : reading 3529 = (492,796317) := checkpoint c3527 2 (by decide) (by decide +kernel)
private theorem c3533 : reading 3533 = (493,799846) := checkpoint c3529 4 (by decide) (by decide +kernel)
private theorem c3539 : reading 3539 = (494,803379) := checkpoint c3533 6 (by decide) (by decide +kernel)
private theorem c3541 : reading 3541 = (495,806918) := checkpoint c3539 2 (by decide) (by decide +kernel)
private theorem c3542 : reading 3542 = (496,810459) := checkpoint c3541 1 (by decide) (by decide +kernel)
private theorem c3547 : reading 3547 = (496,810459) := checkpoint c3542 5 (by decide) (by decide +kernel)
private theorem c3548 : reading 3548 = (497,814006) := checkpoint c3547 1 (by decide) (by decide +kernel)
private theorem c3557 : reading 3557 = (497,814006) := checkpoint c3548 9 (by decide) (by decide +kernel)
private theorem c3559 : reading 3559 = (498,817563) := checkpoint c3557 2 (by decide) (by decide +kernel)
private theorem c3571 : reading 3571 = (499,821122) := checkpoint c3559 12 (by decide) (by decide +kernel)
private theorem c3572 : reading 3572 = (500,824693) := checkpoint c3571 1 (by decide) (by decide +kernel)
private theorem c3582 : reading 3582 = (501,828274) := checkpoint c3572 10 (by decide) (by decide +kernel)
private theorem c3614 : reading 3614 = (505,842670) := checkpoint c3582 32 (by decide) (by decide +kernel)
private theorem c3644 : reading 3644 = (510,860821) := checkpoint c3614 30 (by decide) (by decide +kernel)
private theorem c3660 : reading 3660 = (511,864480) := checkpoint c3644 16 (by decide) (by decide +kernel)
private theorem c3710 : reading 3710 = (518,890299) := checkpoint c3660 50 (by decide) (by decide +kernel)
private theorem c3720 : reading 3720 = (519,894018) := checkpoint c3710 10 (by decide) (by decide +kernel)
private theorem c3734 : reading 3734 = (521,901478) := checkpoint c3720 14 (by decide) (by decide +kernel)
private theorem c3798 : reading 3798 = (528,927883) := checkpoint c3734 64 (by decide) (by decide +kernel)
private theorem c3908 : reading 3908 = (540,974131) := checkpoint c3798 110 (by decide) (by decide +kernel)
private theorem c3930 : reading 3930 = (545,993730) := checkpoint c3908 22 (by decide) (by decide +kernel)
private theorem c3990 : reading 3990 = (550,1013507) := checkpoint c3930 60 (by decide) (by decide +kernel)
private theorem c4020 : reading 4020 = (555,1033550) := checkpoint c3990 30 (by decide) (by decide +kernel)
private theorem c4028 : reading 4028 = (557,1041598) := checkpoint c4020 8 (by decide) (by decide +kernel)
private theorem c4052 : reading 4052 = (559,1049698) := checkpoint c4028 24 (by decide) (by decide +kernel)
private theorem c4094 : reading 4094 = (564,1070091) := checkpoint c4052 42 (by decide) (by decide +kernel)
private theorem c4202 : reading 4202 = (575,1115676) := checkpoint c4094 108 (by decide) (by decide +kernel)
private theorem c4298 : reading 4298 = (590,1179453) := checkpoint c4202 96 (by decide) (by decide +kernel)
private theorem c4350 : reading 4350 = (594,1196805) := checkpoint c4298 52 (by decide) (by decide +kernel)
private theorem c4508 : reading 4508 = (611,1272162) := checkpoint c4350 158 (by decide) (by decide +kernel)
private theorem c4520 : reading 4520 = (614,1285711) := checkpoint c4508 12 (by decide) (by decide +kernel)
private theorem c4664 : reading 4664 = (631,1363992) := checkpoint c4520 144 (by decide) (by decide +kernel)
private theorem c4722 : reading 4722 = (636,1387459) := checkpoint c4664 58 (by decide) (by decide +kernel)
private theorem c4814 : reading 4814 = (648,1444719) := checkpoint c4722 92 (by decide) (by decide +kernel)
private theorem c4862 : reading 4862 = (651,1459228) := checkpoint c4814 48 (by decide) (by decide +kernel)
private theorem c4904 : reading 4904 = (655,1478768) := checkpoint c4862 42 (by decide) (by decide +kernel)
private theorem c4952 : reading 4952 = (662,1513291) := checkpoint c4904 48 (by decide) (by decide +kernel)
private theorem c4958 : reading 4958 = (663,1518248) := checkpoint c4952 6 (by decide) (by decide +kernel)
private theorem c4988 : reading 4988 = (667,1538144) := checkpoint c4958 30 (by decide) (by decide +kernel)
private theorem c5022 : reading 5022 = (673,1568180) := checkpoint c4988 34 (by decide) (by decide +kernel)
private theorem c5182 : reading 5182 = (690,1654953) := checkpoint c5022 160 (by decide) (by decide +kernel)
private theorem c5190 : reading 5190 = (691,1660142) := checkpoint c5182 8 (by decide) (by decide +kernel)
private theorem c5232 : reading 5232 = (695,1681006) := checkpoint c5190 42 (by decide) (by decide +kernel)
private theorem c5348 : reading 5348 = (707,1744482) := checkpoint c5232 116 (by decide) (by decide +kernel)
private theorem c5408 : reading 5408 = (713,1776800) := checkpoint c5348 60 (by decide) (by decide +kernel)
private theorem c5438 : reading 5438 = (718,1803917) := checkpoint c5408 30 (by decide) (by decide +kernel)
private theorem c5598 : reading 5598 = (738,1914203) := checkpoint c5438 160 (by decide) (by decide +kernel)
private theorem c5652 : reading 5652 = (743,1942404) := checkpoint c5598 54 (by decide) (by decide +kernel)
private theorem c5738 : reading 5738 = (754,2004973) := checkpoint c5652 86 (by decide) (by decide +kernel)
private theorem c5744 : reading 5744 = (756,2016457) := checkpoint c5738 6 (by decide) (by decide +kernel)
private theorem c5802 : reading 5802 = (761,2045360) := checkpoint c5744 58 (by decide) (by decide +kernel)
private theorem c5882 : reading 5882 = (775,2127224) := checkpoint c5802 80 (by decide) (by decide +kernel)
private theorem c5982 : reading 5982 = (782,2168747) := checkpoint c5882 100 (by decide) (by decide +kernel)
private theorem c6068 : reading 6068 = (791,2223028) := checkpoint c5982 86 (by decide) (by decide +kernel)
private theorem c6092 : reading 6092 = (795,2247360) := checkpoint c6068 24 (by decide) (by decide +kernel)
private theorem c6144 : reading 6144 = (801,2284102) := checkpoint c6092 52 (by decide) (by decide +kernel)
private theorem c6198 : reading 6198 = (805,2308786) := checkpoint c6144 54 (by decide) (by decide +kernel)
private theorem c6218 : reading 6218 = (809,2333616) := checkpoint c6198 20 (by decide) (by decide +kernel)
private theorem c6258 : reading 6258 = (813,2358570) := checkpoint c6218 40 (by decide) (by decide +kernel)
private theorem c6318 : reading 6318 = (822,2415165) := checkpoint c6258 60 (by decide) (by decide +kernel)
private theorem c6380 : reading 6380 = (832,2478689) := checkpoint c6318 62 (by decide) (by decide +kernel)
private theorem c6522 : reading 6522 = (843,2549658) := checkpoint c6380 142 (by decide) (by decide +kernel)
private theorem c6552 : reading 6552 = (846,2569285) := checkpoint c6522 30 (by decide) (by decide +kernel)
private theorem c6600 : reading 6600 = (853,2615298) := checkpoint c6552 48 (by decide) (by decide +kernel)
private theorem c6680 : reading 6680 = (861,2668486) := checkpoint c6600 80 (by decide) (by decide +kernel)
private theorem c6692 : reading 6692 = (863,2681866) := checkpoint c6680 12 (by decide) (by decide +kernel)
private theorem c6842 : reading 6842 = (881,2803792) := checkpoint c6692 150 (by decide) (by decide +kernel)
private theorem c6884 : reading 6884 = (886,2838135) := checkpoint c6842 42 (by decide) (by decide +kernel)
private theorem c6984 : reading 6984 = (898,2921483) := checkpoint c6884 100 (by decide) (by decide +kernel)
private theorem c7014 : reading 7014 = (902,2949485) := checkpoint c6984 30 (by decide) (by decide +kernel)
private theorem c7128 : reading 7128 = (913,3027278) := checkpoint c7014 114 (by decide) (by decide +kernel)
private theorem c7288 : reading 7288 = (929,3142616) := checkpoint c7128 160 (by decide) (by decide +kernel)
private theorem c7370 : reading 7370 = (938,3208583) := checkpoint c7288 82 (by decide) (by decide +kernel)
private theorem c7412 : reading 7412 = (940,3223387) := checkpoint c7370 42 (by decide) (by decide +kernel)
private theorem c7482 : reading 7482 = (947,3275562) := checkpoint c7412 70 (by decide) (by decide +kernel)
private theorem c7640 : reading 7640 = (969,3441790) := checkpoint c7482 158 (by decide) (by decide +kernel)
private theorem c7704 : reading 7704 = (978,3510885) := checkpoint c7640 64 (by decide) (by decide +kernel)
private theorem c7790 : reading 7790 = (986,3572851) := checkpoint c7704 86 (by decide) (by decide +kernel)
private theorem c7794 : reading 7794 = (987,3580644) := checkpoint c7790 4 (by decide) (by decide +kernel)
private theorem c7878 : reading 7878 = (995,3643424) := checkpoint c7794 84 (by decide) (by decide +kernel)
private theorem c7902 : reading 7902 = (998,3667087) := checkpoint c7878 24 (by decide) (by decide +kernel)
private theorem c7938 : reading 7938 = (1003,3706710) := checkpoint c7902 36 (by decide) (by decide +kernel)
private theorem c8082 : reading 8082 = (1015,3802904) := checkpoint c7938 144 (by decide) (by decide +kernel)
private theorem c8148 : reading 8148 = (1023,3867772) := checkpoint c8082 66 (by decide) (by decide +kernel)
private theorem c8222 : reading 8222 = (1031,3933290) := checkpoint c8148 74 (by decide) (by decide +kernel)
private theorem c8234 : reading 8234 = (1033,3949754) := checkpoint c8222 12 (by decide) (by decide +kernel)
private theorem c8292 : reading 8292 = (1040,4007617) := checkpoint c8234 58 (by decide) (by decide +kernel)
private theorem c8312 : reading 8312 = (1043,4032518) := checkpoint c8292 20 (by decide) (by decide +kernel)
private theorem c8364 : reading 8364 = (1047,4065880) := checkpoint c8312 52 (by decide) (by decide +kernel)
private theorem c8388 : reading 8388 = (1050,4091013) := checkpoint c8364 24 (by decide) (by decide +kernel)
private theorem c8444 : reading 8444 = (1056,4141547) := checkpoint c8388 56 (by decide) (by decide +kernel)
private theorem c8528 : reading 8528 = (1063,4200984) := checkpoint c8444 84 (by decide) (by decide +kernel)
private theorem c8564 : reading 8564 = (1067,4235166) := checkpoint c8528 36 (by decide) (by decide +kernel)
private theorem c8724 : reading 8724 = (1087,4408202) := checkpoint c8564 160 (by decide) (by decide +kernel)
private theorem c8748 : reading 8748 = (1091,4443158) := checkpoint c8724 24 (by decide) (by decide +kernel)
private theorem c8908 : reading 8908 = (1108,4593211) := checkpoint c8748 160 (by decide) (by decide +kernel)
private theorem c9014 : reading 9014 = (1121,4709822) := checkpoint c8908 106 (by decide) (by decide +kernel)
private theorem c9068 : reading 9068 = (1127,4764110) := checkpoint c9014 54 (by decide) (by decide +kernel)
private theorem c9152 : reading 9152 = (1134,4827961) := checkpoint c9068 84 (by decide) (by decide +kernel)
private theorem c9312 : reading 9312 = (1152,4994061) := checkpoint c9152 160 (by decide) (by decide +kernel)
private theorem c9342 : reading 9342 = (1156,5031381) := checkpoint c9312 30 (by decide) (by decide +kernel)
private theorem c9372 : reading 9372 = (1159,5059444) := checkpoint c9342 30 (by decide) (by decide +kernel)
private theorem c9392 : reading 9392 = (1161,5078212) := checkpoint c9372 20 (by decide) (by decide +kernel)
private theorem c9404 : reading 9404 = (1163,5097012) := checkpoint c9392 12 (by decide) (by decide +kernel)
private theorem c9420 : reading 9420 = (1165,5115844) := checkpoint c9404 16 (by decide) (by decide +kernel)
private theorem c9580 : reading 9580 = (1183,5286538) := checkpoint c9420 160 (by decide) (by decide +kernel)
private theorem c9614 : reading 9614 = (1186,5315339) := checkpoint c9580 34 (by decide) (by decide +kernel)
private theorem c9740 : reading 9740 = (1201,5460448) := checkpoint c9614 126 (by decide) (by decide +kernel)
private theorem c9818 : reading 9818 = (1211,5558266) := checkpoint c9740 78 (by decide) (by decide +kernel)
private theorem c9834 : reading 9834 = (1213,5577928) := checkpoint c9818 16 (by decide) (by decide +kernel)
private theorem c9994 : reading 9994 = (1229,5736396) := checkpoint c9834 160 (by decide) (by decide +kernel)
private theorem c10070 : reading 10070 = (1236,5806685) := checkpoint c9994 76 (by decide) (by decide +kernel)
private theorem c10142 : reading 10142 = (1245,5897674) := checkpoint c10070 72 (by decide) (by decide +kernel)
private theorem c10260 : reading 10260 = (1258,6030303) := checkpoint c10142 118 (by decide) (by decide +kernel)
private theorem c10338 : reading 10338 = (1269,6143642) := checkpoint c10260 78 (by decide) (by decide +kernel)
private theorem c10498 : reading 10498 = (1283,6289586) := checkpoint c10338 160 (by decide) (by decide +kernel)
private theorem c10502 : reading 10502 = (1285,6310586) := checkpoint c10498 4 (by decide) (by decide +kernel)
private theorem c10568 : reading 10568 = (1290,6363285) := checkpoint c10502 66 (by decide) (by decide +kernel)
private theorem c10614 : reading 10614 = (1295,6416292) := checkpoint c10568 46 (by decide) (by decide +kernel)
private theorem c10668 : reading 10668 = (1302,6490827) := checkpoint c10614 54 (by decide) (by decide +kernel)
private theorem c10772 : reading 10772 = (1312,6598073) := checkpoint c10668 104 (by decide) (by decide +kernel)
private theorem c10800 : reading 10800 = (1315,6630442) := checkpoint c10772 28 (by decide) (by decide +kernel)
private theorem c10960 : reading 10960 = (1331,6804654) := checkpoint c10800 160 (by decide) (by decide +kernel)
private theorem c11058 : reading 11058 = (1339,6892720) := checkpoint c10960 98 (by decide) (by decide +kernel)
private theorem c11070 : reading 11070 = (1341,6914848) := checkpoint c11058 12 (by decide) (by decide +kernel)
private theorem c11230 : reading 11230 = (1357,7093062) := checkpoint c11070 160 (by decide) (by decide +kernel)
private theorem c11252 : reading 11252 = (1360,7126795) := checkpoint c11230 22 (by decide) (by decide +kernel)
private theorem c11384 : reading 11384 = (1374,7285185) := checkpoint c11252 132 (by decide) (by decide +kernel)
private theorem c11412 : reading 11412 = (1377,7319388) := checkpoint c11384 28 (by decide) (by decide +kernel)
private theorem c11550 : reading 11550 = (1391,7480134) := checkpoint c11412 138 (by decide) (by decide +kernel)
private theorem c11710 : reading 11710 = (1405,7643016) := checkpoint c11550 160 (by decide) (by decide +kernel)
private theorem c11780 : reading 11780 = (1411,7713482) := checkpoint c11710 70 (by decide) (by decide +kernel)
private theorem c11904 : reading 11904 = (1426,7891043) := checkpoint c11780 124 (by decide) (by decide +kernel)
private theorem c11924 : reading 11924 = (1428,7914875) := checkpoint c11904 20 (by decide) (by decide +kernel)
private theorem c11940 : reading 11940 = (1431,7950674) := checkpoint c11924 16 (by decide) (by decide +kernel)
private theorem c12044 : reading 12044 = (1443,8094574) := checkpoint c11940 104 (by decide) (by decide +kernel)
private theorem c12204 : reading 12204 = (1459,8288586) := checkpoint c12044 160 (by decide) (by decide +kernel)
private theorem c12302 : reading 12302 = (1471,8435688) := checkpoint c12204 98 (by decide) (by decide +kernel)
private theorem c12348 : reading 12348 = (1475,8485030) := checkpoint c12302 46 (by decide) (by decide +kernel)
private theorem c12410 : reading 12410 = (1481,8559360) := checkpoint c12348 62 (by decide) (by decide +kernel)
private theorem c12422 : reading 12422 = (1483,8584194) := checkpoint c12410 12 (by decide) (by decide +kernel)
private theorem c12434 : reading 12434 = (1484,8596627) := checkpoint c12422 12 (by decide) (by decide +kernel)
private theorem c12504 : reading 12504 = (1493,8708902) := checkpoint c12434 70 (by decide) (by decide +kernel)
private theorem c12548 : reading 12548 = (1499,8784084) := checkpoint c12504 44 (by decide) (by decide +kernel)
private theorem c12672 : reading 12672 = (1514,8973307) := checkpoint c12548 124 (by decide) (by decide +kernel)
private theorem c12698 : reading 12698 = (1516,8998693) := checkpoint c12672 26 (by decide) (by decide +kernel)
private theorem c12714 : reading 12714 = (1518,9024109) := checkpoint c12698 16 (by decide) (by decide +kernel)
private theorem c12810 : reading 12810 = (1527,9139012) := checkpoint c12714 96 (by decide) (by decide +kernel)
private theorem c12968 : reading 12968 = (1544,9358257) := checkpoint c12810 158 (by decide) (by decide +kernel)
private theorem c13034 : reading 13034 = (1552,9462245) := checkpoint c12968 66 (by decide) (by decide +kernel)
private theorem c13050 : reading 13050 = (1555,9501374) := checkpoint c13034 16 (by decide) (by decide +kernel)
private theorem c13164 : reading 13164 = (1566,9645709) := checkpoint c13050 114 (by decide) (by decide +kernel)
private theorem c13314 : reading 13314 = (1581,9844318) := checkpoint c13164 150 (by decide) (by decide +kernel)
private theorem c13474 : reading 13474 = (1597,10058726) := checkpoint c13314 160 (by decide) (by decide +kernel)
private theorem c13634 : reading 13634 = (1612,10262139) := checkpoint c13474 160 (by decide) (by decide +kernel)
private theorem c13670 : reading 13670 = (1614,10289457) := checkpoint c13634 36 (by decide) (by decide +kernel)
private theorem c13830 : reading 13830 = (1634,10564213) := checkpoint c13670 160 (by decide) (by decide +kernel)
private theorem c13990 : reading 13990 = (1650,10786595) := checkpoint c13830 160 (by decide) (by decide +kernel)
private theorem c14010 : reading 14010 = (1653,10828600) := checkpoint c13990 20 (by decide) (by decide +kernel)
private theorem c14170 : reading 14170 = (1667,11025814) := checkpoint c14010 160 (by decide) (by decide +kernel)
private theorem c14244 : reading 14244 = (1673,11111032) := checkpoint c14170 74 (by decide) (by decide +kernel)
private theorem c14304 : reading 14304 = (1678,11182409) := checkpoint c14244 60 (by decide) (by decide +kernel)
private theorem c14464 : reading 14464 = (1696,11441499) := checkpoint c14304 160 (by decide) (by decide +kernel)
private theorem c14624 : reading 14624 = (1711,11659688) := checkpoint c14464 160 (by decide) (by decide +kernel)
private theorem c14732 : reading 14732 = (1724,11850461) := checkpoint c14624 108 (by decide) (by decide +kernel)
private theorem c14892 : reading 14892 = (1745,12161474) := checkpoint c14732 160 (by decide) (by decide +kernel)
private theorem c15052 : reading 15052 = (1757,12341030) := checkpoint c14892 160 (by decide) (by decide +kernel)
private theorem c15078 : reading 15078 = (1761,12401294) := checkpoint c15052 26 (by decide) (by decide +kernel)
private theorem c15238 : reading 15238 = (1778,12658943) := checkpoint c15078 160 (by decide) (by decide +kernel)
private theorem c15332 : reading 15332 = (1792,12872997) := checkpoint c15238 94 (by decide) (by decide +kernel)
private theorem c15492 : reading 15492 = (1808,13119565) := checkpoint c15332 160 (by decide) (by decide +kernel)
private theorem c15512 : reading 15512 = (1811,13166066) := checkpoint c15492 20 (by decide) (by decide +kernel)
private theorem c15602 : reading 15602 = (1819,13290578) := checkpoint c15512 90 (by decide) (by decide +kernel)
private theorem c15648 : reading 15648 = (1825,13384364) := checkpoint c15602 46 (by decide) (by decide +kernel)
private theorem c15650 : reading 15650 = (1826,13400013) := checkpoint c15648 2 (by decide) (by decide +kernel)
private theorem c15810 : reading 15810 = (1845,13699078) := checkpoint c15650 160 (by decide) (by decide +kernel)
private theorem c15970 : reading 15970 = (1859,13921570) := checkpoint c15810 160 (by decide) (by decide +kernel)
private theorem c16130 : reading 16130 = (1877,14210552) := checkpoint c15970 160 (by decide) (by decide +kernel)
private theorem c16140 : reading 16140 = (1878,14226691) := checkpoint c16130 10 (by decide) (by decide +kernel)
private theorem c16300 : reading 16300 = (1891,14437526) := checkpoint c16140 160 (by decide) (by decide +kernel)
private theorem c16362 : reading 16362 = (1897,14535528) := checkpoint c16300 62 (by decide) (by decide +kernel)
private theorem c16448 : reading 16448 = (1906,14683197) := checkpoint c16362 86 (by decide) (by decide +kernel)
private theorem c16452 : reading 16452 = (1907,14699648) := checkpoint c16448 4 (by decide) (by decide +kernel)
private theorem c16562 : reading 16562 = (1917,14864748) := checkpoint c16452 110 (by decide) (by decide +kernel)
private theorem c16650 : reading 16650 = (1925,14997630) := checkpoint c16562 88 (by decide) (by decide +kernel)
private theorem c16662 : reading 16662 = (1928,15047599) := checkpoint c16650 12 (by decide) (by decide +kernel)
private theorem c16822 : reading 16822 = (1940,15248395) := checkpoint c16662 160 (by decide) (by decide +kernel)
private theorem c16832 : reading 16832 = (1943,15298878) := checkpoint c16822 10 (by decide) (by decide +kernel)
private theorem c16938 : reading 16938 = (1954,15484763) := checkpoint c16832 106 (by decide) (by decide +kernel)
private theorem c17098 : reading 17098 = (1970,15757041) := checkpoint c16938 160 (by decide) (by decide +kernel)
private theorem c17108 : reading 17108 = (1972,15791247) := checkpoint c17098 10 (by decide) (by decide +kernel)
private theorem c17240 : reading 17240 = (1985,16014602) := checkpoint c17108 132 (by decide) (by decide +kernel)
private theorem c17400 : reading 17400 = (2001,16292020) := checkpoint c17240 160 (by decide) (by decide +kernel)
private theorem c17468 : reading 17468 = (2008,16414047) := checkpoint c17400 68 (by decide) (by decide +kernel)
private theorem c17490 : reading 17490 = (2012,16483967) := checkpoint c17468 22 (by decide) (by decide +kernel)
private theorem c17650 : reading 17650 = (2027,16747430) := checkpoint c17490 160 (by decide) (by decide +kernel)
private theorem c17714 : reading 17714 = (2034,16871199) := checkpoint c17650 64 (by decide) (by decide +kernel)
private theorem c17808 : reading 17808 = (2043,17031092) := checkpoint c17714 94 (by decide) (by decide +kernel)
private theorem c17940 : reading 17940 = (2057,17281516) := checkpoint c17808 132 (by decide) (by decide +kernel)
private theorem c18044 : reading 18044 = (2067,17461434) := checkpoint c17940 104 (by decide) (by decide +kernel)
private theorem c18128 : reading 18128 = (2077,17642280) := checkpoint c18044 84 (by decide) (by decide +kernel)
private theorem c18288 : reading 18288 = (2095,17970006) := checkpoint c18128 160 (by decide) (by decide +kernel)
private theorem c18448 : reading 18448 = (2113,18300620) := checkpoint c18288 160 (by decide) (by decide +kernel)
private theorem c18458 : reading 18458 = (2115,18337528) := checkpoint c18448 10 (by decide) (by decide +kernel)
private theorem c18618 : reading 18618 = (2129,18597040) := checkpoint c18458 160 (by decide) (by decide +kernel)
private theorem c18778 : reading 18778 = (2142,18840265) := checkpoint c18618 160 (by decide) (by decide +kernel)
private theorem c18900 : reading 18900 = (2150,18990911) := checkpoint c18778 122 (by decide) (by decide +kernel)
private theorem c18914 : reading 18914 = (2152,19028735) := checkpoint c18900 14 (by decide) (by decide +kernel)
private theorem c19074 : reading 19074 = (2166,19294713) := checkpoint c18914 160 (by decide) (by decide +kernel)
private theorem c19088 : reading 19088 = (2169,19351960) := checkpoint c19074 14 (by decide) (by decide +kernel)
private theorem c19214 : reading 19214 = (2179,19543676) := checkpoint c19088 126 (by decide) (by decide +kernel)
private theorem c19302 : reading 19302 = (2188,19717001) := checkpoint c19214 88 (by decide) (by decide +kernel)
private theorem c19404 : reading 19404 = (2197,19891276) := checkpoint c19302 102 (by decide) (by decide +kernel)
private theorem c19564 : reading 19564 = (2219,20319758) := checkpoint c19404 160 (by decide) (by decide +kernel)
private theorem c19610 : reading 19610 = (2225,20437298) := checkpoint c19564 46 (by decide) (by decide +kernel)
private theorem c19770 : reading 19770 = (2238,20693641) := checkpoint c19610 160 (by decide) (by decide +kernel)
private theorem c19854 : reading 19854 = (2246,20852181) := checkpoint c19770 84 (by decide) (by decide +kernel)
private theorem c20014 : reading 20014 = (2263,21191202) := checkpoint c19854 160 (by decide) (by decide +kernel)
private theorem c20174 : reading 20174 = (2282,21573059) := checkpoint c20014 160 (by decide) (by decide +kernel)
private theorem c20270 : reading 20270 = (2291,21755082) := checkpoint c20174 96 (by decide) (by decide +kernel)
private theorem c20354 : reading 20354 = (2299,21917690) := checkpoint c20270 84 (by decide) (by decide +kernel)
private theorem c20358 : reading 20358 = (2300,21938047) := checkpoint c20354 4 (by decide) (by decide +kernel)
private theorem c20394 : reading 20394 = (2304,22019557) := checkpoint c20358 36 (by decide) (by decide +kernel)
private theorem c20550 : reading 20550 = (2319,22326690) := checkpoint c20394 156 (by decide) (by decide +kernel)
private theorem c20682 : reading 20682 = (2329,22532858) := checkpoint c20550 132 (by decide) (by decide +kernel)
private theorem c20720 : reading 20720 = (2333,22615694) := checkpoint c20682 38 (by decide) (by decide +kernel)
private theorem c20750 : reading 20750 = (2337,22698664) := checkpoint c20720 30 (by decide) (by decide +kernel)
private theorem c20910 : reading 20910 = (2352,23011169) := checkpoint c20750 160 (by decide) (by decide +kernel)
private theorem c21012 : reading 21012 = (2362,23220803) := checkpoint c20910 102 (by decide) (by decide +kernel)
private theorem c21024 : reading 21024 = (2366,23304875) := checkpoint c21012 12 (by decide) (by decide +kernel)
private theorem c21032 : reading 21032 = (2367,23325906) := checkpoint c21024 8 (by decide) (by decide +kernel)
private theorem c21180 : reading 21180 = (2381,23621610) := checkpoint c21032 148 (by decide) (by decide +kernel)
private theorem c21284 : reading 21284 = (2391,23833916) := checkpoint c21180 104 (by decide) (by decide +kernel)
private theorem c21444 : reading 21444 = (2406,24154463) := checkpoint c21284 160 (by decide) (by decide +kernel)
private theorem c21564 : reading 21564 = (2420,24455653) := checkpoint c21444 120 (by decide) (by decide +kernel)
private theorem c21724 : reading 21724 = (2436,24801743) := checkpoint c21564 160 (by decide) (by decide +kernel)
private theorem c21768 : reading 21768 = (2442,24932221) := checkpoint c21724 44 (by decide) (by decide +kernel)
private theorem c21800 : reading 21800 = (2445,24997580) := checkpoint c21768 32 (by decide) (by decide +kernel)
private theorem c21960 : reading 21960 = (2460,25325639) := checkpoint c21800 160 (by decide) (by decide +kernel)
private theorem c21962 : reading 21962 = (2461,25347600) := checkpoint c21960 2 (by decide) (by decide +kernel)
private theorem c22112 : reading 22112 = (2479,25744452) := checkpoint c21962 150 (by decide) (by decide +kernel)
private theorem c22134 : reading 22134 = (2482,25810837) := checkpoint c22112 22 (by decide) (by decide +kernel)
private theorem c22294 : reading 22294 = (2498,26166415) := checkpoint c22134 160 (by decide) (by decide +kernel)
private theorem c22454 : reading 22454 = (2512,26479805) := checkpoint c22294 160 (by decide) (by decide +kernel)
private theorem c22614 : reading 22614 = (2525,26772738) := checkpoint c22454 160 (by decide) (by decide +kernel)
private theorem c22640 : reading 22640 = (2529,26863254) := checkpoint c22614 26 (by decide) (by decide +kernel)
private theorem c22752 : reading 22752 = (2543,27181088) := checkpoint c22640 112 (by decide) (by decide +kernel)
private theorem c22912 : reading 22912 = (2557,27500768) := checkpoint c22752 160 (by decide) (by decide +kernel)
private theorem c23030 : reading 23030 = (2570,27799567) := checkpoint c22912 118 (by decide) (by decide +kernel)
private theorem c23118 : reading 23118 = (2581,28053334) := checkpoint c23030 88 (by decide) (by decide +kernel)
private theorem c23132 : reading 23132 = (2582,28076465) := checkpoint c23118 14 (by decide) (by decide +kernel)
private theorem c23168 : reading 23168 = (2585,28145934) := checkpoint c23132 36 (by decide) (by decide +kernel)
private theorem c23228 : reading 23228 = (2592,28308333) := checkpoint c23168 60 (by decide) (by decide +kernel)
private theorem c23388 : reading 23388 = (2606,28634741) := checkpoint c23228 160 (by decide) (by decide +kernel)
private theorem c23548 : reading 23548 = (2617,28892980) := checkpoint c23388 160 (by decide) (by decide +kernel)
private theorem c23670 : reading 23670 = (2633,29270606) := checkpoint c23548 122 (by decide) (by decide +kernel)
private theorem c23830 : reading 23830 = (2650,29674383) := checkpoint c23670 160 (by decide) (by decide +kernel)
private theorem c23912 : reading 23912 = (2661,29937024) := checkpoint c23830 82 (by decide) (by decide +kernel)
private theorem c24072 : reading 24072 = (2677,30321052) := checkpoint c23912 160 (by decide) (by decide +kernel)
private theorem c24232 : reading 24232 = (2696,30779755) := checkpoint c24072 160 (by decide) (by decide +kernel)
private theorem c24330 : reading 24330 = (2702,30925419) := checkpoint c24232 98 (by decide) (by decide +kernel)
private theorem c24414 : reading 24414 = (2710,31120449) := checkpoint c24330 84 (by decide) (by decide +kernel)
private theorem c24470 : reading 24470 = (2715,31242640) := checkpoint c24414 56 (by decide) (by decide +kernel)
private theorem c24630 : reading 24630 = (2728,31561675) := checkpoint c24470 160 (by decide) (by decide +kernel)
private theorem c24684 : reading 24684 = (2733,31684996) := checkpoint c24630 54 (by decide) (by decide +kernel)
private theorem c24844 : reading 24844 = (2746,32006949) := checkpoint c24684 160 (by decide) (by decide +kernel)
private theorem c25004 : reading 25004 = (2762,32405717) := checkpoint c24844 160 (by decide) (by decide +kernel)
private theorem c25118 : reading 25118 = (2772,32656373) := checkpoint c25004 114 (by decide) (by decide +kernel)
private theorem c25154 : reading 25154 = (2776,32756921) := checkpoint c25118 36 (by decide) (by decide +kernel)
private theorem c25314 : reading 25314 = (2792,33160705) := checkpoint c25154 160 (by decide) (by decide +kernel)
private theorem c25448 : reading 25448 = (2805,33490674) := checkpoint c25314 134 (by decide) (by decide +kernel)
private theorem c25454 : reading 25454 = (2806,33516127) := checkpoint c25448 6 (by decide) (by decide +kernel)
private theorem c25602 : reading 25602 = (2819,33848078) := checkpoint c25454 148 (by decide) (by decide +kernel)
private theorem c25658 : reading 25658 = (2826,34027483) := checkpoint c25602 56 (by decide) (by decide +kernel)
private theorem c25818 : reading 25818 = (2841,34413522) := checkpoint c25658 160 (by decide) (by decide +kernel)
private theorem c25978 : reading 25978 = (2857,34827908) := checkpoint c25818 160 (by decide) (by decide +kernel)
private theorem c26042 : reading 26042 = (2865,35035996) := checkpoint c25978 64 (by decide) (by decide +kernel)
private theorem c26108 : reading 26108 = (2869,35140338) := checkpoint c26042 66 (by decide) (by decide +kernel)
private theorem c26268 : reading 26268 = (2888,35638023) := checkpoint c26108 160 (by decide) (by decide +kernel)
private theorem c26428 : reading 26428 = (2903,36033400) := checkpoint c26268 160 (by decide) (by decide +kernel)
private theorem c26450 : reading 26450 = (2906,36112717) := checkpoint c26428 22 (by decide) (by decide +kernel)
private theorem c26610 : reading 26610 = (2918,36431073) := checkpoint c26450 160 (by decide) (by decide +kernel)
private theorem c26634 : reading 26634 = (2920,36484333) := checkpoint c26610 24 (by decide) (by decide +kernel)
private theorem c26778 : reading 26778 = (2938,36965031) := checkpoint c26634 144 (by decide) (by decide +kernel)
private theorem c26938 : reading 26938 = (2954,37394789) := checkpoint c26778 160 (by decide) (by decide +kernel)
private theorem c26988 : reading 26988 = (2960,37556567) := checkpoint c26938 50 (by decide) (by decide +kernel)
private theorem c27148 : reading 27148 = (2976,37989679) := checkpoint c26988 160 (by decide) (by decide +kernel)
private theorem c27240 : reading 27240 = (2981,38125696) := checkpoint c27148 92 (by decide) (by decide +kernel)
private theorem c27400 : reading 27400 = (2994,38480651) := checkpoint c27240 160 (by decide) (by decide +kernel)
private theorem c27408 : reading 27408 = (2995,38508058) := checkpoint c27400 8 (by decide) (by decide +kernel)
private theorem c27568 : reading 27568 = (3010,38920311) := checkpoint c27408 160 (by decide) (by decide +kernel)
private theorem c27728 : reading 27728 = (3022,39252085) := checkpoint c27568 160 (by decide) (by decide +kernel)
private theorem c27794 : reading 27794 = (3034,39585203) := checkpoint c27728 66 (by decide) (by decide +kernel)
private theorem c27954 : reading 27954 = (3051,40059076) := checkpoint c27794 160 (by decide) (by decide +kernel)
private theorem c28028 : reading 28028 = (3058,40255031) := checkpoint c27954 74 (by decide) (by decide +kernel)
private theorem c28182 : reading 28182 = (3072,40648441) := checkpoint c28028 154 (by decide) (by decide +kernel)
private theorem c28230 : reading 28230 = (3077,40789484) := checkpoint c28182 48 (by decide) (by decide +kernel)
private theorem c28390 : reading 28390 = (3088,41100931) := checkpoint c28230 160 (by decide) (by decide +kernel)
private theorem c28412 : reading 28412 = (3092,41214547) := checkpoint c28390 22 (by decide) (by decide +kernel)
private theorem c28440 : reading 28440 = (3095,41299848) := checkpoint c28412 28 (by decide) (by decide +kernel)
private theorem c28600 : reading 28600 = (3112,41784901) := checkpoint c28440 160 (by decide) (by decide +kernel)
private theorem c28760 : reading 28760 = (3133,42387064) := checkpoint c28600 160 (by decide) (by decide +kernel)
private theorem c28808 : reading 28808 = (3137,42502224) := checkpoint c28760 48 (by decide) (by decide +kernel)
private theorem c28968 : reading 28968 = (3152,42935511) := checkpoint c28808 160 (by decide) (by decide +kernel)
private theorem c29128 : reading 29128 = (3164,43284043) := checkpoint c28968 160 (by decide) (by decide +kernel)
private theorem c29148 : reading 29148 = (3168,43400587) := checkpoint c29128 20 (by decide) (by decide +kernel)
private theorem c29210 : reading 29210 = (3176,43634067) := checkpoint c29148 62 (by decide) (by decide +kernel)
private theorem c29222 : reading 29222 = (3177,43663288) := checkpoint c29210 12 (by decide) (by decide +kernel)
private theorem c29382 : reading 29382 = (3190,44044189) := checkpoint c29222 160 (by decide) (by decide +kernel)
private theorem c29474 : reading 29474 = (3202,44397217) := checkpoint c29382 92 (by decide) (by decide +kernel)
private theorem c29634 : reading 29634 = (3216,44811145) := checkpoint c29474 160 (by decide) (by decide +kernel)
private theorem c29684 : reading 29684 = (3221,44959472) := checkpoint c29634 50 (by decide) (by decide +kernel)
private theorem c29844 : reading 29844 = (3232,45287007) := checkpoint c29684 160 (by decide) (by decide +kernel)
private theorem c30004 : reading 30004 = (3245,45675864) := checkpoint c29844 160 (by decide) (by decide +kernel)
private theorem c30048 : reading 30048 = (3249,45795964) := checkpoint c30004 44 (by decide) (by decide +kernel)
private theorem c30208 : reading 30208 = (3267,46338322) := checkpoint c30048 160 (by decide) (by decide +kernel)
private theorem c30368 : reading 30368 = (3282,46792659) := checkpoint c30208 160 (by decide) (by decide +kernel)
private theorem c30528 : reading 30528 = (3295,47188592) := checkpoint c30368 160 (by decide) (by decide +kernel)
private theorem c30688 : reading 30688 = (3309,47617068) := checkpoint c30528 160 (by decide) (by decide +kernel)
private theorem c30848 : reading 30848 = (3325,48109316) := checkpoint c30688 160 (by decide) (by decide +kernel)
private theorem c30854 : reading 30854 = (3327,48171020) := checkpoint c30848 6 (by decide) (by decide +kernel)
private theorem c31014 : reading 31014 = (3341,48604006) := checkpoint c30854 160 (by decide) (by decide +kernel)
private theorem c31152 : reading 31152 = (3355,49039212) := checkpoint c31014 138 (by decide) (by decide +kernel)
private theorem c31268 : reading 31268 = (3371,49538632) := checkpoint c31152 116 (by decide) (by decide +kernel)
private theorem c31428 : reading 31428 = (3385,49977428) := checkpoint c31268 160 (by decide) (by decide +kernel)
private theorem c31568 : reading 31568 = (3397,50355614) := checkpoint c31428 140 (by decide) (by decide +kernel)
private theorem c31602 : reading 31602 = (3400,50450371) := checkpoint c31568 34 (by decide) (by decide +kernel)
private theorem c31762 : reading 31762 = (3415,50925662) := checkpoint c31602 160 (by decide) (by decide +kernel)
private theorem c31922 : reading 31922 = (3427,51307720) := checkpoint c31762 160 (by decide) (by decide +kernel)
private theorem c32082 : reading 32082 = (3442,51788029) := checkpoint c31922 160 (by decide) (by decide +kernel)
private theorem c32084 : reading 32084 = (3443,51820112) := checkpoint c32082 2 (by decide) (by decide +kernel)
private theorem c32244 : reading 32244 = (3458,52302601) := checkpoint c32084 160 (by decide) (by decide +kernel)
private theorem c32354 : reading 32354 = (3470,52690243) := checkpoint c32244 110 (by decide) (by decide +kernel)
private theorem c32370 : reading 32370 = (3473,52787334) := checkpoint c32354 16 (by decide) (by decide +kernel)
private theorem c32530 : reading 32530 = (3489,53306368) := checkpoint c32370 160 (by decide) (by decide +kernel)
private theorem c32604 : reading 32604 = (3499,53632004) := checkpoint c32530 74 (by decide) (by decide +kernel)
private theorem c32764 : reading 32764 = (3512,54056763) := checkpoint c32604 160 (by decide) (by decide +kernel)
private theorem c32790 : reading 32790 = (3516,54187885) := checkpoint c32764 26 (by decide) (by decide +kernel)
private theorem c32950 : reading 32950 = (3531,54680938) := checkpoint c32790 160 (by decide) (by decide +kernel)
private theorem c33110 : reading 33110 = (3549,55275426) := checkpoint c32950 160 (by decide) (by decide +kernel)
private theorem c33270 : reading 33270 = (3562,55706753) := checkpoint c33110 160 (by decide) (by decide +kernel)
private theorem c33430 : reading 33430 = (3580,56307089) := checkpoint c33270 160 (by decide) (by decide +kernel)
private theorem c33462 : reading 33462 = (3582,56374007) := checkpoint c33430 32 (by decide) (by decide +kernel)
private theorem c33470 : reading 33470 = (3583,56407476) := checkpoint c33462 8 (by decide) (by decide +kernel)
private theorem c33564 : reading 33564 = (3592,56709131) := checkpoint c33470 94 (by decide) (by decide +kernel)
private theorem c33614 : reading 33614 = (3600,56977847) := checkpoint c33564 50 (by decide) (by decide +kernel)
private theorem c33740 : reading 33740 = (3612,57381815) := checkpoint c33614 126 (by decide) (by decide +kernel)
private theorem c33900 : reading 33900 = (3630,57990469) := checkpoint c33740 160 (by decide) (by decide +kernel)
private theorem c34060 : reading 34060 = (3643,58432216) := checkpoint c33900 160 (by decide) (by decide +kernel)
private theorem c34220 : reading 34220 = (3656,58876255) := checkpoint c34060 160 (by decide) (by decide +kernel)
private theorem c34314 : reading 34314 = (3667,59253296) := checkpoint c34220 94 (by decide) (by decide +kernel)
private theorem c34474 : reading 34474 = (3682,59769197) := checkpoint c34314 160 (by decide) (by decide +kernel)
private theorem c34634 : reading 34634 = (3699,60356556) := checkpoint c34474 160 (by decide) (by decide +kernel)
private theorem c34794 : reading 34794 = (3715,60911954) := checkpoint c34634 160 (by decide) (by decide +kernel)
private theorem c34954 : reading 34954 = (3729,61400208) := checkpoint c34794 160 (by decide) (by decide +kernel)
private theorem c35114 : reading 35114 = (3744,61925965) := checkpoint c34954 160 (by decide) (by decide +kernel)
private theorem c35274 : reading 35274 = (3757,62383408) := checkpoint c35114 160 (by decide) (by decide +kernel)
private theorem c35434 : reading 35434 = (3773,62949016) := checkpoint c35274 160 (by decide) (by decide +kernel)
private theorem c35594 : reading 35594 = (3790,63552835) := checkpoint c35434 160 (by decide) (by decide +kernel)
private theorem c35754 : reading 35754 = (3799,63873960) := checkpoint c35594 160 (by decide) (by decide +kernel)
private theorem c35870 : reading 35870 = (3811,64303790) := checkpoint c35754 116 (by decide) (by decide +kernel)
private theorem c35924 : reading 35924 = (3816,64483299) := checkpoint c35870 54 (by decide) (by decide +kernel)
private theorem c36008 : reading 36008 = (3825,64807074) := checkpoint c35924 84 (by decide) (by decide +kernel)
private theorem c36168 : reading 36168 = (3840,65348329) := checkpoint c36008 160 (by decide) (by decide +kernel)
private theorem c36328 : reading 36328 = (3855,65892194) := checkpoint c36168 160 (by decide) (by decide +kernel)
private theorem c36488 : reading 36488 = (3868,66365605) := checkpoint c36328 160 (by decide) (by decide +kernel)
private theorem c36648 : reading 36648 = (3885,66987244) := checkpoint c36488 160 (by decide) (by decide +kernel)
private theorem c36808 : reading 36808 = (3903,67648406) := checkpoint c36648 160 (by decide) (by decide +kernel)
private theorem c36900 : reading 36900 = (3912,67980107) := checkpoint c36808 92 (by decide) (by decide +kernel)
private theorem c37060 : reading 37060 = (3930,68645663) := checkpoint c36900 160 (by decide) (by decide +kernel)
private theorem c37202 : reading 37202 = (3942,69091387) := checkpoint c37060 142 (by decide) (by decide +kernel)
private theorem c37362 : reading 37362 = (3956,69613517) := checkpoint c37202 160 (by decide) (by decide +kernel)
private theorem c37508 : reading 37508 = (3970,70137681) := checkpoint c37362 146 (by decide) (by decide +kernel)
private theorem c37668 : reading 37668 = (3990,70889373) := checkpoint c37508 160 (by decide) (by decide +kernel)
private theorem c37828 : reading 37828 = (4000,71266907) := checkpoint c37668 160 (by decide) (by decide +kernel)
private theorem c37988 : reading 37988 = (4014,71797567) := checkpoint c37828 160 (by decide) (by decide +kernel)
private theorem c38148 : reading 38148 = (4025,72216082) := checkpoint c37988 160 (by decide) (by decide +kernel)
private theorem c38308 : reading 38308 = (4043,72904128) := checkpoint c38148 160 (by decide) (by decide +kernel)
private theorem c38468 : reading 38468 = (4058,73479947) := checkpoint c38308 160 (by decide) (by decide +kernel)
private theorem c38628 : reading 38628 = (4068,73865661) := checkpoint c38468 160 (by decide) (by decide +kernel)
private theorem c38788 : reading 38788 = (4087,74601008) := checkpoint c38628 160 (by decide) (by decide +kernel)
private theorem c38948 : reading 38948 = (4102,75184035) := checkpoint c38788 160 (by decide) (by decide +kernel)
private theorem c39108 : reading 39108 = (4117,75769536) := checkpoint c38948 160 (by decide) (by decide +kernel)
private theorem c39192 : reading 39192 = (4126,76121893) := checkpoint c39108 84 (by decide) (by decide +kernel)
private theorem c39352 : reading 39352 = (4142,76750169) := checkpoint c39192 160 (by decide) (by decide +kernel)
private theorem c39410 : reading 39410 = (4149,77025828) := checkpoint c39352 58 (by decide) (by decide +kernel)
private theorem c39570 : reading 39570 = (4163,77578808) := checkpoint c39410 160 (by decide) (by decide +kernel)
private theorem c39730 : reading 39730 = (4176,78094403) := checkpoint c39570 160 (by decide) (by decide +kernel)
private theorem c39890 : reading 39890 = (4195,78851024) := checkpoint c39730 160 (by decide) (by decide +kernel)
private theorem c40050 : reading 40050 = (4208,79370795) := checkpoint c39890 160 (by decide) (by decide +kernel)
private theorem c40094 : reading 40094 = (4211,79491038) := checkpoint c40050 44 (by decide) (by decide +kernel)
private theorem c40254 : reading 40254 = (4228,80173997) := checkpoint c40094 160 (by decide) (by decide +kernel)
private theorem c40414 : reading 40414 = (4236,80496645) := checkpoint c40254 160 (by decide) (by decide +kernel)
private theorem c40574 : reading 40574 = (4252,81144437) := checkpoint c40414 160 (by decide) (by decide +kernel)
private theorem c40734 : reading 40734 = (4264,81632095) := checkpoint c40574 160 (by decide) (by decide +kernel)
private theorem c40824 : reading 40824 = (4274,82039921) := checkpoint c40734 90 (by decide) (by decide +kernel)
private theorem c40984 : reading 40984 = (4290,82694251) := checkpoint c40824 160 (by decide) (by decide +kernel)
private theorem c41078 : reading 41078 = (4299,83063566) := checkpoint c40984 94 (by decide) (by decide +kernel)
private theorem c41162 : reading 41162 = (4307,83392602) := checkpoint c41078 84 (by decide) (by decide +kernel)
private theorem c41322 : reading 41322 = (4324,84093471) := checkpoint c41162 160 (by decide) (by decide +kernel)
private theorem c41342 : reading 41342 = (4326,84176145) := checkpoint c41322 20 (by decide) (by decide +kernel)
private theorem c41502 : reading 41502 = (4339,84714566) := checkpoint c41342 160 (by decide) (by decide +kernel)
private theorem c41662 : reading 41662 = (4359,85546312) := checkpoint c41502 160 (by decide) (by decide +kernel)
private theorem c41822 : reading 41822 = (4372,86089025) := checkpoint c41662 160 (by decide) (by decide +kernel)
private theorem c41912 : reading 41912 = (4382,86507801) := checkpoint c41822 90 (by decide) (by decide +kernel)
private theorem c42072 : reading 42072 = (4399,87221664) := checkpoint c41912 160 (by decide) (by decide +kernel)
private theorem c42188 : reading 42188 = (4410,87685153) := checkpoint c42072 116 (by decide) (by decide +kernel)
private theorem c42348 : reading 42348 = (4426,88361373) := checkpoint c42188 160 (by decide) (by decide +kernel)
private theorem c42408 : reading 42408 = (4434,88700431) := checkpoint c42348 60 (by decide) (by decide +kernel)
private theorem c42568 : reading 42568 = (4450,89380001) := checkpoint c42408 160 (by decide) (by decide +kernel)
private theorem c42644 : reading 42644 = (4457,89678202) := checkpoint c42568 76 (by decide) (by decide +kernel)
private theorem c42804 : reading 42804 = (4476,90489971) := checkpoint c42644 160 (by decide) (by decide +kernel)
private theorem c42964 : reading 42964 = (4491,91133322) := checkpoint c42804 160 (by decide) (by decide +kernel)
private theorem c43124 : reading 43124 = (4505,91735872) := checkpoint c42964 160 (by decide) (by decide +kernel)
private theorem c43284 : reading 43284 = (4517,92254364) := checkpoint c43124 160 (by decide) (by decide +kernel)
private theorem c43444 : reading 43444 = (4529,92774808) := checkpoint c43284 160 (by decide) (by decide +kernel)
private theorem c43604 : reading 43604 = (4542,93340701) := checkpoint c43444 160 (by decide) (by decide +kernel)
private theorem c43764 : reading 43764 = (4557,93995772) := checkpoint c43604 160 (by decide) (by decide +kernel)
private theorem c43892 : reading 43892 = (4568,94477783) := checkpoint c43764 128 (by decide) (by decide +kernel)
private theorem c43992 : reading 43992 = (4578,94917367) := checkpoint c43892 100 (by decide) (by decide +kernel)
private theorem c44152 : reading 44152 = (4595,95666572) := checkpoint c43992 160 (by decide) (by decide +kernel)
private theorem c44270 : reading 44270 = (4608,96241407) := checkpoint c44152 118 (by decide) (by decide +kernel)
private theorem c44430 : reading 44430 = (4619,96729182) := checkpoint c44270 160 (by decide) (by decide +kernel)
private theorem c44520 : reading 44520 = (4627,97085082) := checkpoint c44430 90 (by decide) (by decide +kernel)
private theorem c44680 : reading 44680 = (4643,97798594) := checkpoint c44520 160 (by decide) (by decide +kernel)
private theorem c44840 : reading 44840 = (4659,98514672) := checkpoint c44680 160 (by decide) (by decide +kernel)
private theorem c45000 : reading 45000 = (4675,99233400) := checkpoint c44840 160 (by decide) (by decide +kernel)
private theorem c45128 : reading 45128 = (4684,99639061) := checkpoint c45000 128 (by decide) (by decide +kernel)
private theorem c45288 : reading 45288 = (4697,100226660) := checkpoint c45128 160 (by decide) (by decide +kernel)
private theorem c45344 : reading 45344 = (4706,100634535) := checkpoint c45288 56 (by decide) (by decide +kernel)
private theorem c45434 : reading 45434 = (4713,100952338) := checkpoint c45344 90 (by decide) (by decide +kernel)
private theorem c45590 : reading 45590 = (4726,101544201) := checkpoint c45434 156 (by decide) (by decide +kernel)
private theorem c45750 : reading 45750 = (4738,102092193) := checkpoint c45590 160 (by decide) (by decide +kernel)
private theorem c45910 : reading 45910 = (4754,102825337) := checkpoint c45750 160 (by decide) (by decide +kernel)
private theorem c46070 : reading 46070 = (4766,103377289) := checkpoint c45910 160 (by decide) (by decide +kernel)
private theorem c46230 : reading 46230 = (4782,104115691) := checkpoint c46070 160 (by decide) (by decide +kernel)
private theorem c46390 : reading 46390 = (4795,104717674) := checkpoint c46230 160 (by decide) (by decide +kernel)
private theorem c46550 : reading 46550 = (4810,105414745) := checkpoint c46390 160 (by decide) (by decide +kernel)
private theorem c46710 : reading 46710 = (4827,106207512) := checkpoint c46550 160 (by decide) (by decide +kernel)
private theorem c46870 : reading 46870 = (4843,106956252) := checkpoint c46710 160 (by decide) (by decide +kernel)
private theorem c47030 : reading 47030 = (4852,107378735) := checkpoint c46870 160 (by decide) (by decide +kernel)
private theorem c47190 : reading 47190 = (4868,108132531) := checkpoint c47030 160 (by decide) (by decide +kernel)
private theorem c47350 : reading 47350 = (4881,108747140) := checkpoint c47190 160 (by decide) (by decide +kernel)
private theorem c47510 : reading 47510 = (4897,109505934) := checkpoint c47350 160 (by decide) (by decide +kernel)
private theorem c47670 : reading 47670 = (4914,110314943) := checkpoint c47510 160 (by decide) (by decide +kernel)
private theorem c47830 : reading 47830 = (4930,111078965) := checkpoint c47670 160 (by decide) (by decide +kernel)
private theorem c47990 : reading 47990 = (4946,111845643) := checkpoint c47830 160 (by decide) (by decide +kernel)
private theorem c48150 : reading 48150 = (4957,112374484) := checkpoint c47990 160 (by decide) (by decide +kernel)
private theorem c48310 : reading 48310 = (4970,113001377) := checkpoint c48150 160 (by decide) (by decide +kernel)
private theorem c48464 : reading 48464 = (4984,113678761) := checkpoint c48310 154 (by decide) (by decide +kernel)
private theorem c48624 : reading 48624 = (5002,114552501) := checkpoint c48464 160 (by decide) (by decide +kernel)
private theorem c48784 : reading 48784 = (5016,115234547) := checkpoint c48624 160 (by decide) (by decide +kernel)
private theorem c48944 : reading 48944 = (5030,115918385) := checkpoint c48784 160 (by decide) (by decide +kernel)
private theorem c49104 : reading 49104 = (5046,116702723) := checkpoint c48944 160 (by decide) (by decide +kernel)
private theorem c49264 : reading 49264 = (5063,117538754) := checkpoint c49104 160 (by decide) (by decide +kernel)
private theorem c49424 : reading 49424 = (5078,118279037) := checkpoint c49264 160 (by decide) (by decide +kernel)
private theorem c49584 : reading 49584 = (5093,119021504) := checkpoint c49424 160 (by decide) (by decide +kernel)
private theorem c49744 : reading 49744 = (5108,119766511) := checkpoint c49584 160 (by decide) (by decide +kernel)
private theorem c49904 : reading 49904 = (5123,120513782) := checkpoint c49744 160 (by decide) (by decide +kernel)
private theorem c49958 : reading 49958 = (5130,120863325) := checkpoint c49904 54 (by decide) (by decide +kernel)
private theorem c50118 : reading 50118 = (5145,121614074) := checkpoint c49958 160 (by decide) (by decide +kernel)
private theorem c50278 : reading 50278 = (5160,122366895) := checkpoint c50118 160 (by decide) (by decide +kernel)
private theorem c50438 : reading 50438 = (5175,123122228) := checkpoint c50278 160 (by decide) (by decide +kernel)
private theorem c50598 : reading 50598 = (5190,123880163) := checkpoint c50438 160 (by decide) (by decide +kernel)
private theorem c50758 : reading 50758 = (5200,124386965) := checkpoint c50598 160 (by decide) (by decide +kernel)
private theorem c50918 : reading 50918 = (5214,125098703) := checkpoint c50758 160 (by decide) (by decide +kernel)
private theorem c51078 : reading 51078 = (5229,125863698) := checkpoint c50918 160 (by decide) (by decide +kernel)
private theorem c51204 : reading 51204 = (5240,126426477) := checkpoint c51078 126 (by decide) (by decide +kernel)
private theorem c51364 : reading 51364 = (5255,127195870) := checkpoint c51204 160 (by decide) (by decide +kernel)
private theorem c51524 : reading 51524 = (5274,128173529) := checkpoint c51364 160 (by decide) (by decide +kernel)
private theorem c51680 : reading 51680 = (5289,128947678) := checkpoint c51524 156 (by decide) (by decide +kernel)
private theorem c51840 : reading 51840 = (5304,129724189) := checkpoint c51680 160 (by decide) (by decide +kernel)
private theorem c51972 : reading 51972 = (5316,130347043) := checkpoint c51840 132 (by decide) (by decide +kernel)
private theorem c52104 : reading 52104 = (5328,130971469) := checkpoint c51972 132 (by decide) (by decide +kernel)
private theorem c52182 : reading 52182 = (5335,131336538) := checkpoint c52104 78 (by decide) (by decide +kernel)
private theorem c52238 : reading 52238 = (5340,131597571) := checkpoint c52182 56 (by decide) (by decide +kernel)
private theorem c52398 : reading 52398 = (5355,132382364) := checkpoint c52238 160 (by decide) (by decide +kernel)
private theorem c52558 : reading 52558 = (5366,132959891) := checkpoint c52398 160 (by decide) (by decide +kernel)
private theorem c52718 : reading 52718 = (5381,133749406) := checkpoint c52558 160 (by decide) (by decide +kernel)
private theorem c52878 : reading 52878 = (5394,134435637) := checkpoint c52718 160 (by decide) (by decide +kernel)
private theorem c52904 : reading 52904 = (5399,134700092) := checkpoint c52878 26 (by decide) (by decide +kernel)
private theorem c53064 : reading 53064 = (5412,135388857) := checkpoint c52904 160 (by decide) (by decide +kernel)
private theorem c53224 : reading 53224 = (5429,136292120) := checkpoint c53064 160 (by decide) (by decide +kernel)
private theorem c53384 : reading 53384 = (5444,137091647) := checkpoint c53224 160 (by decide) (by decide +kernel)
private theorem c53544 : reading 53544 = (5455,137679632) := checkpoint c53384 160 (by decide) (by decide +kernel)
private theorem c53704 : reading 53704 = (5473,138644826) := checkpoint c53544 160 (by decide) (by decide +kernel)
private theorem c53864 : reading 53864 = (5487,139397906) := checkpoint c53704 160 (by decide) (by decide +kernel)
private theorem c54024 : reading 54024 = (5503,140260982) := checkpoint c53864 160 (by decide) (by decide +kernel)
private theorem c54184 : reading 54184 = (5516,140964457) := checkpoint c54024 160 (by decide) (by decide +kernel)
private theorem c54288 : reading 54288 = (5522,141289951) := checkpoint c54184 104 (by decide) (by decide +kernel)
private theorem c54448 : reading 54448 = (5540,142268697) := checkpoint c54288 160 (by decide) (by decide +kernel)
private theorem c54608 : reading 54608 = (5557,143195736) := checkpoint c54448 160 (by decide) (by decide +kernel)
private theorem c54768 : reading 54768 = (5571,143961290) := checkpoint c54608 160 (by decide) (by decide +kernel)
private theorem c54928 : reading 54928 = (5584,144674311) := checkpoint c54768 160 (by decide) (by decide +kernel)
private theorem c55088 : reading 55088 = (5599,145499496) := checkpoint c54928 160 (by decide) (by decide +kernel)
private theorem c55248 : reading 55248 = (5613,146271962) := checkpoint c55088 160 (by decide) (by decide +kernel)
private theorem c55408 : reading 55408 = (5626,146991261) := checkpoint c55248 160 (by decide) (by decide +kernel)
private theorem c55568 : reading 55568 = (5637,147601594) := checkpoint c55408 160 (by decide) (by decide +kernel)
private theorem c55728 : reading 55728 = (5656,148658999) := checkpoint c55568 160 (by decide) (by decide +kernel)
private theorem c55888 : reading 55888 = (5671,149496182) := checkpoint c55728 160 (by decide) (by decide +kernel)
private theorem c56048 : reading 56048 = (5687,150391476) := checkpoint c55888 160 (by decide) (by decide +kernel)
private theorem c56208 : reading 56208 = (5702,151233427) := checkpoint c56048 160 (by decide) (by decide +kernel)
private theorem c56368 : reading 56368 = (5713,151852462) := checkpoint c56208 160 (by decide) (by decide +kernel)
private theorem c56528 : reading 56528 = (5733,152981510) := checkpoint c56368 160 (by decide) (by decide +kernel)
private theorem c56688 : reading 56688 = (5748,153830707) := checkpoint c56528 160 (by decide) (by decide +kernel)
private theorem c56822 : reading 56822 = (5762,154625399) := checkpoint c56688 134 (by decide) (by decide +kernel)
private theorem c56982 : reading 56982 = (5778,155535885) := checkpoint c56822 160 (by decide) (by decide +kernel)
private theorem c57142 : reading 57142 = (5794,156448865) := checkpoint c56982 160 (by decide) (by decide +kernel)
private theorem c57204 : reading 57204 = (5802,156906259) := checkpoint c57142 62 (by decide) (by decide +kernel)
private theorem c57364 : reading 57364 = (5816,157708221) := checkpoint c57204 160 (by decide) (by decide +kernel)
private theorem c57524 : reading 57524 = (5828,158397377) := checkpoint c57364 160 (by decide) (by decide +kernel)
private theorem c57684 : reading 57684 = (5842,159203827) := checkpoint c57524 160 (by decide) (by decide +kernel)
private theorem c57844 : reading 57844 = (5860,160243505) := checkpoint c57684 160 (by decide) (by decide +kernel)
private theorem c58004 : reading 58004 = (5873,160996416) := checkpoint c57844 160 (by decide) (by decide +kernel)
private theorem c58164 : reading 58164 = (5889,161925736) := checkpoint c58004 160 (by decide) (by decide +kernel)
private theorem c58324 : reading 58324 = (5905,162857446) := checkpoint c58164 160 (by decide) (by decide +kernel)
private theorem c58484 : reading 58484 = (5922,163850445) := checkpoint c58324 160 (by decide) (by decide +kernel)
private theorem c58644 : reading 58644 = (5933,164494752) := checkpoint c58484 160 (by decide) (by decide +kernel)
private theorem c58804 : reading 58804 = (5948,165375607) := checkpoint c58644 160 (by decide) (by decide +kernel)
private theorem c58964 : reading 58964 = (5959,166023618) := checkpoint c58804 160 (by decide) (by decide +kernel)
private theorem c59124 : reading 59124 = (5979,167204596) := checkpoint c58964 160 (by decide) (by decide +kernel)
private theorem c59284 : reading 59284 = (5995,168151980) := checkpoint c59124 160 (by decide) (by decide +kernel)
private theorem c59444 : reading 59444 = (6010,169042773) := checkpoint c59284 160 (by decide) (by decide +kernel)
private theorem c59604 : reading 59604 = (6023,169816408) := checkpoint c59444 160 (by decide) (by decide +kernel)
private theorem c59764 : reading 59764 = (6041,170890620) := checkpoint c59604 160 (by decide) (by decide +kernel)
private theorem c59924 : reading 59924 = (6051,171488950) := checkpoint c59764 160 (by decide) (by decide +kernel)
private theorem c60084 : reading 60084 = (6064,172269035) := checkpoint c59924 160 (by decide) (by decide +kernel)
private theorem c60244 : reading 60244 = (6079,173171220) := checkpoint c60084 160 (by decide) (by decide +kernel)
private theorem c60344 : reading 60344 = (6089,173774168) := checkpoint c60244 100 (by decide) (by decide +kernel)
private theorem c60504 : reading 60504 = (6100,174438853) := checkpoint c60344 160 (by decide) (by decide +kernel)
private theorem c60664 : reading 60664 = (6116,175408481) := checkpoint c60504 160 (by decide) (by decide +kernel)
private theorem c60824 : reading 60824 = (6131,176319726) := checkpoint c60664 160 (by decide) (by decide +kernel)
private theorem c60984 : reading 60984 = (6145,177172496) := checkpoint c60824 160 (by decide) (by decide +kernel)
private theorem c61144 : reading 61144 = (6157,177905294) := checkpoint c60984 160 (by decide) (by decide +kernel)
private theorem c61304 : reading 61304 = (6168,178578817) := checkpoint c61144 160 (by decide) (by decide +kernel)
private theorem c61464 : reading 61464 = (6181,179376776) := checkpoint c61304 160 (by decide) (by decide +kernel)
private theorem c61624 : reading 61624 = (6198,180422887) := checkpoint c61464 160 (by decide) (by decide +kernel)
private theorem c61784 : reading 61784 = (6215,181471602) := checkpoint c61624 160 (by decide) (by decide +kernel)
private theorem c61934 : reading 61934 = (6225,182090294) := checkpoint c61784 150 (by decide) (by decide +kernel)
private theorem c62094 : reading 62094 = (6241,183082488) := checkpoint c61934 160 (by decide) (by decide +kernel)
private theorem c62254 : reading 62254 = (6256,184015011) := checkpoint c62094 160 (by decide) (by decide +kernel)
private theorem c62414 : reading 62414 = (6267,184700626) := checkpoint c62254 160 (by decide) (by decide +kernel)
private theorem c62574 : reading 62574 = (6281,185575514) := checkpoint c62414 160 (by decide) (by decide +kernel)
private theorem c62734 : reading 62734 = (6296,186515239) := checkpoint c62574 160 (by decide) (by decide +kernel)
private theorem c62894 : reading 62894 = (6308,187268961) := checkpoint c62734 160 (by decide) (by decide +kernel)
private theorem c63054 : reading 63054 = (6322,188150417) := checkpoint c62894 160 (by decide) (by decide +kernel)
private theorem c63214 : reading 63214 = (6336,189034201) := checkpoint c63054 160 (by decide) (by decide +kernel)
private theorem c63374 : reading 63374 = (6350,189920583) := checkpoint c63214 160 (by decide) (by decide +kernel)
private theorem c63534 : reading 63534 = (6368,191062731) := checkpoint c63374 160 (by decide) (by decide +kernel)
private theorem c63694 : reading 63694 = (6386,192207921) := checkpoint c63534 160 (by decide) (by decide +kernel)
private theorem c63720 : reading 63720 = (6390,192462749) := checkpoint c63694 26 (by decide) (by decide +kernel)
private theorem c63880 : reading 63880 = (6406,193483551) := checkpoint c63720 160 (by decide) (by decide +kernel)
private theorem c64040 : reading 64040 = (6418,194251233) := checkpoint c63880 160 (by decide) (by decide +kernel)
private theorem c64200 : reading 64200 = (6430,195020775) := checkpoint c64040 160 (by decide) (by decide +kernel)
private theorem c64360 : reading 64360 = (6442,195792099) := checkpoint c64200 160 (by decide) (by decide +kernel)
private theorem c64520 : reading 64520 = (6454,196565415) := checkpoint c64360 160 (by decide) (by decide +kernel)
private theorem c64680 : reading 64680 = (6469,197534656) := checkpoint c64520 160 (by decide) (by decide +kernel)
private theorem c64840 : reading 64840 = (6479,198182270) := checkpoint c64680 160 (by decide) (by decide +kernel)
private theorem c65000 : reading 65000 = (6493,199091012) := checkpoint c64840 160 (by decide) (by decide +kernel)
private theorem c65160 : reading 65160 = (6510,200197361) := checkpoint c65000 160 (by decide) (by decide +kernel)
private theorem c65320 : reading 65320 = (6524,201110571) := checkpoint c65160 160 (by decide) (by decide +kernel)
private theorem c65480 : reading 65480 = (6539,202091550) := checkpoint c65320 160 (by decide) (by decide +kernel)
private theorem c65640 : reading 65640 = (6556,203206211) := checkpoint c65480 160 (by decide) (by decide +kernel)
private theorem c65800 : reading 65800 = (6572,204257573) := checkpoint c65640 160 (by decide) (by decide +kernel)
private theorem c65960 : reading 65960 = (6587,205245742) := checkpoint c65800 160 (by decide) (by decide +kernel)
private theorem c66120 : reading 66120 = (6602,206236445) := checkpoint c65960 160 (by decide) (by decide +kernel)
private theorem c66280 : reading 66280 = (6611,206832186) := checkpoint c66120 160 (by decide) (by decide +kernel)
private theorem c66440 : reading 66440 = (6624,207694907) := checkpoint c66280 160 (by decide) (by decide +kernel)
private theorem c66600 : reading 66600 = (6640,208759241) := checkpoint c66440 160 (by decide) (by decide +kernel)
private theorem c66760 : reading 66760 = (6654,209692871) := checkpoint c66600 160 (by decide) (by decide +kernel)
private theorem c66920 : reading 66920 = (6667,210561828) := checkpoint c66760 160 (by decide) (by decide +kernel)
private theorem c67080 : reading 67080 = (6684,211700849) := checkpoint c66920 160 (by decide) (by decide +kernel)
private theorem c67240 : reading 67240 = (6700,212775609) := checkpoint c67080 160 (by decide) (by decide +kernel)
private theorem c67400 : reading 67400 = (6712,213583447) := checkpoint c67240 160 (by decide) (by decide +kernel)
private theorem c67560 : reading 67560 = (6731,214865524) := checkpoint c67400 160 (by decide) (by decide +kernel)
private theorem c67720 : reading 67720 = (6743,215677032) := checkpoint c67560 160 (by decide) (by decide +kernel)
private theorem c67880 : reading 67880 = (6760,216829427) := checkpoint c67720 160 (by decide) (by decide +kernel)
private theorem c68040 : reading 68040 = (6775,217848642) := checkpoint c67880 160 (by decide) (by decide +kernel)
private theorem c68200 : reading 68200 = (6787,218665896) := checkpoint c68040 160 (by decide) (by decide +kernel)
private theorem c68210 : reading 68210 = (6789,218802312) := checkpoint c68200 10 (by decide) (by decide +kernel)
private theorem c68370 : reading 68370 = (6799,219485022) := checkpoint c68210 160 (by decide) (by decide +kernel)
private theorem c68530 : reading 68530 = (6814,220511899) := checkpoint c68370 160 (by decide) (by decide +kernel)
private theorem c68690 : reading 68690 = (6827,221403838) := checkpoint c68530 160 (by decide) (by decide +kernel)
private theorem c68814 : reading 68814 = (6839,222228838) := checkpoint c68690 124 (by decide) (by decide +kernel)
private theorem c68974 : reading 68974 = (6853,223193354) := checkpoint c68814 160 (by decide) (by decide +kernel)
private theorem c69134 : reading 69134 = (6865,224021994) := checkpoint c68974 160 (by decide) (by decide +kernel)
private theorem c69294 : reading 69294 = (6880,225060103) := checkpoint c69134 160 (by decide) (by decide +kernel)
private theorem c69454 : reading 69454 = (6893,225962034) := checkpoint c69294 160 (by decide) (by decide +kernel)
private theorem c69614 : reading 69614 = (6905,226796044) := checkpoint c69454 160 (by decide) (by decide +kernel)
private theorem c69774 : reading 69774 = (6917,227632522) := checkpoint c69614 160 (by decide) (by decide +kernel)
private theorem c69934 : reading 69934 = (6931,228610530) := checkpoint c69774 160 (by decide) (by decide +kernel)
private theorem c70094 : reading 70094 = (6944,229520747) := checkpoint c69934 160 (by decide) (by decide +kernel)
private theorem c70254 : reading 70254 = (6964,230924245) := checkpoint c70094 160 (by decide) (by decide +kernel)
private theorem c70414 : reading 70414 = (6976,231768249) := checkpoint c70254 160 (by decide) (by decide +kernel)
private theorem c70574 : reading 70574 = (6992,232896131) := checkpoint c70414 160 (by decide) (by decide +kernel)
private theorem c70734 : reading 70734 = (7006,233885245) := checkpoint c70574 160 (by decide) (by decide +kernel)
private theorem c70894 : reading 70894 = (7019,234806066) := checkpoint c70734 160 (by decide) (by decide +kernel)
private theorem c71054 : reading 71054 = (7036,236012503) := checkpoint c70894 160 (by decide) (by decide +kernel)
private theorem c71214 : reading 71214 = (7050,237008391) := checkpoint c71054 160 (by decide) (by decide +kernel)
private theorem c71318 : reading 71318 = (7059,237649788) := checkpoint c71214 104 (by decide) (by decide +kernel)
private theorem c71478 : reading 71478 = (7080,239149003) := checkpoint c71318 160 (by decide) (by decide +kernel)
private theorem c71638 : reading 71638 = (7092,240007587) := checkpoint c71478 160 (by decide) (by decide +kernel)
private theorem c71798 : reading 71798 = (7105,240939878) := checkpoint c71638 160 (by decide) (by decide +kernel)
private theorem c71958 : reading 71958 = (7122,242161765) := checkpoint c71798 160 (by decide) (by decide +kernel)
private theorem c72118 : reading 72118 = (7140,243458497) := checkpoint c71958 160 (by decide) (by decide +kernel)
private theorem c72278 : reading 72278 = (7155,244541738) := checkpoint c72118 160 (by decide) (by decide +kernel)
private theorem c72438 : reading 72438 = (7166,245337657) := checkpoint c72278 160 (by decide) (by decide +kernel)
private theorem c72598 : reading 72598 = (7178,246207795) := checkpoint c72438 160 (by decide) (by decide +kernel)
private theorem c72758 : reading 72758 = (7195,247443286) := checkpoint c72598 160 (by decide) (by decide +kernel)
private theorem c72918 : reading 72918 = (7209,248463236) := checkpoint c72758 160 (by decide) (by decide +kernel)
private theorem c73078 : reading 73078 = (7226,249704119) := checkpoint c72918 160 (by decide) (by decide +kernel)
private theorem c73238 : reading 73238 = (7235,250362418) := checkpoint c73078 160 (by decide) (by decide +kernel)
private theorem c73310 : reading 73310 = (7241,250802100) := checkpoint c73238 72 (by decide) (by decide +kernel)
private theorem c73470 : reading 73470 = (7254,251756151) := checkpoint c73310 160 (by decide) (by decide +kernel)
private theorem c73630 : reading 73630 = (7270,252932981) := checkpoint c73470 160 (by decide) (by decide +kernel)
private theorem c73790 : reading 73790 = (7285,254038556) := checkpoint c73630 160 (by decide) (by decide +kernel)
private theorem c73950 : reading 73950 = (7297,254925066) := checkpoint c73790 160 (by decide) (by decide +kernel)
private theorem c74110 : reading 74110 = (7311,255961554) := checkpoint c73950 160 (by decide) (by decide +kernel)
private theorem c74270 : reading 74270 = (7326,257074347) := checkpoint c74110 160 (by decide) (by decide +kernel)
private theorem c74430 : reading 74430 = (7342,258263911) := checkpoint c74270 160 (by decide) (by decide +kernel)
private theorem c74590 : reading 74590 = (7357,259381648) := checkpoint c74430 160 (by decide) (by decide +kernel)
private theorem c74750 : reading 74750 = (7371,260427190) := checkpoint c74590 160 (by decide) (by decide +kernel)
private theorem c74910 : reading 74910 = (7388,261699417) := checkpoint c74750 160 (by decide) (by decide +kernel)
private theorem c75070 : reading 75070 = (7399,262524250) := checkpoint c74910 160 (by decide) (by decide +kernel)
private theorem c75230 : reading 75230 = (7414,263651761) := checkpoint c75070 160 (by decide) (by decide +kernel)
private theorem c75390 : reading 75390 = (7428,264706217) := checkpoint c75230 160 (by decide) (by decide +kernel)
private theorem c75550 : reading 75550 = (7442,265762841) := checkpoint c75390 160 (by decide) (by decide +kernel)
private theorem c75710 : reading 75710 = (7460,267124281) := checkpoint c75550 160 (by decide) (by decide +kernel)
private theorem c75870 : reading 75870 = (7473,268109550) := checkpoint c75710 160 (by decide) (by decide +kernel)
private theorem c76030 : reading 76030 = (7486,269097065) := checkpoint c75870 160 (by decide) (by decide +kernel)
private theorem c76190 : reading 76190 = (7499,270086466) := checkpoint c76030 160 (by decide) (by decide +kernel)
private theorem c76350 : reading 76350 = (7512,271077933) := checkpoint c76190 160 (by decide) (by decide +kernel)
private theorem c76510 : reading 76510 = (7526,272148025) := checkpoint c76350 160 (by decide) (by decide +kernel)
private theorem c76670 : reading 76670 = (7540,273220221) := checkpoint c76510 160 (by decide) (by decide +kernel)
private theorem c76830 : reading 76830 = (7553,274218008) := checkpoint c76670 160 (by decide) (by decide +kernel)
private theorem c76990 : reading 76990 = (7566,275217705) := checkpoint c76830 160 (by decide) (by decide +kernel)
private theorem c77150 : reading 77150 = (7579,276219478) := checkpoint c76990 160 (by decide) (by decide +kernel)
private theorem c77238 : reading 77238 = (7586,276759811) := checkpoint c77150 88 (by decide) (by decide +kernel)
private theorem c77398 : reading 77398 = (7604,278151337) := checkpoint c77238 160 (by decide) (by decide +kernel)
private theorem c77558 : reading 77558 = (7621,279468728) := checkpoint c77398 160 (by decide) (by decide +kernel)
private theorem c77718 : reading 77718 = (7638,280788587) := checkpoint c77558 160 (by decide) (by decide +kernel)
private theorem c77878 : reading 77878 = (7653,281955396) := checkpoint c77718 160 (by decide) (by decide +kernel)
private theorem c78038 : reading 78038 = (7665,282890984) := checkpoint c77878 160 (by decide) (by decide +kernel)
private theorem c78198 : reading 78198 = (7680,284062933) := checkpoint c78038 160 (by decide) (by decide +kernel)
private theorem c78358 : reading 78358 = (7693,285080582) := checkpoint c78198 160 (by decide) (by decide +kernel)
private theorem c78518 : reading 78518 = (7705,286022120) := checkpoint c78358 160 (by decide) (by decide +kernel)
private theorem c78678 : reading 78678 = (7718,287043821) := checkpoint c78518 160 (by decide) (by decide +kernel)
private theorem c78838 : reading 78838 = (7732,288146457) := checkpoint c78678 160 (by decide) (by decide +kernel)
private theorem c78998 : reading 78998 = (7746,289251187) := checkpoint c78838 160 (by decide) (by decide +kernel)
private theorem c79140 : reading 79140 = (7755,289962936) := checkpoint c78998 142 (by decide) (by decide +kernel)
private theorem c79300 : reading 79300 = (7770,291151103) := checkpoint c79140 160 (by decide) (by decide +kernel)
private theorem c79460 : reading 79460 = (7787,292500488) := checkpoint c79300 160 (by decide) (by decide +kernel)
private theorem c79620 : reading 79620 = (7799,293455190) := checkpoint c79460 160 (by decide) (by decide +kernel)
private theorem c79780 : reading 79780 = (7813,294570798) := checkpoint c79620 160 (by decide) (by decide +kernel)
private theorem c79940 : reading 79940 = (7830,295928363) := checkpoint c79780 160 (by decide) (by decide +kernel)
private theorem c80100 : reading 80100 = (7842,296888467) := checkpoint c79940 160 (by decide) (by decide +kernel)
private theorem c80260 : reading 80260 = (7859,298251574) := checkpoint c80100 160 (by decide) (by decide +kernel)
private theorem c80420 : reading 80420 = (7872,299295845) := checkpoint c80260 160 (by decide) (by decide +kernel)
private theorem c80580 : reading 80580 = (7884,300261795) := checkpoint c80420 160 (by decide) (by decide +kernel)
private theorem c80740 : reading 80740 = (7901,301633012) := checkpoint c80580 160 (by decide) (by decide +kernel)
private theorem c80900 : reading 80900 = (7916,302845101) := checkpoint c80740 160 (by decide) (by decide +kernel)
private theorem c81060 : reading 81060 = (7935,304383812) := checkpoint c80900 160 (by decide) (by decide +kernel)
private theorem c81084 : reading 81084 = (7938,304627043) := checkpoint c81060 24 (by decide) (by decide +kernel)
private theorem c81244 : reading 81244 = (7952,305763459) := checkpoint c81084 160 (by decide) (by decide +kernel)
private theorem c81404 : reading 81404 = (7965,306820802) := checkpoint c81244 160 (by decide) (by decide +kernel)
private theorem c81564 : reading 81564 = (7979,307961850) := checkpoint c81404 160 (by decide) (by decide +kernel)
private theorem c81724 : reading 81724 = (7993,309105026) := checkpoint c81564 160 (by decide) (by decide +kernel)
private theorem c81884 : reading 81884 = (8006,310168449) := checkpoint c81724 160 (by decide) (by decide +kernel)
private theorem c82044 : reading 82044 = (8025,311725932) := checkpoint c81884 160 (by decide) (by decide +kernel)
private theorem c82204 : reading 82204 = (8037,312711584) := checkpoint c82044 160 (by decide) (by decide +kernel)
private theorem c82364 : reading 82364 = (8053,314027974) := checkpoint c82204 160 (by decide) (by decide +kernel)
private theorem c82524 : reading 82524 = (8066,315099877) := checkpoint c82364 160 (by decide) (by decide +kernel)
private theorem c82684 : reading 82684 = (8081,316338718) := checkpoint c82524 160 (by decide) (by decide +kernel)
private theorem c82844 : reading 82844 = (8096,317580217) := checkpoint c82684 160 (by decide) (by decide +kernel)
private theorem c83004 : reading 83004 = (8107,318492426) := checkpoint c82844 160 (by decide) (by decide +kernel)
private theorem c83164 : reading 83164 = (8119,319489312) := checkpoint c83004 160 (by decide) (by decide +kernel)
private theorem c83324 : reading 83324 = (8134,320737949) := checkpoint c83164 160 (by decide) (by decide +kernel)
private theorem c83484 : reading 83484 = (8151,322155972) := checkpoint c83324 160 (by decide) (by decide +kernel)
private theorem c83644 : reading 83644 = (8164,323242581) := checkpoint c83484 160 (by decide) (by decide +kernel)
private theorem c83804 : reading 83804 = (8175,324163562) := checkpoint c83644 160 (by decide) (by decide +kernel)
private theorem c83964 : reading 83964 = (8187,325170148) := checkpoint c83804 160 (by decide) (by decide +kernel)
private theorem c84124 : reading 84124 = (8199,326178612) := checkpoint c83964 160 (by decide) (by decide +kernel)
private theorem c84284 : reading 84284 = (8215,327525696) := checkpoint c84124 160 (by decide) (by decide +kernel)
private theorem c84444 : reading 84444 = (8231,328875644) := checkpoint c84284 160 (by decide) (by decide +kernel)
private theorem c84604 : reading 84604 = (8245,330058748) := checkpoint c84444 160 (by decide) (by decide +kernel)
private theorem c84764 : reading 84764 = (8260,331329143) := checkpoint c84604 160 (by decide) (by decide +kernel)
private theorem c84924 : reading 84924 = (8271,332262458) := checkpoint c84764 160 (by decide) (by decide +kernel)
private theorem c85084 : reading 85084 = (8284,333367565) := checkpoint c84924 160 (by decide) (by decide +kernel)
private theorem c85244 : reading 85244 = (8301,334815346) := checkpoint c85084 160 (by decide) (by decide +kernel)
private theorem c85404 : reading 85404 = (8312,335753903) := checkpoint c85244 160 (by decide) (by decide +kernel)
private theorem c85564 : reading 85564 = (8326,336950549) := checkpoint c85404 160 (by decide) (by decide +kernel)
private theorem c85724 : reading 85724 = (8343,338406470) := checkpoint c85564 160 (by decide) (by decide +kernel)
private theorem c85884 : reading 85884 = (8355,339436204) := checkpoint c85724 160 (by decide) (by decide +kernel)
private theorem c86044 : reading 86044 = (8366,340381843) := checkpoint c85884 160 (by decide) (by decide +kernel)
private theorem c86162 : reading 86162 = (8376,341242985) := checkpoint c86044 118 (by decide) (by decide +kernel)
private theorem c86322 : reading 86322 = (8393,342709124) := checkpoint c86162 160 (by decide) (by decide +kernel)
private theorem c86482 : reading 86482 = (8410,344177893) := checkpoint c86322 160 (by decide) (by decide +kernel)
private theorem c86642 : reading 86642 = (8423,345303152) := checkpoint c86482 160 (by decide) (by decide +kernel)
private theorem c86802 : reading 86802 = (8434,346257187) := checkpoint c86642 160 (by decide) (by decide +kernel)
private theorem c86962 : reading 86962 = (8447,347386746) := checkpoint c86802 160 (by decide) (by decide +kernel)
private theorem c87122 : reading 87122 = (8461,348605444) := checkpoint c86962 160 (by decide) (by decide +kernel)
private theorem c87282 : reading 87282 = (8475,349826398) := checkpoint c87122 160 (by decide) (by decide +kernel)
private theorem c87442 : reading 87442 = (8488,350962113) := checkpoint c87282 160 (by decide) (by decide +kernel)
private theorem c87602 : reading 87602 = (8505,352450116) := checkpoint c87442 160 (by decide) (by decide +kernel)
private theorem c87762 : reading 87762 = (8523,354028340) := checkpoint c87602 160 (by decide) (by decide +kernel)
private theorem c87922 : reading 87922 = (8536,355170339) := checkpoint c87762 160 (by decide) (by decide +kernel)
private theorem c88082 : reading 88082 = (8550,356402289) := checkpoint c87922 160 (by decide) (by decide +kernel)
private theorem c88212 : reading 88212 = (8556,356931185) := checkpoint c88082 130 (by decide) (by decide +kernel)
private theorem c88372 : reading 88372 = (8567,357902320) := checkpoint c88212 160 (by decide) (by decide +kernel)
private theorem c88532 : reading 88532 = (8579,358963788) := checkpoint c88372 160 (by decide) (by decide +kernel)
private theorem c88692 : reading 88692 = (8591,360027354) := checkpoint c88532 160 (by decide) (by decide +kernel)
private theorem c88852 : reading 88852 = (8606,361359155) := checkpoint c88692 160 (by decide) (by decide +kernel)
private theorem c89012 : reading 89012 = (8621,362693070) := checkpoint c88852 160 (by decide) (by decide +kernel)
private theorem c89172 : reading 89172 = (8637,364118420) := checkpoint c89012 160 (by decide) (by decide +kernel)
private theorem c89332 : reading 89332 = (8651,365367974) := checkpoint c89172 160 (by decide) (by decide +kernel)
private theorem c89492 : reading 89492 = (8665,366619848) := checkpoint c89332 160 (by decide) (by decide +kernel)
private theorem c89652 : reading 89652 = (8681,368052914) := checkpoint c89492 160 (by decide) (by decide +kernel)
private theorem c89812 : reading 89812 = (8695,369309040) := checkpoint c89652 160 (by decide) (by decide +kernel)
private theorem c89972 : reading 89972 = (8710,370657365) := checkpoint c89812 160 (by decide) (by decide +kernel)
private theorem c90132 : reading 90132 = (8729,372368190) := checkpoint c89972 160 (by decide) (by decide +kernel)
private theorem c90292 : reading 90292 = (8745,373811686) := checkpoint c90132 160 (by decide) (by decide +kernel)
private theorem c90452 : reading 90452 = (8757,374896318) := checkpoint c90292 160 (by decide) (by decide +kernel)
private theorem c90612 : reading 90612 = (8769,375982592) := checkpoint c90452 160 (by decide) (by decide +kernel)
private theorem c90772 : reading 90772 = (8782,377161351) := checkpoint c90612 160 (by decide) (by decide +kernel)
private theorem c90932 : reading 90932 = (8797,378524216) := checkpoint c90772 160 (by decide) (by decide +kernel)
private theorem c91092 : reading 91092 = (8807,379434318) := checkpoint c90932 160 (by decide) (by decide +kernel)
private theorem c91252 : reading 91252 = (8825,381075330) := checkpoint c91092 160 (by decide) (by decide +kernel)
private theorem c91412 : reading 91412 = (8840,382445475) := checkpoint c91252 160 (by decide) (by decide +kernel)
private theorem c91572 : reading 91572 = (8852,383543309) := checkpoint c91412 160 (by decide) (by decide +kernel)
private theorem c91732 : reading 91732 = (8863,384551302) := checkpoint c91572 160 (by decide) (by decide +kernel)
private theorem c91892 : reading 91892 = (8877,385836570) := checkpoint c91732 160 (by decide) (by decide +kernel)
private theorem c92052 : reading 92052 = (8892,387216221) := checkpoint c91892 160 (by decide) (by decide +kernel)
private theorem c92212 : reading 92212 = (8904,388321935) := checkpoint c92052 160 (by decide) (by decide +kernel)
private theorem c92372 : reading 92372 = (8921,389890882) := checkpoint c92212 160 (by decide) (by decide +kernel)
private theorem c92532 : reading 92532 = (8937,391369838) := checkpoint c92372 160 (by decide) (by decide +kernel)
private theorem c92692 : reading 92692 = (8953,392851794) := checkpoint c92532 160 (by decide) (by decide +kernel)
private theorem c92852 : reading 92852 = (8970,394428821) := checkpoint c92692 160 (by decide) (by decide +kernel)
private theorem c93012 : reading 93012 = (8985,395822698) := checkpoint c92852 160 (by decide) (by decide +kernel)
private theorem c93172 : reading 93172 = (8999,397126142) := checkpoint c93012 160 (by decide) (by decide +kernel)
private theorem c93332 : reading 93332 = (9016,398711569) := checkpoint c93172 160 (by decide) (by decide +kernel)
private theorem c93492 : reading 93492 = (9028,399832691) := checkpoint c93332 160 (by decide) (by decide +kernel)
private theorem c93652 : reading 93652 = (9042,401142523) := checkpoint c93492 160 (by decide) (by decide +kernel)
private theorem c93812 : reading 93812 = (9052,402079999) := checkpoint c93652 160 (by decide) (by decide +kernel)
private theorem c93972 : reading 93972 = (9067,403488630) := checkpoint c93812 160 (by decide) (by decide +kernel)
private theorem c94132 : reading 94132 = (9082,404899443) := checkpoint c93972 160 (by decide) (by decide +kernel)
private theorem c94292 : reading 94292 = (9093,405935850) := checkpoint c94132 160 (by decide) (by decide +kernel)
private theorem c94452 : reading 94452 = (9110,407540271) := checkpoint c94292 160 (by decide) (by decide +kernel)
private theorem c94612 : reading 94612 = (9125,408958374) := checkpoint c94452 160 (by decide) (by decide +kernel)
private theorem c94772 : reading 94772 = (9136,409999965) := checkpoint c94612 160 (by decide) (by decide +kernel)
private theorem c94932 : reading 94932 = (9151,411422504) := checkpoint c94772 160 (by decide) (by decide +kernel)
private theorem c95092 : reading 95092 = (9166,412847743) := checkpoint c94932 160 (by decide) (by decide +kernel)
private theorem c95252 : reading 95252 = (9182,414370477) := checkpoint c95092 160 (by decide) (by decide +kernel)
private theorem c95412 : reading 95412 = (9196,415704941) := checkpoint c95252 160 (by decide) (by decide +kernel)
private theorem c95572 : reading 95572 = (9213,417328230) := checkpoint c95412 160 (by decide) (by decide +kernel)
private theorem c95732 : reading 95732 = (9227,418667454) := checkpoint c95572 160 (by decide) (by decide +kernel)
private theorem c95892 : reading 95892 = (9242,420104681) := checkpoint c95732 160 (by decide) (by decide +kernel)
private theorem c96052 : reading 96052 = (9256,421448245) := checkpoint c95892 160 (by decide) (by decide +kernel)
private theorem c96212 : reading 96212 = (9268,422601913) := checkpoint c96052 160 (by decide) (by decide +kernel)
private theorem c96372 : reading 96372 = (9282,423949917) := checkpoint c96212 160 (by decide) (by decide +kernel)
private theorem c96532 : reading 96532 = (9297,425396826) := checkpoint c96372 160 (by decide) (by decide +kernel)
private theorem c96692 : reading 96692 = (9307,426362936) := checkpoint c96532 160 (by decide) (by decide +kernel)
private theorem c96852 : reading 96852 = (9325,428104912) := checkpoint c96692 160 (by decide) (by decide +kernel)
private theorem c97012 : reading 97012 = (9339,429462272) := checkpoint c96852 160 (by decide) (by decide +kernel)
private theorem c97172 : reading 97172 = (9351,430627640) := checkpoint c97012 160 (by decide) (by decide +kernel)
private theorem c97332 : reading 97332 = (9361,431600162) := checkpoint c97172 160 (by decide) (by decide +kernel)
private theorem c97492 : reading 97492 = (9374,432866483) := checkpoint c97332 160 (by decide) (by decide +kernel)
private theorem c97652 : reading 97652 = (9391,434525166) := checkpoint c97492 160 (by decide) (by decide +kernel)
private theorem c97812 : reading 97812 = (9399,435307090) := checkpoint c97652 160 (by decide) (by decide +kernel)
private theorem c97972 : reading 97972 = (9416,436971113) := checkpoint c97812 160 (by decide) (by decide +kernel)
private theorem c98132 : reading 98132 = (9428,438147689) := checkpoint c97972 160 (by decide) (by decide +kernel)
private theorem c98292 : reading 98292 = (9437,439031656) := checkpoint c98132 160 (by decide) (by decide +kernel)
private theorem c98452 : reading 98452 = (9453,440605518) := checkpoint c98292 160 (by decide) (by decide +kernel)
private theorem c98612 : reading 98612 = (9467,441984736) := checkpoint c98452 160 (by decide) (by decide +kernel)
private theorem c98772 : reading 98772 = (9480,443267623) := checkpoint c98612 160 (by decide) (by decide +kernel)
private theorem c98932 : reading 98932 = (9498,445047139) := checkpoint c98772 160 (by decide) (by decide +kernel)
private theorem c99092 : reading 99092 = (9513,446532312) := checkpoint c98932 160 (by decide) (by decide +kernel)
private theorem c99252 : reading 99252 = (9528,448019825) := checkpoint c99092 160 (by decide) (by decide +kernel)
private theorem c99412 : reading 99412 = (9542,449410633) := checkpoint c99252 160 (by decide) (by decide +kernel)
private theorem c99572 : reading 99572 = (9554,450604779) := checkpoint c99412 160 (by decide) (by decide +kernel)
private theorem c99732 : reading 99732 = (9569,452099686) := checkpoint c99572 160 (by decide) (by decide +kernel)
private theorem c99892 : reading 99892 = (9584,453596965) := checkpoint c99732 160 (by decide) (by decide +kernel)
private theorem c100052 : reading 100052 = (9596,454796651) := checkpoint c99892 160 (by decide) (by decide +kernel)
private theorem c100212 : reading 100212 = (9608,455998363) := checkpoint c100052 160 (by decide) (by decide +kernel)
private theorem c100372 : reading 100372 = (9621,457302288) := checkpoint c100212 160 (by decide) (by decide +kernel)
private theorem c100532 : reading 100532 = (9637,458909604) := checkpoint c100372 160 (by decide) (by decide +kernel)
private theorem c100692 : reading 100692 = (9648,460016221) := checkpoint c100532 160 (by decide) (by decide +kernel)
private theorem c100748 : reading 100748 = (9654,460620537) := checkpoint c100692 56 (by decide) (by decide +kernel)
private theorem c100908 : reading 100908 = (9664,461628763) := checkpoint c100748 160 (by decide) (by decide +kernel)
private theorem c101068 : reading 101068 = (9678,463042509) := checkpoint c100908 160 (by decide) (by decide +kernel)
private theorem c101228 : reading 101228 = (9696,464863249) := checkpoint c101068 160 (by decide) (by decide +kernel)
private theorem c101388 : reading 101388 = (9710,466281755) := checkpoint c101228 160 (by decide) (by decide +kernel)
private theorem c101548 : reading 101548 = (9726,467905423) := checkpoint c101388 160 (by decide) (by decide +kernel)
private theorem c101708 : reading 101708 = (9739,469226610) := checkpoint c101548 160 (by decide) (by decide +kernel)
private theorem c101868 : reading 101868 = (9753,470651562) := checkpoint c101708 160 (by decide) (by decide +kernel)
private theorem c102028 : reading 102028 = (9770,472384719) := checkpoint c101868 160 (by decide) (by decide +kernel)
private theorem c102188 : reading 102188 = (9785,473916202) := checkpoint c102028 160 (by decide) (by decide +kernel)
private theorem c102348 : reading 102348 = (9802,475654551) := checkpoint c102188 160 (by decide) (by decide +kernel)
private theorem c102508 : reading 102508 = (9815,476986252) := checkpoint c102348 160 (by decide) (by decide +kernel)
private theorem c102668 : reading 102668 = (9830,478525075) := checkpoint c102508 160 (by decide) (by decide +kernel)
private theorem c102828 : reading 102828 = (9840,479552499) := checkpoint c102668 160 (by decide) (by decide +kernel)
private theorem c102988 : reading 102988 = (9853,480890244) := checkpoint c102828 160 (by decide) (by decide +kernel)
private theorem c103148 : reading 103148 = (9866,482230193) := checkpoint c102988 160 (by decide) (by decide +kernel)
private theorem c103308 : reading 103308 = (9875,483159296) := checkpoint c103148 160 (by decide) (by decide +kernel)
private theorem c103468 : reading 103468 = (9888,484503385) := checkpoint c103308 160 (by decide) (by decide +kernel)
private theorem c103628 : reading 103628 = (9902,485953165) := checkpoint c103468 160 (by decide) (by decide +kernel)
private theorem c103788 : reading 103788 = (9913,487093834) := checkpoint c103628 160 (by decide) (by decide +kernel)
private theorem c103948 : reading 103948 = (9924,488236271) := checkpoint c103788 160 (by decide) (by decide +kernel)
private theorem c104108 : reading 104108 = (9943,490212570) := checkpoint c103948 160 (by decide) (by decide +kernel)
private theorem c104268 : reading 104268 = (9957,491671070) := checkpoint c104108 160 (by decide) (by decide +kernel)
private theorem c104428 : reading 104428 = (9971,493131894) := checkpoint c104268 160 (by decide) (by decide +kernel)
private theorem c104588 : reading 104588 = (9984,494490627) := checkpoint c104428 160 (by decide) (by decide +kernel)
private theorem c104748 : reading 104748 = (10001,496270154) := checkpoint c104588 160 (by decide) (by decide +kernel)
private theorem c104908 : reading 104908 = (10015,497737616) := checkpoint c104748 160 (by decide) (by decide +kernel)
private theorem c105068 : reading 105068 = (10028,499102303) := checkpoint c104908 160 (by decide) (by decide +kernel)
private theorem c105228 : reading 105228 = (10038,500153835) := checkpoint c105068 160 (by decide) (by decide +kernel)
private theorem c105388 : reading 105388 = (10055,501944106) := checkpoint c105228 160 (by decide) (by decide +kernel)
private theorem c105548 : reading 105548 = (10071,503631702) := checkpoint c105388 160 (by decide) (by decide +kernel)
private theorem c105708 : reading 105708 = (10084,505004979) := checkpoint c105548 160 (by decide) (by decide +kernel)
private theorem c105868 : reading 105868 = (10093,505956996) := checkpoint c105708 160 (by decide) (by decide +kernel)
private theorem c106028 : reading 106028 = (10108,507546221) := checkpoint c105868 160 (by decide) (by decide +kernel)
private theorem c106188 : reading 106188 = (10119,508713488) := checkpoint c106028 160 (by decide) (by decide +kernel)
private theorem c106348 : reading 106348 = (10136,510520035) := checkpoint c106188 160 (by decide) (by decide +kernel)
private theorem c106508 : reading 106508 = (10152,512222653) := checkpoint c106348 160 (by decide) (by decide +kernel)
private theorem c106668 : reading 106668 = (10165,513608530) := checkpoint c106508 160 (by decide) (by decide +kernel)
private theorem c106828 : reading 106828 = (10182,515423147) := checkpoint c106668 160 (by decide) (by decide +kernel)
private theorem c106988 : reading 106988 = (10197,517026812) := checkpoint c106828 160 (by decide) (by decide +kernel)
private theorem c107148 : reading 107148 = (10211,518525854) := checkpoint c106988 160 (by decide) (by decide +kernel)
private theorem c107308 : reading 107308 = (10222,519705357) := checkpoint c107148 160 (by decide) (by decide +kernel)
private theorem c107468 : reading 107468 = (10233,520886570) := checkpoint c107308 160 (by decide) (by decide +kernel)
private theorem c107628 : reading 107628 = (10242,521854635) := checkpoint c107468 160 (by decide) (by decide +kernel)
private theorem c107788 : reading 107788 = (10256,523362621) := checkpoint c107628 160 (by decide) (by decide +kernel)
private theorem c107948 : reading 107948 = (10270,524872827) := checkpoint c107788 160 (by decide) (by decide +kernel)
private theorem c108108 : reading 108108 = (10284,526385197) := checkpoint c107948 160 (by decide) (by decide +kernel)
private theorem c108268 : reading 108268 = (10300,528116211) := checkpoint c108108 160 (by decide) (by decide +kernel)
private theorem c108428 : reading 108428 = (10313,529524692) := checkpoint c108268 160 (by decide) (by decide +kernel)
private theorem c108588 : reading 108588 = (10328,531152399) := checkpoint c108428 160 (by decide) (by decide +kernel)
private theorem c108748 : reading 108748 = (10337,532130518) := checkpoint c108588 160 (by decide) (by decide +kernel)
private theorem c108908 : reading 108908 = (10354,533980693) := checkpoint c108748 160 (by decide) (by decide +kernel)
private theorem c109068 : reading 109068 = (10370,535724313) := checkpoint c108908 160 (by decide) (by decide +kernel)
private theorem c109228 : reading 109228 = (10385,537361488) := checkpoint c109068 160 (by decide) (by decide +kernel)
private theorem c109388 : reading 109388 = (10399,538891934) := checkpoint c109228 160 (by decide) (by decide +kernel)
private theorem c109548 : reading 109548 = (10415,540643512) := checkpoint c109388 160 (by decide) (by decide +kernel)
private theorem c109708 : reading 109708 = (10427,541958912) := checkpoint c109548 160 (by decide) (by decide +kernel)
private theorem c109868 : reading 109868 = (10442,543605949) := checkpoint c109708 160 (by decide) (by decide +kernel)
private theorem c110028 : reading 110028 = (10455,545035096) := checkpoint c109868 160 (by decide) (by decide +kernel)
private theorem c110188 : reading 110188 = (10465,546136052) := checkpoint c110028 160 (by decide) (by decide +kernel)
private theorem c110348 : reading 110348 = (10478,547569663) := checkpoint c110188 160 (by decide) (by decide +kernel)
private theorem c110508 : reading 110508 = (10489,548784660) := checkpoint c110348 160 (by decide) (by decide +kernel)
private theorem c110668 : reading 110668 = (10507,550775260) := checkpoint c110508 160 (by decide) (by decide +kernel)
private theorem c110828 : reading 110828 = (10519,552104422) := checkpoint c110668 160 (by decide) (by decide +kernel)
private theorem c110988 : reading 110988 = (10535,553879106) := checkpoint c110828 160 (by decide) (by decide +kernel)
private theorem c111148 : reading 111148 = (10548,555323113) := checkpoint c110988 160 (by decide) (by decide +kernel)
private theorem c111308 : reading 111308 = (10560,556657881) := checkpoint c111148 160 (by decide) (by decide +kernel)
private theorem c111468 : reading 111468 = (10572,557994535) := checkpoint c111308 160 (by decide) (by decide +kernel)
private theorem c111628 : reading 111628 = (10586,559556189) := checkpoint c111468 160 (by decide) (by decide +kernel)
private theorem c111788 : reading 111788 = (10600,561120179) := checkpoint c111628 160 (by decide) (by decide +kernel)
private theorem c111948 : reading 111948 = (10614,562686111) := checkpoint c111788 160 (by decide) (by decide +kernel)
private theorem c112108 : reading 112108 = (10628,564254453) := checkpoint c111948 160 (by decide) (by decide +kernel)
private theorem c112268 : reading 112268 = (10645,566161780) := checkpoint c112108 160 (by decide) (by decide +kernel)
private theorem c112428 : reading 112428 = (10659,567734446) := checkpoint c112268 160 (by decide) (by decide +kernel)
private theorem c112588 : reading 112588 = (10670,568972229) := checkpoint c112428 160 (by decide) (by decide +kernel)
private theorem c112748 : reading 112748 = (10680,570098725) := checkpoint c112588 160 (by decide) (by decide +kernel)
private theorem c112908 : reading 112908 = (10691,571339716) := checkpoint c112748 160 (by decide) (by decide +kernel)
private theorem c113068 : reading 113068 = (10710,573486431) := checkpoint c112908 160 (by decide) (by decide +kernel)
private theorem c113228 : reading 113228 = (10732,575975697) := checkpoint c113068 160 (by decide) (by decide +kernel)
private theorem c113388 : reading 113388 = (10744,577335707) := checkpoint c113228 160 (by decide) (by decide +kernel)
private theorem c113548 : reading 113548 = (10754,578470557) := checkpoint c113388 160 (by decide) (by decide +kernel)
private theorem c113708 : reading 113708 = (10762,579379503) := checkpoint c113548 160 (by decide) (by decide +kernel)
private theorem c113868 : reading 113868 = (10777,581086106) := checkpoint c113708 160 (by decide) (by decide +kernel)
private theorem c114028 : reading 114028 = (10791,582681384) := checkpoint c113868 160 (by decide) (by decide +kernel)
private theorem c114188 : reading 114188 = (10804,584164629) := checkpoint c114028 160 (by decide) (by decide +kernel)
private theorem c114218 : reading 114218 = (10809,584735638) := checkpoint c114188 30 (by decide) (by decide +kernel)
private theorem c114378 : reading 114378 = (10822,586221523) := checkpoint c114218 160 (by decide) (by decide +kernel)
private theorem c114538 : reading 114538 = (10830,587137199) := checkpoint c114378 160 (by decide) (by decide +kernel)
private theorem c114698 : reading 114698 = (10848,589200453) := checkpoint c114538 160 (by decide) (by decide +kernel)
private theorem c114858 : reading 114858 = (10862,590807411) := checkpoint c114698 160 (by decide) (by decide +kernel)
private theorem c115018 : reading 115018 = (10873,592071748) := checkpoint c114858 160 (by decide) (by decide +kernel)
private theorem c115178 : reading 115178 = (10887,593683118) := checkpoint c115018 160 (by decide) (by decide +kernel)
private theorem c115338 : reading 115338 = (10903,595527508) := checkpoint c115178 160 (by decide) (by decide +kernel)
private theorem c115498 : reading 115498 = (10912,596566223) := checkpoint c115338 160 (by decide) (by decide +kernel)
private theorem c115658 : reading 115658 = (10927,598299918) := checkpoint c115498 160 (by decide) (by decide +kernel)
private theorem c115818 : reading 115818 = (10944,600267717) := checkpoint c115658 160 (by decide) (by decide +kernel)
private theorem c115978 : reading 115978 = (10961,602237664) := checkpoint c115818 160 (by decide) (by decide +kernel)
private theorem c116138 : reading 116138 = (10974,603746375) := checkpoint c115978 160 (by decide) (by decide +kernel)
private theorem c116298 : reading 116298 = (10988,605373453) := checkpoint c116138 160 (by decide) (by decide +kernel)
private theorem c116458 : reading 116458 = (11000,606770133) := checkpoint c116298 160 (by decide) (by decide +kernel)
private theorem c116618 : reading 116618 = (11012,608168407) := checkpoint c116458 160 (by decide) (by decide +kernel)
private theorem c116778 : reading 116778 = (11023,609452068) := checkpoint c116618 160 (by decide) (by decide +kernel)
private theorem c116938 : reading 116938 = (11039,611321850) := checkpoint c116778 160 (by decide) (by decide +kernel)
private theorem c117098 : reading 117098 = (11052,612842979) := checkpoint c116938 160 (by decide) (by decide +kernel)
private theorem c117258 : reading 117258 = (11067,614600648) := checkpoint c117098 160 (by decide) (by decide +kernel)
private theorem c117418 : reading 117418 = (11080,616126003) := checkpoint c117258 160 (by decide) (by decide +kernel)
private theorem c117578 : reading 117578 = (11095,617888588) := checkpoint c117418 160 (by decide) (by decide +kernel)
private theorem c117738 : reading 117738 = (11108,619418441) := checkpoint c117578 160 (by decide) (by decide +kernel)
private theorem c117898 : reading 117898 = (11125,621421362) := checkpoint c117738 160 (by decide) (by decide +kernel)
private theorem c118058 : reading 118058 = (11140,623191115) := checkpoint c117898 160 (by decide) (by decide +kernel)
private theorem c118218 : reading 118218 = (11151,624490740) := checkpoint c118058 160 (by decide) (by decide +kernel)
private theorem c118378 : reading 118378 = (11163,625910260) := checkpoint c118218 160 (by decide) (by decide +kernel)
private theorem c118538 : reading 118538 = (11175,627331584) := checkpoint c118378 160 (by decide) (by decide +kernel)
private theorem c118698 : reading 118698 = (11190,629110957) := checkpoint c118538 160 (by decide) (by decide +kernel)
private theorem c118858 : reading 118858 = (11202,630536257) := checkpoint c118698 160 (by decide) (by decide +kernel)
private theorem c119018 : reading 119018 = (11214,631963201) := checkpoint c118858 160 (by decide) (by decide +kernel)
private theorem c119178 : reading 119178 = (11230,633868631) := checkpoint c119018 160 (by decide) (by decide +kernel)
private theorem c119338 : reading 119338 = (11244,635538203) := checkpoint c119178 160 (by decide) (by decide +kernel)
private theorem c119498 : reading 119498 = (11252,636493515) := checkpoint c119338 160 (by decide) (by decide +kernel)
private theorem c119658 : reading 119658 = (11267,638287242) := checkpoint c119498 160 (by decide) (by decide +kernel)
private theorem c119818 : reading 119818 = (11284,640322737) := checkpoint c119658 160 (by decide) (by decide +kernel)
private theorem c119978 : reading 119978 = (11298,642001235) := checkpoint c119818 160 (by decide) (by decide +kernel)
private theorem c120138 : reading 120138 = (11313,643801992) := checkpoint c119978 160 (by decide) (by decide +kernel)
private theorem c120298 : reading 120298 = (11326,645364817) := checkpoint c120138 160 (by decide) (by decide +kernel)
private theorem c120458 : reading 120458 = (11338,646809329) := checkpoint c120298 160 (by decide) (by decide +kernel)
private theorem c120618 : reading 120618 = (11349,648135366) := checkpoint c120458 160 (by decide) (by decide +kernel)
private theorem c120778 : reading 120778 = (11366,650187183) := checkpoint c120618 160 (by decide) (by decide +kernel)
private theorem c120938 : reading 120938 = (11384,652362781) := checkpoint c120778 160 (by decide) (by decide +kernel)
private theorem c121098 : reading 121098 = (11399,654177958) := checkpoint c120938 160 (by decide) (by decide +kernel)
private theorem c121258 : reading 121258 = (11408,655268467) := checkpoint c121098 160 (by decide) (by decide +kernel)
private theorem c121418 : reading 121418 = (11426,657452359) := checkpoint c121258 160 (by decide) (by decide +kernel)
private theorem c121578 : reading 121578 = (11443,659517878) := checkpoint c121418 160 (by decide) (by decide +kernel)
private theorem c121738 : reading 121738 = (11457,661220990) := checkpoint c121578 160 (by decide) (by decide +kernel)
private theorem c121898 : reading 121898 = (11465,662195664) := checkpoint c121738 160 (by decide) (by decide +kernel)
private theorem c122058 : reading 122058 = (11484,664513487) := checkpoint c121898 160 (by decide) (by decide +kernel)
private theorem c122218 : reading 122218 = (11497,666101440) := checkpoint c122058 160 (by decide) (by decide +kernel)
private theorem c122378 : reading 122378 = (11510,667691203) := checkpoint c122218 160 (by decide) (by decide +kernel)
private theorem c122538 : reading 122538 = (11527,669773024) := checkpoint c122378 160 (by decide) (by decide +kernel)
private theorem c122698 : reading 122698 = (11538,671121797) := checkpoint c122538 160 (by decide) (by decide +kernel)
private theorem c122744 : reading 122744 = (11542,671612701) := checkpoint c122698 46 (by decide) (by decide +kernel)
private theorem c122904 : reading 122904 = (11556,673332323) := checkpoint c122744 160 (by decide) (by decide +kernel)
private theorem c123064 : reading 123064 = (11569,674931120) := checkpoint c122904 160 (by decide) (by decide +kernel)
private theorem c123224 : reading 123224 = (11581,676408864) := checkpoint c123064 160 (by decide) (by decide +kernel)
private theorem c123384 : reading 123384 = (11593,677888560) := checkpoint c123224 160 (by decide) (by decide +kernel)
private theorem c123544 : reading 123544 = (11609,679863898) := checkpoint c123384 160 (by decide) (by decide +kernel)
private theorem c123704 : reading 123704 = (11624,681718153) := checkpoint c123544 160 (by decide) (by decide +kernel)
private theorem c123864 : reading 123864 = (11640,683698661) := checkpoint c123704 160 (by decide) (by decide +kernel)
private theorem c124024 : reading 124024 = (11653,685310150) := checkpoint c123864 160 (by decide) (by decide +kernel)
private theorem c124184 : reading 124184 = (11665,686799752) := checkpoint c124024 160 (by decide) (by decide +kernel)
private theorem c124344 : reading 124344 = (11680,688663881) := checkpoint c124184 160 (by decide) (by decide +kernel)
private theorem c124504 : reading 124504 = (11693,690281436) := checkpoint c124344 160 (by decide) (by decide +kernel)
private theorem c124664 : reading 124664 = (11703,691527144) := checkpoint c124504 160 (by decide) (by decide +kernel)
private theorem c124824 : reading 124824 = (11723,694022064) := checkpoint c124664 160 (by decide) (by decide +kernel)
private theorem c124984 : reading 124984 = (11732,695146307) := checkpoint c124824 160 (by decide) (by decide +kernel)
private theorem c125144 : reading 125144 = (11747,697022372) := checkpoint c124984 160 (by decide) (by decide +kernel)
private theorem c125304 : reading 125304 = (11761,698775642) := checkpoint c125144 160 (by decide) (by decide +kernel)
private theorem c125464 : reading 125464 = (11774,700405667) := checkpoint c125304 160 (by decide) (by decide +kernel)
private theorem c125624 : reading 125624 = (11785,701786694) := checkpoint c125464 160 (by decide) (by decide +kernel)
private theorem c125784 : reading 125784 = (11802,703923519) := checkpoint c125624 160 (by decide) (by decide +kernel)
private theorem c125944 : reading 125944 = (11816,705685733) := checkpoint c125784 160 (by decide) (by decide +kernel)
private theorem c126104 : reading 126104 = (11830,707450121) := checkpoint c125944 160 (by decide) (by decide +kernel)
private theorem c126264 : reading 126264 = (11844,709216773) := checkpoint c126104 160 (by decide) (by decide +kernel)
private theorem c126424 : reading 126424 = (11855,710606506) := checkpoint c126264 160 (by decide) (by decide +kernel)
private theorem c126584 : reading 126584 = (11870,712503963) := checkpoint c126424 160 (by decide) (by decide +kernel)
private theorem c126744 : reading 126744 = (11884,714277437) := checkpoint c126584 160 (by decide) (by decide +kernel)
private theorem c126904 : reading 126904 = (11894,715545543) := checkpoint c126744 160 (by decide) (by decide +kernel)
private theorem c127064 : reading 127064 = (11905,716942340) := checkpoint c126904 160 (by decide) (by decide +kernel)
private theorem c127224 : reading 127224 = (11917,718468150) := checkpoint c127064 160 (by decide) (by decide +kernel)
private theorem c127384 : reading 127384 = (11932,720377605) := checkpoint c127224 160 (by decide) (by decide +kernel)
private theorem c127544 : reading 127544 = (11943,721779768) := checkpoint c127384 160 (by decide) (by decide +kernel)
private theorem c127704 : reading 127704 = (11961,724077156) := checkpoint c127544 160 (by decide) (by decide +kernel)
private theorem c127864 : reading 127864 = (11977,726121614) := checkpoint c127704 160 (by decide) (by decide +kernel)
private theorem c128024 : reading 128024 = (11988,727528917) := checkpoint c127864 160 (by decide) (by decide +kernel)
private theorem c128184 : reading 128184 = (11999,728938124) := checkpoint c128024 160 (by decide) (by decide +kernel)
private theorem c128344 : reading 128344 = (12015,730990374) := checkpoint c128184 160 (by decide) (by decide +kernel)
private theorem c128504 : reading 128504 = (12032,733173621) := checkpoint c128344 160 (by decide) (by decide +kernel)
private theorem c128664 : reading 128664 = (12046,734973855) := checkpoint c128504 160 (by decide) (by decide +kernel)
private theorem c128824 : reading 128824 = (12057,736389950) := checkpoint c128664 160 (by decide) (by decide +kernel)
private theorem c128984 : reading 128984 = (12074,738581441) := checkpoint c128824 160 (by decide) (by decide +kernel)
private theorem c129144 : reading 129144 = (12089,740517352) := checkpoint c128984 160 (by decide) (by decide +kernel)
private theorem c129304 : reading 129304 = (12103,742326670) := checkpoint c129144 160 (by decide) (by decide +kernel)
private theorem c129464 : reading 129464 = (12116,744008883) := checkpoint c129304 160 (by decide) (by decide +kernel)
private theorem c129582 : reading 129582 = (12128,745563127) := checkpoint c129464 118 (by decide) (by decide +kernel)
private theorem c129742 : reading 129742 = (12141,747248614) := checkpoint c129582 160 (by decide) (by decide +kernel)
private theorem c129902 : reading 129902 = (12152,748676623) := checkpoint c129742 160 (by decide) (by decide +kernel)
private theorem c130062 : reading 130062 = (12165,750366448) := checkpoint c129902 160 (by decide) (by decide +kernel)
private theorem c130222 : reading 130222 = (12178,752058215) := checkpoint c130062 160 (by decide) (by decide +kernel)
private theorem c130382 : reading 130382 = (12194,754143115) := checkpoint c130222 160 (by decide) (by decide +kernel)
private theorem c130542 : reading 130542 = (12209,756100102) := checkpoint c130382 160 (by decide) (by decide +kernel)
private theorem c130702 : reading 130702 = (12226,758320873) := checkpoint c130542 160 (by decide) (by decide +kernel)
private theorem c130862 : reading 130862 = (12237,759759748) := checkpoint c130702 160 (by decide) (by decide +kernel)
private theorem c131022 : reading 131022 = (12246,760938435) := checkpoint c130862 160 (by decide) (by decide +kernel)
private theorem c131182 : reading 131182 = (12258,762511609) := checkpoint c131022 160 (by decide) (by decide +kernel)
private theorem c131342 : reading 131342 = (12271,764218086) := checkpoint c131182 160 (by decide) (by decide +kernel)
private theorem c131502 : reading 131502 = (12286,766189619) := checkpoint c131342 160 (by decide) (by decide +kernel)
private theorem c131662 : reading 131662 = (12297,767637056) := checkpoint c131502 160 (by decide) (by decide +kernel)
private theorem c131822 : reading 131822 = (12312,769613135) := checkpoint c131662 160 (by decide) (by decide +kernel)
private theorem c131982 : reading 131982 = (12327,771591728) := checkpoint c131822 160 (by decide) (by decide +kernel)
private theorem c132142 : reading 132142 = (12337,772912436) := checkpoint c131982 160 (by decide) (by decide +kernel)
private theorem c132302 : reading 132302 = (12351,774763624) := checkpoint c132142 160 (by decide) (by decide +kernel)
private theorem c132462 : reading 132462 = (12364,776484535) := checkpoint c132302 160 (by decide) (by decide +kernel)
private theorem c132622 : reading 132622 = (12378,778340131) := checkpoint c132462 160 (by decide) (by decide +kernel)
private theorem c132782 : reading 132782 = (12397,780861420) := checkpoint c132622 160 (by decide) (by decide +kernel)
private theorem c132942 : reading 132942 = (12407,782190120) := checkpoint c132782 160 (by decide) (by decide +kernel)
private theorem c133102 : reading 133102 = (12422,784185319) := checkpoint c132942 160 (by decide) (by decide +kernel)
private theorem c133262 : reading 133262 = (12436,786049787) := checkpoint c133102 160 (by decide) (by decide +kernel)
private theorem c133422 : reading 133422 = (12452,788183181) := checkpoint c133262 160 (by decide) (by decide +kernel)
private theorem c133582 : reading 133582 = (12463,789651724) := checkpoint c133422 160 (by decide) (by decide +kernel)
private theorem c133742 : reading 133742 = (12478,791656797) := checkpoint c133582 160 (by decide) (by decide +kernel)
private theorem c133902 : reading 133902 = (12488,792995049) := checkpoint c133742 160 (by decide) (by decide +kernel)
private theorem c134062 : reading 134062 = (12501,794737030) := checkpoint c133902 160 (by decide) (by decide +kernel)
private theorem c134222 : reading 134222 = (12515,796615078) := checkpoint c134062 160 (by decide) (by decide +kernel)
private theorem c134382 : reading 134382 = (12532,798898363) := checkpoint c134222 160 (by decide) (by decide +kernel)
private theorem c134542 : reading 134542 = (12542,800242943) := checkpoint c134382 160 (by decide) (by decide +kernel)
private theorem c134702 : reading 134702 = (12554,801858549) := checkpoint c134542 160 (by decide) (by decide +kernel)
private theorem c134862 : reading 134862 = (12565,803341238) := checkpoint c134702 160 (by decide) (by decide +kernel)
private theorem c135022 : reading 135022 = (12579,805230464) := checkpoint c134862 160 (by decide) (by decide +kernel)
private theorem c135182 : reading 135182 = (12591,806851666) := checkpoint c135022 160 (by decide) (by decide +kernel)
private theorem c135342 : reading 135342 = (12605,808745256) := checkpoint c135182 160 (by decide) (by decide +kernel)
private theorem c135502 : reading 135502 = (12623,811182840) := checkpoint c135342 160 (by decide) (by decide +kernel)
private theorem c135662 : reading 135662 = (12640,813488031) := checkpoint c135502 160 (by decide) (by decide +kernel)
private theorem c135822 : reading 135822 = (12652,815116865) := checkpoint c135662 160 (by decide) (by decide +kernel)
private theorem c135982 : reading 135982 = (12665,816883570) := checkpoint c135822 160 (by decide) (by decide +kernel)
private theorem c136142 : reading 136142 = (12677,818516454) := checkpoint c135982 160 (by decide) (by decide +kernel)
private theorem c136302 : reading 136302 = (12689,820151118) := checkpoint c136142 160 (by decide) (by decide +kernel)
private theorem c136462 : reading 136462 = (12709,822878612) := checkpoint c136302 160 (by decide) (by decide +kernel)
private theorem c136622 : reading 136622 = (12727,825336284) := checkpoint c136462 160 (by decide) (by decide +kernel)
private theorem c136782 : reading 136782 = (12741,827250294) := checkpoint c136622 160 (by decide) (by decide +kernel)
private theorem c136942 : reading 136942 = (12751,828618876) := checkpoint c136782 160 (by decide) (by decide +kernel)
private theorem c137102 : reading 137102 = (12765,830536886) := checkpoint c136942 160 (by decide) (by decide +kernel)
private theorem c137262 : reading 137262 = (12780,832594563) := checkpoint c137102 160 (by decide) (by decide +kernel)
private theorem c137422 : reading 137422 = (12795,834654838) := checkpoint c137262 160 (by decide) (by decide +kernel)
private theorem c137582 : reading 137582 = (12807,836304772) := checkpoint c137422 160 (by decide) (by decide +kernel)
private theorem c137742 : reading 137742 = (12820,838094335) := checkpoint c137582 160 (by decide) (by decide +kernel)
private theorem c137902 : reading 137902 = (12831,839610336) := checkpoint c137742 160 (by decide) (by decide +kernel)
private theorem c138062 : reading 138062 = (12845,841541996) := checkpoint c137902 160 (by decide) (by decide +kernel)
private theorem c138222 : reading 138222 = (12860,843614103) := checkpoint c138062 160 (by decide) (by decide +kernel)
private theorem c138382 : reading 138382 = (12873,845412036) := checkpoint c138222 160 (by decide) (by decide +kernel)
private theorem c138518 : reading 138518 = (12887,847350344) := checkpoint c138382 136 (by decide) (by decide +kernel)
private theorem c138678 : reading 138678 = (12902,849429329) := checkpoint c138518 160 (by decide) (by decide +kernel)
private theorem c138838 : reading 138838 = (12913,850955690) := checkpoint c138678 160 (by decide) (by decide +kernel)
private theorem c138998 : reading 138998 = (12926,852761507) := checkpoint c138838 160 (by decide) (by decide +kernel)
private theorem c139158 : reading 139158 = (12935,854013284) := checkpoint c138998 160 (by decide) (by decide +kernel)
private theorem c139318 : reading 139318 = (12949,855962812) := checkpoint c139158 160 (by decide) (by decide +kernel)
private theorem c139478 : reading 139478 = (12964,858053717) := checkpoint c139318 160 (by decide) (by decide +kernel)
private theorem c139638 : reading 139638 = (12978,860007479) := checkpoint c139478 160 (by decide) (by decide +kernel)
private theorem c139798 : reading 139798 = (12991,861823828) := checkpoint c139638 160 (by decide) (by decide +kernel)
private theorem c139958 : reading 139958 = (13004,863642227) := checkpoint c139798 160 (by decide) (by decide +kernel)
private theorem c140118 : reading 140118 = (13016,865322491) := checkpoint c139958 160 (by decide) (by decide +kernel)
private theorem c140278 : reading 140278 = (13031,867425492) := checkpoint c140118 160 (by decide) (by decide +kernel)
private theorem c140438 : reading 140438 = (13046,869530953) := checkpoint c140278 160 (by decide) (by decide +kernel)
private theorem c140598 : reading 140598 = (13059,871357666) := checkpoint c140438 160 (by decide) (by decide +kernel)
private theorem c140758 : reading 140758 = (13075,873608362) := checkpoint c140598 160 (by decide) (by decide +kernel)
private theorem c140918 : reading 140918 = (13092,876002567) := checkpoint c140758 160 (by decide) (by decide +kernel)
private theorem c141078 : reading 141078 = (13102,877412649) := checkpoint c140918 160 (by decide) (by decide +kernel)
private theorem c141238 : reading 141238 = (13116,879388951) := checkpoint c141078 160 (by decide) (by decide +kernel)
private theorem c141398 : reading 141398 = (13130,881367259) := checkpoint c141238 160 (by decide) (by decide +kernel)
private theorem c141558 : reading 141558 = (13143,883206534) := checkpoint c141398 160 (by decide) (by decide +kernel)
private theorem c141718 : reading 141718 = (13160,885614641) := checkpoint c141558 160 (by decide) (by decide +kernel)
private theorem c141878 : reading 141878 = (13175,887741668) := checkpoint c141718 160 (by decide) (by decide +kernel)
private theorem c142038 : reading 142038 = (13187,889445240) := checkpoint c141878 160 (by decide) (by decide +kernel)
private theorem c142198 : reading 142198 = (13203,891719144) := checkpoint c142038 160 (by decide) (by decide +kernel)
private theorem c142358 : reading 142358 = (13213,893141834) := checkpoint c142198 160 (by decide) (by decide +kernel)
private theorem c142518 : reading 142518 = (13223,894566082) := checkpoint c142358 160 (by decide) (by decide +kernel)
private theorem c142678 : reading 142678 = (13239,896847436) := checkpoint c142518 160 (by decide) (by decide +kernel)
private theorem c142838 : reading 142838 = (13251,898560586) := checkpoint c142678 160 (by decide) (by decide +kernel)
private theorem c142998 : reading 142998 = (13266,900704491) := checkpoint c142838 160 (by decide) (by decide +kernel)
private theorem c143158 : reading 143158 = (13274,901849309) := checkpoint c142998 160 (by decide) (by decide +kernel)
private theorem c143318 : reading 143318 = (13286,903568213) := checkpoint c143158 160 (by decide) (by decide +kernel)
private theorem c143478 : reading 143478 = (13297,905145700) := checkpoint c143318 160 (by decide) (by decide +kernel)
private theorem c143638 : reading 143638 = (13314,907585989) := checkpoint c143478 160 (by decide) (by decide +kernel)
private theorem c143798 : reading 143798 = (13327,909454294) := checkpoint c143638 160 (by decide) (by decide +kernel)
private theorem c143958 : reading 143958 = (13339,911180668) := checkpoint c143798 160 (by decide) (by decide +kernel)
private theorem c144118 : reading 144118 = (13350,912764985) := checkpoint c143958 160 (by decide) (by decide +kernel)
private theorem c144278 : reading 144278 = (13363,914639654) := checkpoint c144118 160 (by decide) (by decide +kernel)
private theorem c144438 : reading 144438 = (13376,916516291) := checkpoint c144278 160 (by decide) (by decide +kernel)
private theorem c144598 : reading 144598 = (13391,918684164) := checkpoint c144438 160 (by decide) (by decide +kernel)
private theorem c144758 : reading 144758 = (13403,920420506) := checkpoint c144598 160 (by decide) (by decide +kernel)
private theorem c144918 : reading 144918 = (13416,922303419) := checkpoint c144758 160 (by decide) (by decide +kernel)
private theorem c145078 : reading 145078 = (13430,924333455) := checkpoint c144918 160 (by decide) (by decide +kernel)
private theorem c145238 : reading 145238 = (13440,925785057) := checkpoint c145078 160 (by decide) (by decide +kernel)
private theorem c145268 : reading 145268 = (13443,926220836) := checkpoint c145238 30 (by decide) (by decide +kernel)

private theorem w1 : hasWitness 1 := useWitness (by norm_num : Nat.Prime 2) c2 c6 (by decide) (by decide) (by decide)
private theorem w2 : hasWitness 2 := useWitness (by norm_num : Nat.Prime 3) c3 c30 (by decide) (by decide) (by decide)
private theorem w3 : hasWitness 3 := useWitness (by norm_num : Nat.Prime 5) c5 c6 (by decide) (by decide) (by decide)
private theorem w4 : hasWitness 4 := useWitness (by norm_num : Nat.Prime 7) c7 c12 (by decide) (by decide) (by decide)
private theorem w5 : hasWitness 5 := useWitness (by norm_num : Nat.Prime 11) c11 c20 (by decide) (by decide) (by decide)
private theorem w6 : hasWitness 6 := useWitness (by norm_num : Nat.Prime 13) c13 c228 (by decide) (by decide) (by decide)
private theorem w7 : hasWitness 7 := useWitness (by norm_num : Nat.Prime 17) c17 c42 (by decide) (by decide) (by decide)
private theorem w8 : hasWitness 8 := useWitness (by norm_num : Nat.Prime 19) c19 c84 (by decide) (by decide) (by decide)
private theorem w9 : hasWitness 9 := useWitness (by norm_num : Nat.Prime 23) c23 c84 (by decide) (by decide) (by decide)
private theorem w10 : hasWitness 10 := useWitness (by norm_num : Nat.Prime 29) c29 c18 (by decide) (by decide) (by decide)
private theorem w11 : hasWitness 11 := useWitness (by norm_num : Nat.Prime 31) c31 c168 (by decide) (by decide) (by decide)
private theorem w12 : hasWitness 12 := useWitness (by norm_num : Nat.Prime 37) c37 c110 (by decide) (by decide) (by decide)
private theorem w13 : hasWitness 13 := useWitness (by norm_num : Nat.Prime 41) c41 c48 (by decide) (by decide) (by decide)
private theorem w14 : hasWitness 14 := useWitness (by norm_num : Nat.Prime 43) c43 c30 (by decide) (by decide) (by decide)
private theorem w15 : hasWitness 15 := useWitness (by norm_num : Nat.Prime 47) c47 c168 (by decide) (by decide) (by decide)
private theorem w16 : hasWitness 16 := useWitness (by norm_num : Nat.Prime 53) c53 c98 (by decide) (by decide) (by decide)
private theorem w17 : hasWitness 17 := useWitness (by norm_num : Nat.Prime 59) c59 c114 (by decide) (by decide) (by decide)
private theorem w18 : hasWitness 18 := useWitness (by norm_num : Nat.Prime 61) c61 c878 (by decide) (by decide) (by decide)
private theorem w19 : hasWitness 19 := useWitness (by norm_num : Nat.Prime 67) c67 c164 (by decide) (by decide) (by decide)
private theorem w20 : hasWitness 20 := useWitness (by norm_num : Nat.Prime 71) c71 c68 (by decide) (by decide) (by decide)
private theorem w21 : hasWitness 21 := useWitness (by norm_num : Nat.Prime 73) c73 c798 (by decide) (by decide) (by decide)
private theorem w22 : hasWitness 22 := useWitness (by norm_num : Nat.Prime 79) c79 c104 (by decide) (by decide) (by decide)
private theorem w23 : hasWitness 23 := useWitness (by norm_num : Nat.Prime 83) c83 c1034 (by decide) (by decide) (by decide)
private theorem w24 : hasWitness 24 := useWitness (by norm_num : Nat.Prime 89) c89 c74 (by decide) (by decide) (by decide)
private theorem w25 : hasWitness 25 := useWitness (by norm_num : Nat.Prime 97) c97 c1874 (by decide) (by decide) (by decide)
private theorem w26 : hasWitness 26 := useWitness (by norm_num : Nat.Prime 101) c101 c2918 (by decide) (by decide) (by decide)
private theorem w27 : hasWitness 27 := useWitness (by norm_num : Nat.Prime 103) c103 c1512 (by decide) (by decide) (by decide)
private theorem w28 : hasWitness 28 := useWitness (by norm_num : Nat.Prime 107) c107 c90 (by decide) (by decide) (by decide)
private theorem w29 : hasWitness 29 := useWitness (by norm_num : Nat.Prime 109) c109 c492 (by decide) (by decide) (by decide)
private theorem w30 : hasWitness 30 := useWitness (by norm_num : Nat.Prime 113) c113 c80 (by decide) (by decide) (by decide)
private theorem w31 : hasWitness 31 := useWitness (by norm_num : Nat.Prime 127) c127 c54 (by decide) (by decide) (by decide)
private theorem w32 : hasWitness 32 := useWitness (by norm_num : Nat.Prime 131) c131 c1032 (by decide) (by decide) (by decide)
private theorem w33 : hasWitness 33 := useWitness (by norm_num : Nat.Prime 137) c137 c6680 (by decide) (by decide) (by decide)
private theorem w34 : hasWitness 34 := useWitness (by norm_num : Nat.Prime 139) c139 c1454 (by decide) (by decide) (by decide)
private theorem w35 : hasWitness 35 := useWitness (by norm_num : Nat.Prime 149) c149 c824 (by decide) (by decide) (by decide)
private theorem w36 : hasWitness 36 := useWitness (by norm_num : Nat.Prime 151) c151 c810 (by decide) (by decide) (by decide)
private theorem w37 : hasWitness 37 := useWitness (by norm_num : Nat.Prime 157) c157 c1304 (by decide) (by decide) (by decide)
private theorem w38 : hasWitness 38 := useWitness (by norm_num : Nat.Prime 163) c163 c7014 (by decide) (by decide) (by decide)
private theorem w39 : hasWitness 39 := useWitness (by norm_num : Nat.Prime 167) c167 c62 (by decide) (by decide) (by decide)
private theorem w40 : hasWitness 40 := useWitness (by norm_num : Nat.Prime 173) c173 c758 (by decide) (by decide) (by decide)
private theorem w41 : hasWitness 41 := useWitness (by norm_num : Nat.Prime 179) c179 c824 (by decide) (by decide) (by decide)
private theorem w42 : hasWitness 42 := useWitness (by norm_num : Nat.Prime 181) c181 c2054 (by decide) (by decide) (by decide)
private theorem w43 : hasWitness 43 := useWitness (by norm_num : Nat.Prime 191) c191 c350 (by decide) (by decide) (by decide)
private theorem w44 : hasWitness 44 := useWitness (by norm_num : Nat.Prime 193) c193 c272 (by decide) (by decide) (by decide)
private theorem w45 : hasWitness 45 := useWitness (by norm_num : Nat.Prime 197) c197 c1934 (by decide) (by decide) (by decide)
private theorem w46 : hasWitness 46 := useWitness (by norm_num : Nat.Prime 199) c199 c3990 (by decide) (by decide) (by decide)
private theorem w47 : hasWitness 47 := useWitness (by norm_num : Nat.Prime 211) c211 c1490 (by decide) (by decide) (by decide)
private theorem w48 : hasWitness 48 := useWitness (by norm_num : Nat.Prime 223) c223 c1292 (by decide) (by decide) (by decide)
private theorem w49 : hasWitness 49 := useWitness (by norm_num : Nat.Prime 227) c227 c1448 (by decide) (by decide) (by decide)
private theorem w50 : hasWitness 50 := useWitness (by norm_num : Nat.Prime 229) c229 c270 (by decide) (by decide) (by decide)
private theorem w51 : hasWitness 51 := useWitness (by norm_num : Nat.Prime 233) c233 c1382 (by decide) (by decide) (by decide)
private theorem w52 : hasWitness 52 := useWitness (by norm_num : Nat.Prime 239) c239 c1742 (by decide) (by decide) (by decide)
private theorem w53 : hasWitness 53 := useWitness (by norm_num : Nat.Prime 241) c241 c1182 (by decide) (by decide) (by decide)
private theorem w54 : hasWitness 54 := useWitness (by norm_num : Nat.Prime 251) c251 c3908 (by decide) (by decide) (by decide)
private theorem w55 : hasWitness 55 := useWitness (by norm_num : Nat.Prime 257) c257 c830 (by decide) (by decide) (by decide)
private theorem w56 : hasWitness 56 := useWitness (by norm_num : Nat.Prime 263) c263 c5438 (by decide) (by decide) (by decide)
private theorem w57 : hasWitness 57 := useWitness (by norm_num : Nat.Prime 269) c269 c642 (by decide) (by decide) (by decide)
private theorem w58 : hasWitness 58 := useWitness (by norm_num : Nat.Prime 271) c271 c1098 (by decide) (by decide) (by decide)
private theorem w59 : hasWitness 59 := useWitness (by norm_num : Nat.Prime 277) c277 c464 (by decide) (by decide) (by decide)
private theorem w60 : hasWitness 60 := useWitness (by norm_num : Nat.Prime 281) c281 c354 (by decide) (by decide) (by decide)
private theorem w61 : hasWitness 61 := useWitness (by norm_num : Nat.Prime 283) c283 c998 (by decide) (by decide) (by decide)
private theorem w62 : hasWitness 62 := useWitness (by norm_num : Nat.Prime 293) c293 c3218 (by decide) (by decide) (by decide)
private theorem w63 : hasWitness 63 := useWitness (by norm_num : Nat.Prime 307) c307 c284 (by decide) (by decide) (by decide)
private theorem w64 : hasWitness 64 := useWitness (by norm_num : Nat.Prime 311) c311 c3210 (by decide) (by decide) (by decide)
private theorem w65 : hasWitness 65 := useWitness (by norm_num : Nat.Prime 313) c313 c1194 (by decide) (by decide) (by decide)
private theorem w66 : hasWitness 66 := useWitness (by norm_num : Nat.Prime 317) c317 c212 (by decide) (by decide) (by decide)
private theorem w67 : hasWitness 67 := useWitness (by norm_num : Nat.Prime 331) c331 c294 (by decide) (by decide) (by decide)
private theorem w68 : hasWitness 68 := useWitness (by norm_num : Nat.Prime 337) c337 c810 (by decide) (by decide) (by decide)
private theorem w69 : hasWitness 69 := useWitness (by norm_num : Nat.Prime 347) c347 c4298 (by decide) (by decide) (by decide)
private theorem w70 : hasWitness 70 := useWitness (by norm_num : Nat.Prime 349) c349 c3710 (by decide) (by decide) (by decide)
private theorem w71 : hasWitness 71 := useWitness (by norm_num : Nat.Prime 353) c353 c4664 (by decide) (by decide) (by decide)
private theorem w72 : hasWitness 72 := useWitness (by norm_num : Nat.Prime 359) c359 c1694 (by decide) (by decide) (by decide)
private theorem w73 : hasWitness 73 := useWitness (by norm_num : Nat.Prime 367) c367 c2400 (by decide) (by decide) (by decide)
private theorem w74 : hasWitness 74 := useWitness (by norm_num : Nat.Prime 373) c373 c462 (by decide) (by decide) (by decide)
private theorem w75 : hasWitness 75 := useWitness (by norm_num : Nat.Prime 379) c379 c332 (by decide) (by decide) (by decide)
private theorem w76 : hasWitness 76 := useWitness (by norm_num : Nat.Prime 383) c383 c182 (by decide) (by decide) (by decide)
private theorem w77 : hasWitness 77 := useWitness (by norm_num : Nat.Prime 389) c389 c8748 (by decide) (by decide) (by decide)
private theorem w78 : hasWitness 78 := useWitness (by norm_num : Nat.Prime 397) c397 c384 (by decide) (by decide) (by decide)
private theorem w79 : hasWitness 79 := useWitness (by norm_num : Nat.Prime 401) c401 c6842 (by decide) (by decide) (by decide)
private theorem w80 : hasWitness 80 := useWitness (by norm_num : Nat.Prime 409) c409 c1260 (by decide) (by decide) (by decide)
private theorem w81 : hasWitness 81 := useWitness (by norm_num : Nat.Prime 419) c419 c9312 (by decide) (by decide) (by decide)
private theorem w82 : hasWitness 82 := useWitness (by norm_num : Nat.Prime 421) c421 c440 (by decide) (by decide) (by decide)
private theorem w83 : hasWitness 83 := useWitness (by norm_num : Nat.Prime 431) c431 c6884 (by decide) (by decide) (by decide)
private theorem w84 : hasWitness 84 := useWitness (by norm_num : Nat.Prime 433) c433 c1182 (by decide) (by decide) (by decide)
private theorem w85 : hasWitness 85 := useWitness (by norm_num : Nat.Prime 439) c439 c1290 (by decide) (by decide) (by decide)
private theorem w86 : hasWitness 86 := useWitness (by norm_num : Nat.Prime 443) c443 c702 (by decide) (by decide) (by decide)
private theorem w87 : hasWitness 87 := useWitness (by norm_num : Nat.Prime 449) c449 c572 (by decide) (by decide) (by decide)
private theorem w88 : hasWitness 88 := useWitness (by norm_num : Nat.Prime 457) c457 c108 (by decide) (by decide) (by decide)
private theorem w89 : hasWitness 89 := useWitness (by norm_num : Nat.Prime 461) c461 c1628 (by decide) (by decide) (by decide)
private theorem w90 : hasWitness 90 := useWitness (by norm_num : Nat.Prime 463) c463 c3990 (by decide) (by decide) (by decide)
private theorem w91 : hasWitness 91 := useWitness (by norm_num : Nat.Prime 467) c467 c7640 (by decide) (by decide) (by decide)
private theorem w92 : hasWitness 92 := useWitness (by norm_num : Nat.Prime 479) c479 c348 (by decide) (by decide) (by decide)
private theorem w93 : hasWitness 93 := useWitness (by norm_num : Nat.Prime 487) c487 c7482 (by decide) (by decide) (by decide)
private theorem w94 : hasWitness 94 := useWitness (by norm_num : Nat.Prime 491) c491 c5982 (by decide) (by decide) (by decide)
private theorem w95 : hasWitness 95 := useWitness (by norm_num : Nat.Prime 499) c499 c432 (by decide) (by decide) (by decide)
private theorem w96 : hasWitness 96 := useWitness (by norm_num : Nat.Prime 503) c503 c10338 (by decide) (by decide) (by decide)
private theorem w97 : hasWitness 97 := useWitness (by norm_num : Nat.Prime 509) c509 c12348 (by decide) (by decide) (by decide)
private theorem w98 : hasWitness 98 := useWitness (by norm_num : Nat.Prime 521) c521 c1668 (by decide) (by decide) (by decide)
private theorem w99 : hasWitness 99 := useWitness (by norm_num : Nat.Prime 523) c523 c1722 (by decide) (by decide) (by decide)
private theorem w100 : hasWitness 100 := useWitness (by norm_num : Nat.Prime 541) c541 c1218 (by decide) (by decide) (by decide)
private theorem w101 : hasWitness 101 := useWitness (by norm_num : Nat.Prime 547) c547 c8388 (by decide) (by decide) (by decide)
private theorem w102 : hasWitness 102 := useWitness (by norm_num : Nat.Prime 557) c557 c1292 (by decide) (by decide) (by decide)
private theorem w103 : hasWitness 103 := useWitness (by norm_num : Nat.Prime 563) c563 c10668 (by decide) (by decide) (by decide)
private theorem w104 : hasWitness 104 := useWitness (by norm_num : Nat.Prime 569) c569 c150 (by decide) (by decide) (by decide)
private theorem w105 : hasWitness 105 := useWitness (by norm_num : Nat.Prime 571) c571 c1694 (by decide) (by decide) (by decide)
private theorem w106 : hasWitness 106 := useWitness (by norm_num : Nat.Prime 577) c577 c13164 (by decide) (by decide) (by decide)
private theorem w107 : hasWitness 107 := useWitness (by norm_num : Nat.Prime 587) c587 c1700 (by decide) (by decide) (by decide)
private theorem w108 : hasWitness 108 := useWitness (by norm_num : Nat.Prime 593) c593 c1052 (by decide) (by decide) (by decide)
private theorem w109 : hasWitness 109 := useWitness (by norm_num : Nat.Prime 599) c599 c3122 (by decide) (by decide) (by decide)
private theorem w110 : hasWitness 110 := useWitness (by norm_num : Nat.Prime 601) c601 c4862 (by decide) (by decide) (by decide)
private theorem w111 : hasWitness 111 := useWitness (by norm_num : Nat.Prime 607) c607 c4862 (by decide) (by decide) (by decide)
private theorem w112 : hasWitness 112 := useWitness (by norm_num : Nat.Prime 613) c613 c308 (by decide) (by decide) (by decide)
private theorem w113 : hasWitness 113 := useWitness (by norm_num : Nat.Prime 617) c617 c132 (by decide) (by decide) (by decide)
private theorem w114 : hasWitness 114 := useWitness (by norm_num : Nat.Prime 619) c619 c3314 (by decide) (by decide) (by decide)
private theorem w115 : hasWitness 115 := useWitness (by norm_num : Nat.Prime 631) c631 c1040 (by decide) (by decide) (by decide)
private theorem w116 : hasWitness 116 := useWitness (by norm_num : Nat.Prime 641) c641 c1230 (by decide) (by decide) (by decide)
private theorem w117 : hasWitness 117 := useWitness (by norm_num : Nat.Prime 643) c643 c22640 (by decide) (by decide) (by decide)
private theorem w118 : hasWitness 118 := useWitness (by norm_num : Nat.Prime 647) c647 c28412 (by decide) (by decide) (by decide)
private theorem w119 : hasWitness 119 := useWitness (by norm_num : Nat.Prime 653) c653 c9372 (by decide) (by decide) (by decide)
private theorem w120 : hasWitness 120 := useWitness (by norm_num : Nat.Prime 659) c659 c644 (by decide) (by decide) (by decide)
private theorem w121 : hasWitness 121 := useWitness (by norm_num : Nat.Prime 661) c661 c10260 (by decide) (by decide) (by decide)
private theorem w122 : hasWitness 122 := useWitness (by norm_num : Nat.Prime 673) c673 c500 (by decide) (by decide) (by decide)
private theorem w123 : hasWitness 123 := useWitness (by norm_num : Nat.Prime 677) c677 c4988 (by decide) (by decide) (by decide)
private theorem w124 : hasWitness 124 := useWitness (by norm_num : Nat.Prime 683) c683 c992 (by decide) (by decide) (by decide)
private theorem w125 : hasWitness 125 := useWitness (by norm_num : Nat.Prime 691) c691 c5802 (by decide) (by decide) (by decide)
private theorem w126 : hasWitness 126 := useWitness (by norm_num : Nat.Prime 701) c701 c8292 (by decide) (by decide) (by decide)
private theorem w127 : hasWitness 127 := useWitness (by norm_num : Nat.Prime 709) c709 c140 (by decide) (by decide) (by decide)
private theorem w128 : hasWitness 128 := useWitness (by norm_num : Nat.Prime 719) c719 c3572 (by decide) (by decide) (by decide)
private theorem w129 : hasWitness 129 := useWitness (by norm_num : Nat.Prime 727) c727 c1914 (by decide) (by decide) (by decide)
private theorem w130 : hasWitness 130 := useWitness (by norm_num : Nat.Prime 733) c733 c1302 (by decide) (by decide) (by decide)
private theorem w131 : hasWitness 131 := useWitness (by norm_num : Nat.Prime 739) c739 c1238 (by decide) (by decide) (by decide)
private theorem w132 : hasWitness 132 := useWitness (by norm_num : Nat.Prime 743) c743 c12410 (by decide) (by decide) (by decide)
private theorem w133 : hasWitness 133 := useWitness (by norm_num : Nat.Prime 751) c751 c942 (by decide) (by decide) (by decide)
private theorem w134 : hasWitness 134 := useWitness (by norm_num : Nat.Prime 757) c757 c8444 (by decide) (by decide) (by decide)
private theorem w135 : hasWitness 135 := useWitness (by norm_num : Nat.Prime 761) c761 c22134 (by decide) (by decide) (by decide)
private theorem w136 : hasWitness 136 := useWitness (by norm_num : Nat.Prime 769) c769 c11070 (by decide) (by decide) (by decide)
private theorem w137 : hasWitness 137 := useWitness (by norm_num : Nat.Prime 773) c773 c1748 (by decide) (by decide) (by decide)
private theorem w138 : hasWitness 138 := useWitness (by norm_num : Nat.Prime 787) c787 c2550 (by decide) (by decide) (by decide)
private theorem w139 : hasWitness 139 := useWitness (by norm_num : Nat.Prime 797) c797 c6218 (by decide) (by decide) (by decide)
private theorem w140 : hasWitness 140 := useWitness (by norm_num : Nat.Prime 809) c809 c152 (by decide) (by decide) (by decide)
private theorem w141 : hasWitness 141 := useWitness (by norm_num : Nat.Prime 811) c811 c972 (by decide) (by decide) (by decide)
private theorem w142 : hasWitness 142 := useWitness (by norm_num : Nat.Prime 821) c821 c2340 (by decide) (by decide) (by decide)
private theorem w143 : hasWitness 143 := useWitness (by norm_num : Nat.Prime 823) c823 c444 (by decide) (by decide) (by decide)
private theorem w144 : hasWitness 144 := useWitness (by norm_num : Nat.Prime 827) c827 c2684 (by decide) (by decide) (by decide)
private theorem w145 : hasWitness 145 := useWitness (by norm_num : Nat.Prime 829) c829 c12548 (by decide) (by decide) (by decide)
private theorem w146 : hasWitness 146 := useWitness (by norm_num : Nat.Prime 839) c839 c1224 (by decide) (by decide) (by decide)
private theorem w147 : hasWitness 147 := useWitness (by norm_num : Nat.Prime 853) c853 c6600 (by decide) (by decide) (by decide)
private theorem w148 : hasWitness 148 := useWitness (by norm_num : Nat.Prime 857) c857 c15332 (by decide) (by decide) (by decide)
private theorem w149 : hasWitness 149 := useWitness (by norm_num : Nat.Prime 859) c859 c4052 (by decide) (by decide) (by decide)
private theorem w150 : hasWitness 150 := useWitness (by norm_num : Nat.Prime 863) c863 c3348 (by decide) (by decide) (by decide)
private theorem w151 : hasWitness 151 := useWitness (by norm_num : Nat.Prime 877) c877 c6692 (by decide) (by decide) (by decide)
private theorem w152 : hasWitness 152 := useWitness (by norm_num : Nat.Prime 881) c881 c5022 (by decide) (by decide) (by decide)
private theorem w153 : hasWitness 153 := useWitness (by norm_num : Nat.Prime 883) c883 c12548 (by decide) (by decide) (by decide)
private theorem w154 : hasWitness 154 := useWitness (by norm_num : Nat.Prime 887) c887 c14304 (by decide) (by decide) (by decide)
private theorem w155 : hasWitness 155 := useWitness (by norm_num : Nat.Prime 907) c907 c9152 (by decide) (by decide) (by decide)
private theorem w156 : hasWitness 156 := useWitness (by norm_num : Nat.Prime 911) c911 c23118 (by decide) (by decide) (by decide)
private theorem w157 : hasWitness 157 := useWitness (by norm_num : Nat.Prime 919) c919 c15602 (by decide) (by decide) (by decide)
private theorem w158 : hasWitness 158 := useWitness (by norm_num : Nat.Prime 929) c929 c7938 (by decide) (by decide) (by decide)
private theorem w159 : hasWitness 159 := useWitness (by norm_num : Nat.Prime 937) c937 c28230 (by decide) (by decide) (by decide)
private theorem w160 : hasWitness 160 := useWitness (by norm_num : Nat.Prime 941) c941 c3734 (by decide) (by decide) (by decide)
private theorem w161 : hasWitness 161 := useWitness (by norm_num : Nat.Prime 947) c947 c6198 (by decide) (by decide) (by decide)
private theorem w162 : hasWitness 162 := useWitness (by norm_num : Nat.Prime 953) c953 c3300 (by decide) (by decide) (by decide)
private theorem w163 : hasWitness 163 := useWitness (by norm_num : Nat.Prime 967) c967 c11940 (by decide) (by decide) (by decide)
private theorem w164 : hasWitness 164 := useWitness (by norm_num : Nat.Prime 971) c971 c23132 (by decide) (by decide) (by decide)
private theorem w165 : hasWitness 165 := useWitness (by norm_num : Nat.Prime 977) c977 c13034 (by decide) (by decide) (by decide)
private theorem w166 : hasWitness 166 := useWitness (by norm_num : Nat.Prime 983) c983 c524 (by decide) (by decide) (by decide)
private theorem w167 : hasWitness 167 := useWitness (by norm_num : Nat.Prime 991) c991 c1034 (by decide) (by decide) (by decide)
private theorem w168 : hasWitness 168 := useWitness (by norm_num : Nat.Prime 997) c997 c21024 (by decide) (by decide) (by decide)
private theorem w169 : hasWitness 169 := useWitness (by norm_num : Nat.Prime 1009) c1009 c40094 (by decide) (by decide) (by decide)
private theorem w170 : hasWitness 170 := useWitness (by norm_num : Nat.Prime 1013) c1013 c7790 (by decide) (by decide) (by decide)
private theorem w171 : hasWitness 171 := useWitness (by norm_num : Nat.Prime 1019) c1019 c1088 (by decide) (by decide) (by decide)
private theorem w172 : hasWitness 172 := useWitness (by norm_num : Nat.Prime 1021) c1021 c57204 (by decide) (by decide) (by decide)
private theorem w173 : hasWitness 173 := useWitness (by norm_num : Nat.Prime 1031) c1031 c5652 (by decide) (by decide) (by decide)
private theorem w174 : hasWitness 174 := useWitness (by norm_num : Nat.Prime 1033) c1033 c2028 (by decide) (by decide) (by decide)
private theorem w175 : hasWitness 175 := useWitness (by norm_num : Nat.Prime 1039) c1039 c18044 (by decide) (by decide) (by decide)
private theorem w176 : hasWitness 176 := useWitness (by norm_num : Nat.Prime 1049) c1049 c2384 (by decide) (by decide) (by decide)
private theorem w177 : hasWitness 177 := useWitness (by norm_num : Nat.Prime 1051) c1051 c5882 (by decide) (by decide) (by decide)
private theorem w178 : hasWitness 178 := useWitness (by norm_num : Nat.Prime 1061) c1061 c1362 (by decide) (by decide) (by decide)
private theorem w179 : hasWitness 179 := useWitness (by norm_num : Nat.Prime 1063) c1063 c2798 (by decide) (by decide) (by decide)
private theorem w180 : hasWitness 180 := useWitness (by norm_num : Nat.Prime 1069) c1069 c2142 (by decide) (by decide) (by decide)
private theorem w181 : hasWitness 181 := useWitness (by norm_num : Nat.Prime 1087) c1087 c1908 (by decide) (by decide) (by decide)
private theorem w182 : hasWitness 182 := useWitness (by norm_num : Nat.Prime 1091) c1091 c18458 (by decide) (by decide) (by decide)
private theorem w183 : hasWitness 183 := useWitness (by norm_num : Nat.Prime 1093) c1093 c2940 (by decide) (by decide) (by decide)
private theorem w184 : hasWitness 184 := useWitness (by norm_num : Nat.Prime 1097) c1097 c4958 (by decide) (by decide) (by decide)
private theorem w185 : hasWitness 185 := useWitness (by norm_num : Nat.Prime 1103) c1103 c9392 (by decide) (by decide) (by decide)
private theorem w186 : hasWitness 186 := useWitness (by norm_num : Nat.Prime 1109) c1109 c3548 (by decide) (by decide) (by decide)
private theorem w187 : hasWitness 187 := useWitness (by norm_num : Nat.Prime 1117) c1117 c8364 (by decide) (by decide) (by decide)
private theorem w188 : hasWitness 188 := useWitness (by norm_num : Nat.Prime 1123) c1123 c2820 (by decide) (by decide) (by decide)
private theorem w189 : hasWitness 189 := useWitness (by norm_num : Nat.Prime 1129) c1129 c2090 (by decide) (by decide) (by decide)
private theorem w190 : hasWitness 190 := useWitness (by norm_num : Nat.Prime 1151) c1151 c8082 (by decide) (by decide) (by decide)
private theorem w191 : hasWitness 191 := useWitness (by norm_num : Nat.Prime 1153) c1153 c7704 (by decide) (by decide) (by decide)
private theorem w192 : hasWitness 192 := useWitness (by norm_num : Nat.Prime 1163) c1163 c4722 (by decide) (by decide) (by decide)
private theorem w193 : hasWitness 193 := useWitness (by norm_num : Nat.Prime 1171) c1171 c588 (by decide) (by decide) (by decide)
private theorem w194 : hasWitness 194 := useWitness (by norm_num : Nat.Prime 1181) c1181 c12044 (by decide) (by decide) (by decide)
private theorem w195 : hasWitness 195 := useWitness (by norm_num : Nat.Prime 1187) c1187 c16662 (by decide) (by decide) (by decide)
private theorem w196 : hasWitness 196 := useWitness (by norm_num : Nat.Prime 1193) c1193 c4722 (by decide) (by decide) (by decide)
private theorem w197 : hasWitness 197 := useWitness (by norm_num : Nat.Prime 1201) c1201 c4094 (by decide) (by decide) (by decide)
private theorem w198 : hasWitness 198 := useWitness (by norm_num : Nat.Prime 1213) c1213 c32370 (by decide) (by decide) (by decide)
private theorem w199 : hasWitness 199 := useWitness (by norm_num : Nat.Prime 1217) c1217 c34314 (by decide) (by decide) (by decide)
private theorem w200 : hasWitness 200 := useWitness (by norm_num : Nat.Prime 1223) c1223 c3002 (by decide) (by decide) (by decide)
private theorem w201 : hasWitness 201 := useWitness (by norm_num : Nat.Prime 1229) c1229 c1638 (by decide) (by decide) (by decide)
private theorem w202 : hasWitness 202 := useWitness (by norm_num : Nat.Prime 1231) c1231 c2754 (by decide) (by decide) (by decide)
private theorem w203 : hasWitness 203 := useWitness (by norm_num : Nat.Prime 1237) c1237 c1020 (by decide) (by decide) (by decide)
private theorem w204 : hasWitness 204 := useWitness (by norm_num : Nat.Prime 1249) c1249 c20270 (by decide) (by decide) (by decide)
private theorem w205 : hasWitness 205 := useWitness (by norm_num : Nat.Prime 1259) c1259 c3798 (by decide) (by decide) (by decide)
private theorem w206 : hasWitness 206 := useWitness (by norm_num : Nat.Prime 1277) c1277 c194 (by decide) (by decide) (by decide)
private theorem w207 : hasWitness 207 := useWitness (by norm_num : Nat.Prime 1279) c1279 c5190 (by decide) (by decide) (by decide)
private theorem w208 : hasWitness 208 := useWitness (by norm_num : Nat.Prime 1283) c1283 c9740 (by decide) (by decide) (by decide)
private theorem w209 : hasWitness 209 := useWitness (by norm_num : Nat.Prime 1289) c1289 c16562 (by decide) (by decide) (by decide)
private theorem w210 : hasWitness 210 := useWitness (by norm_num : Nat.Prime 1291) c1291 c2268 (by decide) (by decide) (by decide)
private theorem w211 : hasWitness 211 := useWitness (by norm_num : Nat.Prime 1297) c1297 c12302 (by decide) (by decide) (by decide)
private theorem w212 : hasWitness 212 := useWitness (by norm_num : Nat.Prime 1301) c1301 c3168 (by decide) (by decide) (by decide)
private theorem w213 : hasWitness 213 := useWitness (by norm_num : Nat.Prime 1303) c1303 c7794 (by decide) (by decide) (by decide)
private theorem w214 : hasWitness 214 := useWitness (by norm_num : Nat.Prime 1307) c1307 c8234 (by decide) (by decide) (by decide)
private theorem w215 : hasWitness 215 := useWitness (by norm_num : Nat.Prime 1319) c1319 c9818 (by decide) (by decide) (by decide)
private theorem w216 : hasWitness 216 := useWitness (by norm_num : Nat.Prime 1321) c1321 c11252 (by decide) (by decide) (by decide)
private theorem w217 : hasWitness 217 := useWitness (by norm_num : Nat.Prime 1327) c1327 c16938 (by decide) (by decide) (by decide)
private theorem w218 : hasWitness 218 := useWitness (by norm_num : Nat.Prime 1361) c1361 c8222 (by decide) (by decide) (by decide)
private theorem w219 : hasWitness 219 := useWitness (by norm_num : Nat.Prime 1367) c1367 c3720 (by decide) (by decide) (by decide)
private theorem w220 : hasWitness 220 := useWitness (by norm_num : Nat.Prime 1373) c1373 c33462 (by decide) (by decide) (by decide)
private theorem w221 : hasWitness 221 := useWitness (by norm_num : Nat.Prime 1381) c1381 c4520 (by decide) (by decide) (by decide)
private theorem w222 : hasWitness 222 := useWitness (by norm_num : Nat.Prime 1399) c1399 c44270 (by decide) (by decide) (by decide)
private theorem w223 : hasWitness 223 := useWitness (by norm_num : Nat.Prime 1409) c1409 c200 (by decide) (by decide) (by decide)
private theorem w224 : hasWitness 224 := useWitness (by norm_num : Nat.Prime 1423) c1423 c4508 (by decide) (by decide) (by decide)
private theorem w225 : hasWitness 225 := useWitness (by norm_num : Nat.Prime 1427) c1427 c5232 (by decide) (by decide) (by decide)
private theorem w226 : hasWitness 226 := useWitness (by norm_num : Nat.Prime 1429) c1429 c4814 (by decide) (by decide) (by decide)
private theorem w227 : hasWitness 227 := useWitness (by norm_num : Nat.Prime 1433) c1433 c3582 (by decide) (by decide) (by decide)
private theorem w228 : hasWitness 228 := useWitness (by norm_num : Nat.Prime 1439) c1439 c1710 (by decide) (by decide) (by decide)
private theorem w229 : hasWitness 229 := useWitness (by norm_num : Nat.Prime 1447) c1447 c12434 (by decide) (by decide) (by decide)
private theorem w230 : hasWitness 230 := useWitness (by norm_num : Nat.Prime 1451) c1451 c12504 (by decide) (by decide) (by decide)
private theorem w231 : hasWitness 231 := useWitness (by norm_num : Nat.Prime 1453) c1453 c10772 (by decide) (by decide) (by decide)
private theorem w232 : hasWitness 232 := useWitness (by norm_num : Nat.Prime 1459) c1459 c73310 (by decide) (by decide) (by decide)
private theorem w233 : hasWitness 233 := useWitness (by norm_num : Nat.Prime 1471) c1471 c5738 (by decide) (by decide) (by decide)
private theorem w234 : hasWitness 234 := useWitness (by norm_num : Nat.Prime 1481) c1481 c2154 (by decide) (by decide) (by decide)
private theorem w235 : hasWitness 235 := useWitness (by norm_num : Nat.Prime 1483) c1483 c11904 (by decide) (by decide) (by decide)
private theorem w236 : hasWitness 236 := useWitness (by norm_num : Nat.Prime 1487) c1487 c24684 (by decide) (by decide) (by decide)
private theorem w237 : hasWitness 237 := useWitness (by norm_num : Nat.Prime 1489) c1489 c26450 (by decide) (by decide) (by decide)
private theorem w238 : hasWitness 238 := useWitness (by norm_num : Nat.Prime 1493) c1493 c7412 (by decide) (by decide) (by decide)
private theorem w239 : hasWitness 239 := useWitness (by norm_num : Nat.Prime 1499) c1499 c12968 (by decide) (by decide) (by decide)
private theorem w240 : hasWitness 240 := useWitness (by norm_num : Nat.Prime 1511) c1511 c3000 (by decide) (by decide) (by decide)
private theorem w241 : hasWitness 241 := useWitness (by norm_num : Nat.Prime 1523) c1523 c1812 (by decide) (by decide) (by decide)
private theorem w242 : hasWitness 242 := useWitness (by norm_num : Nat.Prime 1531) c1531 c6380 (by decide) (by decide) (by decide)
private theorem w243 : hasWitness 243 := useWitness (by norm_num : Nat.Prime 1543) c1543 c398 (by decide) (by decide) (by decide)
private theorem w244 : hasWitness 244 := useWitness (by norm_num : Nat.Prime 1549) c1549 c15078 (by decide) (by decide) (by decide)
private theorem w245 : hasWitness 245 := useWitness (by norm_num : Nat.Prime 1553) c1553 c2130 (by decide) (by decide) (by decide)
private theorem w246 : hasWitness 246 := useWitness (by norm_num : Nat.Prime 1559) c1559 c25118 (by decide) (by decide) (by decide)
private theorem w247 : hasWitness 247 := useWitness (by norm_num : Nat.Prime 1567) c1567 c52182 (by decide) (by decide) (by decide)
private theorem w248 : hasWitness 248 := useWitness (by norm_num : Nat.Prime 1571) c1571 c25154 (by decide) (by decide) (by decide)
private theorem w249 : hasWitness 249 := useWitness (by norm_num : Nat.Prime 1579) c1579 c9404 (by decide) (by decide) (by decide)
private theorem w250 : hasWitness 250 := useWitness (by norm_num : Nat.Prime 1583) c1583 c27408 (by decide) (by decide) (by decide)
private theorem w251 : hasWitness 251 := useWitness (by norm_num : Nat.Prime 1597) c1597 c28182 (by decide) (by decide) (by decide)
private theorem w252 : hasWitness 252 := useWitness (by norm_num : Nat.Prime 1601) c1601 c20354 (by decide) (by decide) (by decide)
private theorem w253 : hasWitness 253 := useWitness (by norm_num : Nat.Prime 1607) c1607 c1010 (by decide) (by decide) (by decide)
private theorem w254 : hasWitness 254 := useWitness (by norm_num : Nat.Prime 1609) c1609 c2054 (by decide) (by decide) (by decide)
private theorem w255 : hasWitness 255 := useWitness (by norm_num : Nat.Prime 1613) c1613 c10568 (by decide) (by decide) (by decide)
private theorem w256 : hasWitness 256 := useWitness (by norm_num : Nat.Prime 1619) c1619 c2658 (by decide) (by decide) (by decide)
private theorem w257 : hasWitness 257 := useWitness (by norm_num : Nat.Prime 1621) c1621 c6552 (by decide) (by decide) (by decide)
private theorem w258 : hasWitness 258 := useWitness (by norm_num : Nat.Prime 1627) c1627 c1790 (by decide) (by decide) (by decide)
private theorem w259 : hasWitness 259 := useWitness (by norm_num : Nat.Prime 1637) c1637 c9614 (by decide) (by decide) (by decide)
private theorem w260 : hasWitness 260 := useWitness (by norm_num : Nat.Prime 1657) c1657 c360 (by decide) (by decide) (by decide)
private theorem w261 : hasWitness 261 := useWitness (by norm_num : Nat.Prime 1663) c1663 c33740 (by decide) (by decide) (by decide)
private theorem w262 : hasWitness 262 := useWitness (by norm_num : Nat.Prime 1667) c1667 c12348 (by decide) (by decide) (by decide)
private theorem w263 : hasWitness 263 := useWitness (by norm_num : Nat.Prime 1669) c1669 c11384 (by decide) (by decide) (by decide)
private theorem w264 : hasWitness 264 := useWitness (by norm_num : Nat.Prime 1693) c1693 c6522 (by decide) (by decide) (by decide)
private theorem w265 : hasWitness 265 := useWitness (by norm_num : Nat.Prime 1697) c1697 c17808 (by decide) (by decide) (by decide)
private theorem w266 : hasWitness 266 := useWitness (by norm_num : Nat.Prime 1699) c1699 c15650 (by decide) (by decide) (by decide)
private theorem w267 : hasWitness 267 := useWitness (by norm_num : Nat.Prime 1709) c1709 c2664 (by decide) (by decide) (by decide)
private theorem w268 : hasWitness 268 := useWitness (by norm_num : Nat.Prime 1721) c1721 c19214 (by decide) (by decide) (by decide)
private theorem w269 : hasWitness 269 := useWitness (by norm_num : Nat.Prime 1723) c1723 c52238 (by decide) (by decide) (by decide)
private theorem w270 : hasWitness 270 := useWitness (by norm_num : Nat.Prime 1733) c1733 c20358 (by decide) (by decide) (by decide)
private theorem w271 : hasWitness 271 := useWitness (by norm_num : Nat.Prime 1741) c1741 c5348 (by decide) (by decide) (by decide)
private theorem w272 : hasWitness 272 := useWitness (by norm_num : Nat.Prime 1747) c1747 c42408 (by decide) (by decide) (by decide)
private theorem w273 : hasWitness 273 := useWitness (by norm_num : Nat.Prime 1753) c1753 c25658 (by decide) (by decide) (by decide)
private theorem w274 : hasWitness 274 := useWitness (by norm_num : Nat.Prime 1759) c1759 c1188 (by decide) (by decide) (by decide)
private theorem w275 : hasWitness 275 := useWitness (by norm_num : Nat.Prime 1777) c1777 c15648 (by decide) (by decide) (by decide)
private theorem w276 : hasWitness 276 := useWitness (by norm_num : Nat.Prime 1783) c1783 c1118 (by decide) (by decide) (by decide)
private theorem w277 : hasWitness 277 := useWitness (by norm_num : Nat.Prime 1787) c1787 c6068 (by decide) (by decide) (by decide)
private theorem w278 : hasWitness 278 := useWitness (by norm_num : Nat.Prime 1789) c1789 c27794 (by decide) (by decide) (by decide)
private theorem w279 : hasWitness 279 := useWitness (by norm_num : Nat.Prime 1801) c1801 c3660 (by decide) (by decide) (by decide)
private theorem w280 : hasWitness 280 := useWitness (by norm_num : Nat.Prime 1811) c1811 c822 (by decide) (by decide) (by decide)
private theorem w281 : hasWitness 281 := useWitness (by norm_num : Nat.Prime 1823) c1823 c4202 (by decide) (by decide) (by decide)
private theorem w282 : hasWitness 282 := useWitness (by norm_num : Nat.Prime 1831) c1831 c600 (by decide) (by decide) (by decide)
private theorem w283 : hasWitness 283 := useWitness (by norm_num : Nat.Prime 1847) c1847 c2000 (by decide) (by decide) (by decide)
private theorem w284 : hasWitness 284 := useWitness (by norm_num : Nat.Prime 1861) c1861 c18128 (by decide) (by decide) (by decide)
private theorem w285 : hasWitness 285 := useWitness (by norm_num : Nat.Prime 1867) c1867 c14010 (by decide) (by decide) (by decide)
private theorem w286 : hasWitness 286 := useWitness (by norm_num : Nat.Prime 1871) c1871 c7128 (by decide) (by decide) (by decide)
private theorem w287 : hasWitness 287 := useWitness (by norm_num : Nat.Prime 1873) c1873 c44520 (by decide) (by decide) (by decide)
private theorem w288 : hasWitness 288 := useWitness (by norm_num : Nat.Prime 1877) c1877 c13050 (by decide) (by decide) (by decide)
private theorem w289 : hasWitness 289 := useWitness (by norm_num : Nat.Prime 1879) c1879 c510 (by decide) (by decide) (by decide)
private theorem w290 : hasWitness 290 := useWitness (by norm_num : Nat.Prime 1889) c1889 c16448 (by decide) (by decide) (by decide)
private theorem w291 : hasWitness 291 := useWitness (by norm_num : Nat.Prime 1901) c1901 c984 (by decide) (by decide) (by decide)
private theorem w292 : hasWitness 292 := useWitness (by norm_num : Nat.Prime 1907) c1907 c29210 (by decide) (by decide) (by decide)
private theorem w293 : hasWitness 293 := useWitness (by norm_num : Nat.Prime 1913) c1913 c51680 (by decide) (by decide) (by decide)
private theorem w294 : hasWitness 294 := useWitness (by norm_num : Nat.Prime 1931) c1931 c26108 (by decide) (by decide) (by decide)
private theorem w295 : hasWitness 295 := useWitness (by norm_num : Nat.Prime 1933) c1933 c1232 (by decide) (by decide) (by decide)
private theorem w296 : hasWitness 296 := useWitness (by norm_num : Nat.Prime 1949) c1949 c10142 (by decide) (by decide) (by decide)
private theorem w297 : hasWitness 297 := useWitness (by norm_num : Nat.Prime 1951) c1951 c11550 (by decide) (by decide) (by decide)
private theorem w298 : hasWitness 298 := useWitness (by norm_num : Nat.Prime 1973) c1973 c4952 (by decide) (by decide) (by decide)
private theorem w299 : hasWitness 299 := useWitness (by norm_num : Nat.Prime 1979) c1979 c7902 (by decide) (by decide) (by decide)
private theorem w300 : hasWitness 300 := useWitness (by norm_num : Nat.Prime 1987) c1987 c19302 (by decide) (by decide) (by decide)
private theorem w301 : hasWitness 301 := useWitness (by norm_num : Nat.Prime 1993) c1993 c20682 (by decide) (by decide) (by decide)
private theorem w302 : hasWitness 302 := useWitness (by norm_num : Nat.Prime 1997) c1997 c19610 (by decide) (by decide) (by decide)
private theorem w303 : hasWitness 303 := useWitness (by norm_num : Nat.Prime 1999) c1999 c23912 (by decide) (by decide) (by decide)
private theorem w304 : hasWitness 304 := useWitness (by norm_num : Nat.Prime 2003) c2003 c1658 (by decide) (by decide) (by decide)
private theorem w305 : hasWitness 305 := useWitness (by norm_num : Nat.Prime 2011) c2011 c8564 (by decide) (by decide) (by decide)
private theorem w306 : hasWitness 306 := useWitness (by norm_num : Nat.Prime 2017) c2017 c28808 (by decide) (by decide) (by decide)
private theorem w307 : hasWitness 307 := useWitness (by norm_num : Nat.Prime 2027) c2027 c252 (by decide) (by decide) (by decide)
private theorem w308 : hasWitness 308 := useWitness (by norm_num : Nat.Prime 2029) c2029 c25448 (by decide) (by decide) (by decide)
private theorem w309 : hasWitness 309 := useWitness (by norm_num : Nat.Prime 2039) c2039 c26778 (by decide) (by decide) (by decide)
private theorem w310 : hasWitness 310 := useWitness (by norm_num : Nat.Prime 2053) c2053 c3360 (by decide) (by decide) (by decide)
private theorem w311 : hasWitness 311 := useWitness (by norm_num : Nat.Prime 2063) c2063 c1500 (by decide) (by decide) (by decide)
private theorem w312 : hasWitness 312 := useWitness (by norm_num : Nat.Prime 2069) c2069 c21032 (by decide) (by decide) (by decide)
private theorem w313 : hasWitness 313 := useWitness (by norm_num : Nat.Prime 2081) c2081 c12968 (by decide) (by decide) (by decide)
private theorem w314 : hasWitness 314 := useWitness (by norm_num : Nat.Prime 2083) c2083 c29684 (by decide) (by decide) (by decide)
private theorem w315 : hasWitness 315 := useWitness (by norm_num : Nat.Prime 2087) c2087 c22752 (by decide) (by decide) (by decide)
private theorem w316 : hasWitness 316 := useWitness (by norm_num : Nat.Prime 2089) c2089 c45590 (by decide) (by decide) (by decide)
private theorem w317 : hasWitness 317 := useWitness (by norm_num : Nat.Prime 2099) c2099 c32084 (by decide) (by decide) (by decide)
private theorem w318 : hasWitness 318 := useWitness (by norm_num : Nat.Prime 2111) c2111 c6144 (by decide) (by decide) (by decide)
private theorem w319 : hasWitness 319 := useWitness (by norm_num : Nat.Prime 2113) c2113 c32790 (by decide) (by decide) (by decide)
private theorem w320 : hasWitness 320 := useWitness (by norm_num : Nat.Prime 2129) c2129 c13670 (by decide) (by decide) (by decide)
private theorem w321 : hasWitness 321 := useWitness (by norm_num : Nat.Prime 2131) c2131 c660 (by decide) (by decide) (by decide)
private theorem w322 : hasWitness 322 := useWitness (by norm_num : Nat.Prime 2137) c2137 c36900 (by decide) (by decide) (by decide)
private theorem w323 : hasWitness 323 := useWitness (by norm_num : Nat.Prime 2141) c2141 c13314 (by decide) (by decide) (by decide)
private theorem w324 : hasWitness 324 := useWitness (by norm_num : Nat.Prime 2143) c2143 c10800 (by decide) (by decide) (by decide)
private theorem w325 : hasWitness 325 := useWitness (by norm_num : Nat.Prime 2153) c2153 c1880 (by decide) (by decide) (by decide)
private theorem w326 : hasWitness 326 := useWitness (by norm_num : Nat.Prime 2161) c2161 c8528 (by decide) (by decide) (by decide)
private theorem w327 : hasWitness 327 := useWitness (by norm_num : Nat.Prime 2179) c2179 c16140 (by decide) (by decide) (by decide)
private theorem w328 : hasWitness 328 := useWitness (by norm_num : Nat.Prime 2203) c2203 c30048 (by decide) (by decide) (by decide)
private theorem w329 : hasWitness 329 := useWitness (by norm_num : Nat.Prime 2207) c2207 c29222 (by decide) (by decide) (by decide)
private theorem w330 : hasWitness 330 := useWitness (by norm_num : Nat.Prime 2213) c2213 c51204 (by decide) (by decide) (by decide)
private theorem w331 : hasWitness 331 := useWitness (by norm_num : Nat.Prime 2221) c2221 c5408 (by decide) (by decide) (by decide)
private theorem w332 : hasWitness 332 := useWitness (by norm_num : Nat.Prime 2237) c2237 c23168 (by decide) (by decide) (by decide)
private theorem w333 : hasWitness 333 := useWitness (by norm_num : Nat.Prime 2239) c2239 c19404 (by decide) (by decide) (by decide)
private theorem w334 : hasWitness 334 := useWitness (by norm_num : Nat.Prime 2243) c2243 c5744 (by decide) (by decide) (by decide)
private theorem w335 : hasWitness 335 := useWitness (by norm_num : Nat.Prime 2251) c2251 c41342 (by decide) (by decide) (by decide)
private theorem w336 : hasWitness 336 := useWitness (by norm_num : Nat.Prime 2267) c2267 c1890 (by decide) (by decide) (by decide)
private theorem w337 : hasWitness 337 := useWitness (by norm_num : Nat.Prime 2269) c2269 c17240 (by decide) (by decide) (by decide)
private theorem w338 : hasWitness 338 := useWitness (by norm_num : Nat.Prime 2273) c2273 c3450 (by decide) (by decide) (by decide)
private theorem w339 : hasWitness 339 := useWitness (by norm_num : Nat.Prime 2281) c2281 c29148 (by decide) (by decide) (by decide)
private theorem w340 : hasWitness 340 := useWitness (by norm_num : Nat.Prime 2287) c2287 c17714 (by decide) (by decide) (by decide)
private theorem w341 : hasWitness 341 := useWitness (by norm_num : Nat.Prime 2293) c2293 c9014 (by decide) (by decide) (by decide)
private theorem w342 : hasWitness 342 := useWitness (by norm_num : Nat.Prime 2297) c2297 c1754 (by decide) (by decide) (by decide)
private theorem w343 : hasWitness 343 := useWitness (by norm_num : Nat.Prime 2309) c2309 c3542 (by decide) (by decide) (by decide)
private theorem w344 : hasWitness 344 := useWitness (by norm_num : Nat.Prime 2311) c2311 c3930 (by decide) (by decide) (by decide)
private theorem w345 : hasWitness 345 := useWitness (by norm_num : Nat.Prime 2333) c2333 c51972 (by decide) (by decide) (by decide)
private theorem w346 : hasWitness 346 := useWitness (by norm_num : Nat.Prime 2339) c2339 c45128 (by decide) (by decide) (by decide)
private theorem w347 : hasWitness 347 := useWitness (by norm_num : Nat.Prime 2341) c2341 c6092 (by decide) (by decide) (by decide)
private theorem w348 : hasWitness 348 := useWitness (by norm_num : Nat.Prime 2347) c2347 c21962 (by decide) (by decide) (by decide)
private theorem w349 : hasWitness 349 := useWitness (by norm_num : Nat.Prime 2351) c2351 c79140 (by decide) (by decide) (by decide)
private theorem w350 : hasWitness 350 := useWitness (by norm_num : Nat.Prime 2357) c2357 c12422 (by decide) (by decide) (by decide)
private theorem w351 : hasWitness 351 := useWitness (by norm_num : Nat.Prime 2371) c2371 c2180 (by decide) (by decide) (by decide)
private theorem w352 : hasWitness 352 := useWitness (by norm_num : Nat.Prime 2377) c2377 c42188 (by decide) (by decide) (by decide)
private theorem w353 : hasWitness 353 := useWitness (by norm_num : Nat.Prime 2381) c2381 c41078 (by decide) (by decide) (by decide)
private theorem w354 : hasWitness 354 := useWitness (by norm_num : Nat.Prime 2383) c2383 c17940 (by decide) (by decide) (by decide)
private theorem w355 : hasWitness 355 := useWitness (by norm_num : Nat.Prime 2389) c2389 c43892 (by decide) (by decide) (by decide)
private theorem w356 : hasWitness 356 := useWitness (by norm_num : Nat.Prime 2393) c2393 c20550 (by decide) (by decide) (by decide)
private theorem w357 : hasWitness 357 := useWitness (by norm_num : Nat.Prime 2399) c2399 c21800 (by decide) (by decide) (by decide)
private theorem w358 : hasWitness 358 := useWitness (by norm_num : Nat.Prime 2411) c2411 c33564 (by decide) (by decide) (by decide)
private theorem w359 : hasWitness 359 := useWitness (by norm_num : Nat.Prime 2417) c2417 c48464 (by decide) (by decide) (by decide)
private theorem w360 : hasWitness 360 := useWitness (by norm_num : Nat.Prime 2423) c2423 c20750 (by decide) (by decide) (by decide)
private theorem w361 : hasWitness 361 := useWitness (by norm_num : Nat.Prime 2437) c2437 c37202 (by decide) (by decide) (by decide)
private theorem w362 : hasWitness 362 := useWitness (by norm_num : Nat.Prime 2441) c2441 c2070 (by decide) (by decide) (by decide)
private theorem w363 : hasWitness 363 := useWitness (by norm_num : Nat.Prime 2447) c2447 c36900 (by decide) (by decide) (by decide)
private theorem w364 : hasWitness 364 := useWitness (by norm_num : Nat.Prime 2459) c2459 c17714 (by decide) (by decide) (by decide)
private theorem w365 : hasWitness 365 := useWitness (by norm_num : Nat.Prime 2467) c2467 c10502 (by decide) (by decide) (by decide)
private theorem w366 : hasWitness 366 := useWitness (by norm_num : Nat.Prime 2473) c2473 c8148 (by decide) (by decide) (by decide)
private theorem w367 : hasWitness 367 := useWitness (by norm_num : Nat.Prime 2477) c2477 c32604 (by decide) (by decide) (by decide)
private theorem w368 : hasWitness 368 := useWitness (by norm_num : Nat.Prime 2503) c2503 c27240 (by decide) (by decide) (by decide)
private theorem w369 : hasWitness 369 := useWitness (by norm_num : Nat.Prime 2521) c2521 c22112 (by decide) (by decide) (by decide)
private theorem w370 : hasWitness 370 := useWitness (by norm_num : Nat.Prime 2531) c2531 c1070 (by decide) (by decide) (by decide)
private theorem w371 : hasWitness 371 := useWitness (by norm_num : Nat.Prime 2539) c2539 c11780 (by decide) (by decide) (by decide)
private theorem w372 : hasWitness 372 := useWitness (by norm_num : Nat.Prime 2543) c2543 c31152 (by decide) (by decide) (by decide)
private theorem w373 : hasWitness 373 := useWitness (by norm_num : Nat.Prime 2549) c2549 c8312 (by decide) (by decide) (by decide)
private theorem w374 : hasWitness 374 := useWitness (by norm_num : Nat.Prime 2551) c2551 c3710 (by decide) (by decide) (by decide)
private theorem w375 : hasWitness 375 := useWitness (by norm_num : Nat.Prime 2557) c2557 c100748 (by decide) (by decide) (by decide)
private theorem w376 : hasWitness 376 := useWitness (by norm_num : Nat.Prime 2579) c2579 c33614 (by decide) (by decide) (by decide)
private theorem w377 : hasWitness 377 := useWitness (by norm_num : Nat.Prime 2591) c2591 c16448 (by decide) (by decide) (by decide)
private theorem w378 : hasWitness 378 := useWitness (by norm_num : Nat.Prime 2593) c2593 c1130 (by decide) (by decide) (by decide)
private theorem w379 : hasWitness 379 := useWitness (by norm_num : Nat.Prime 2609) c2609 c18900 (by decide) (by decide) (by decide)
private theorem w380 : hasWitness 380 := useWitness (by norm_num : Nat.Prime 2617) c2617 c26988 (by decide) (by decide) (by decide)
private theorem w381 : hasWitness 381 := useWitness (by norm_num : Nat.Prime 2621) c2621 c40824 (by decide) (by decide) (by decide)
private theorem w382 : hasWitness 382 := useWitness (by norm_num : Nat.Prime 2633) c2633 c21284 (by decide) (by decide) (by decide)
private theorem w383 : hasWitness 383 := useWitness (by norm_num : Nat.Prime 2647) c2647 c17468 (by decide) (by decide) (by decide)
private theorem w384 : hasWitness 384 := useWitness (by norm_num : Nat.Prime 2657) c2657 c41162 (by decide) (by decide) (by decide)
private theorem w385 : hasWitness 385 := useWitness (by norm_num : Nat.Prime 2659) c2659 c2138 (by decide) (by decide) (by decide)
private theorem w386 : hasWitness 386 := useWitness (by norm_num : Nat.Prime 2663) c2663 c24330 (by decide) (by decide) (by decide)
private theorem w387 : hasWitness 387 := useWitness (by norm_num : Nat.Prime 2671) c2671 c1482 (by decide) (by decide) (by decide)
private theorem w388 : hasWitness 388 := useWitness (by norm_num : Nat.Prime 2677) c2677 c1994 (by decide) (by decide) (by decide)
private theorem w389 : hasWitness 389 := useWitness (by norm_num : Nat.Prime 2683) c2683 c23228 (by decide) (by decide) (by decide)
private theorem w390 : hasWitness 390 := useWitness (by norm_num : Nat.Prime 2687) c2687 c11412 (by decide) (by decide) (by decide)
private theorem w391 : hasWitness 391 := useWitness (by norm_num : Nat.Prime 2689) c2689 c2580 (by decide) (by decide) (by decide)
private theorem w392 : hasWitness 392 := useWitness (by norm_num : Nat.Prime 2693) c2693 c28440 (by decide) (by decide) (by decide)
private theorem w393 : hasWitness 393 := useWitness (by norm_num : Nat.Prime 2699) c2699 c54288 (by decide) (by decide) (by decide)
private theorem w394 : hasWitness 394 := useWitness (by norm_num : Nat.Prime 2707) c2707 c31568 (by decide) (by decide) (by decide)
private theorem w395 : hasWitness 395 := useWitness (by norm_num : Nat.Prime 2711) c2711 c6258 (by decide) (by decide) (by decide)
private theorem w396 : hasWitness 396 := useWitness (by norm_num : Nat.Prime 2713) c2713 c9834 (by decide) (by decide) (by decide)
private theorem w397 : hasWitness 397 := useWitness (by norm_num : Nat.Prime 2719) c2719 c1110 (by decide) (by decide) (by decide)
private theorem w398 : hasWitness 398 := useWitness (by norm_num : Nat.Prime 2729) c2729 c6318 (by decide) (by decide) (by decide)
private theorem w399 : hasWitness 399 := useWitness (by norm_num : Nat.Prime 2731) c2731 c24470 (by decide) (by decide) (by decide)
private theorem w400 : hasWitness 400 := useWitness (by norm_num : Nat.Prime 2741) c2741 c32354 (by decide) (by decide) (by decide)
private theorem w401 : hasWitness 401 := useWitness (by norm_num : Nat.Prime 2749) c2749 c21012 (by decide) (by decide) (by decide)
private theorem w402 : hasWitness 402 := useWitness (by norm_num : Nat.Prime 2753) c2753 c11924 (by decide) (by decide) (by decide)
private theorem w403 : hasWitness 403 := useWitness (by norm_num : Nat.Prime 2767) c2767 c24414 (by decide) (by decide) (by decide)
private theorem w404 : hasWitness 404 := useWitness (by norm_num : Nat.Prime 2777) c2777 c7878 (by decide) (by decide) (by decide)
private theorem w405 : hasWitness 405 := useWitness (by norm_num : Nat.Prime 2789) c2789 c14732 (by decide) (by decide) (by decide)
private theorem w406 : hasWitness 406 := useWitness (by norm_num : Nat.Prime 2791) c2791 c16362 (by decide) (by decide) (by decide)
private theorem w407 : hasWitness 407 := useWitness (by norm_num : Nat.Prime 2797) c2797 c61934 (by decide) (by decide) (by decide)
private theorem w408 : hasWitness 408 := useWitness (by norm_num : Nat.Prime 2801) c2801 c16452 (by decide) (by decide) (by decide)
private theorem w409 : hasWitness 409 := useWitness (by norm_num : Nat.Prime 2803) c2803 c77238 (by decide) (by decide) (by decide)
private theorem w410 : hasWitness 410 := useWitness (by norm_num : Nat.Prime 2819) c2819 c9068 (by decide) (by decide) (by decide)
private theorem w411 : hasWitness 411 := useWitness (by norm_num : Nat.Prime 2833) c2833 c2544 (by decide) (by decide) (by decide)
private theorem w412 : hasWitness 412 := useWitness (by norm_num : Nat.Prime 2837) c2837 c31602 (by decide) (by decide) (by decide)
private theorem w413 : hasWitness 413 := useWitness (by norm_num : Nat.Prime 2843) c2843 c25454 (by decide) (by decide) (by decide)
private theorem w414 : hasWitness 414 := useWitness (by norm_num : Nat.Prime 2851) c2851 c828 (by decide) (by decide) (by decide)
private theorem w415 : hasWitness 415 := useWitness (by norm_num : Nat.Prime 2857) c2857 c60344 (by decide) (by decide) (by decide)
private theorem w416 : hasWitness 416 := useWitness (by norm_num : Nat.Prime 2861) c2861 c33470 (by decide) (by decide) (by decide)
private theorem w417 : hasWitness 417 := useWitness (by norm_num : Nat.Prime 2879) c2879 c3644 (by decide) (by decide) (by decide)
private theorem w418 : hasWitness 418 := useWitness (by norm_num : Nat.Prime 2887) c2887 c948 (by decide) (by decide) (by decide)
private theorem w419 : hasWitness 419 := useWitness (by norm_num : Nat.Prime 2897) c2897 c19088 (by decide) (by decide) (by decide)
private theorem w420 : hasWitness 420 := useWitness (by norm_num : Nat.Prime 2903) c2903 c20270 (by decide) (by decide) (by decide)
private theorem w421 : hasWitness 421 := useWitness (by norm_num : Nat.Prime 2909) c2909 c26042 (by decide) (by decide) (by decide)
private theorem w422 : hasWitness 422 := useWitness (by norm_num : Nat.Prime 2917) c2917 c17490 (by decide) (by decide) (by decide)
private theorem w423 : hasWitness 423 := useWitness (by norm_num : Nat.Prime 2927) c2927 c28028 (by decide) (by decide) (by decide)
private theorem w424 : hasWitness 424 := useWitness (by norm_num : Nat.Prime 2939) c2939 c17108 (by decide) (by decide) (by decide)
private theorem w425 : hasWitness 425 := useWitness (by norm_num : Nat.Prime 2953) c2953 c4020 (by decide) (by decide) (by decide)
private theorem w426 : hasWitness 426 := useWitness (by norm_num : Nat.Prime 2957) c2957 c35924 (by decide) (by decide) (by decide)
private theorem w427 : hasWitness 427 := useWitness (by norm_num : Nat.Prime 2963) c2963 c1598 (by decide) (by decide) (by decide)
private theorem w428 : hasWitness 428 := useWitness (by norm_num : Nat.Prime 2969) c2969 c21564 (by decide) (by decide) (by decide)
private theorem w429 : hasWitness 429 := useWitness (by norm_num : Nat.Prime 2971) c2971 c11058 (by decide) (by decide) (by decide)
private theorem w430 : hasWitness 430 := useWitness (by norm_num : Nat.Prime 2999) c2999 c45434 (by decide) (by decide) (by decide)
private theorem w431 : hasWitness 431 := useWitness (by norm_num : Nat.Prime 3001) c3001 c12504 (by decide) (by decide) (by decide)
private theorem w432 : hasWitness 432 := useWitness (by norm_num : Nat.Prime 3011) c3011 c9342 (by decide) (by decide) (by decide)
private theorem w433 : hasWitness 433 := useWitness (by norm_num : Nat.Prime 3019) c3019 c18618 (by decide) (by decide) (by decide)
private theorem w434 : hasWitness 434 := useWitness (by norm_num : Nat.Prime 3023) c3023 c36008 (by decide) (by decide) (by decide)
private theorem w435 : hasWitness 435 := useWitness (by norm_num : Nat.Prime 3037) c3037 c23670 (by decide) (by decide) (by decide)
private theorem w436 : hasWitness 436 := useWitness (by norm_num : Nat.Prime 3041) c3041 c10260 (by decide) (by decide) (by decide)
private theorem w437 : hasWitness 437 := useWitness (by norm_num : Nat.Prime 3049) c3049 c88212 (by decide) (by decide) (by decide)
private theorem w438 : hasWitness 438 := useWitness (by norm_num : Nat.Prime 3061) c3061 c16832 (by decide) (by decide) (by decide)
private theorem w439 : hasWitness 439 := useWitness (by norm_num : Nat.Prime 3067) c3067 c16650 (by decide) (by decide) (by decide)
private theorem w440 : hasWitness 440 := useWitness (by norm_num : Nat.Prime 3079) c3079 c52904 (by decide) (by decide) (by decide)
private theorem w441 : hasWitness 441 := useWitness (by norm_num : Nat.Prime 3083) c3083 c21768 (by decide) (by decide) (by decide)
private theorem w442 : hasWitness 442 := useWitness (by norm_num : Nat.Prime 3089) c3089 c68814 (by decide) (by decide) (by decide)
private theorem w443 : hasWitness 443 := useWitness (by norm_num : Nat.Prime 3109) c3109 c2768 (by decide) (by decide) (by decide)
private theorem w444 : hasWitness 444 := useWitness (by norm_num : Nat.Prime 3119) c3119 c45344 (by decide) (by decide) (by decide)
private theorem w445 : hasWitness 445 := useWitness (by norm_num : Nat.Prime 3121) c3121 c3614 (by decide) (by decide) (by decide)
private theorem w446 : hasWitness 446 := useWitness (by norm_num : Nat.Prime 3137) c3137 c21180 (by decide) (by decide) (by decide)
private theorem w447 : hasWitness 447 := useWitness (by norm_num : Nat.Prime 3163) c3163 c35870 (by decide) (by decide) (by decide)
private theorem w448 : hasWitness 448 := useWitness (by norm_num : Nat.Prime 3167) c3167 c3188 (by decide) (by decide) (by decide)
private theorem w449 : hasWitness 449 := useWitness (by norm_num : Nat.Prime 3169) c3169 c258 (by decide) (by decide) (by decide)
private theorem w450 : hasWitness 450 := useWitness (by norm_num : Nat.Prime 3181) c3181 c29474 (by decide) (by decide) (by decide)
private theorem w451 : hasWitness 451 := useWitness (by norm_num : Nat.Prime 3187) c3187 c4904 (by decide) (by decide) (by decide)
private theorem w452 : hasWitness 452 := useWitness (by norm_num : Nat.Prime 3191) c3191 c15512 (by decide) (by decide) (by decide)
private theorem w453 : hasWitness 453 := useWitness (by norm_num : Nat.Prime 3203) c3203 c71318 (by decide) (by decide) (by decide)
private theorem w454 : hasWitness 454 := useWitness (by norm_num : Nat.Prime 3209) c3209 c23030 (by decide) (by decide) (by decide)
private theorem w455 : hasWitness 455 := useWitness (by norm_num : Nat.Prime 3217) c3217 c10070 (by decide) (by decide) (by decide)
private theorem w456 : hasWitness 456 := useWitness (by norm_num : Nat.Prime 3221) c3221 c39192 (by decide) (by decide) (by decide)
private theorem w457 : hasWitness 457 := useWitness (by norm_num : Nat.Prime 3229) c3229 c52104 (by decide) (by decide) (by decide)
private theorem w458 : hasWitness 458 := useWitness (by norm_num : Nat.Prime 3251) c3251 c1602 (by decide) (by decide) (by decide)
private theorem w459 : hasWitness 459 := useWitness (by norm_num : Nat.Prime 3253) c3253 c20394 (by decide) (by decide) (by decide)
private theorem w460 : hasWitness 460 := useWitness (by norm_num : Nat.Prime 3257) c3257 c129582 (by decide) (by decide) (by decide)
private theorem w461 : hasWitness 461 := useWitness (by norm_num : Nat.Prime 3259) c3259 c145268 (by decide) (by decide) (by decide)
private theorem w462 : hasWitness 462 := useWitness (by norm_num : Nat.Prime 3271) c3271 c9420 (by decide) (by decide) (by decide)
private theorem w463 : hasWitness 463 := useWitness (by norm_num : Nat.Prime 3299) c3299 c14244 (by decide) (by decide) (by decide)
private theorem w464 : hasWitness 464 := useWitness (by norm_num : Nat.Prime 3301) c3301 c692 (by decide) (by decide) (by decide)
private theorem w465 : hasWitness 465 := useWitness (by norm_num : Nat.Prime 3307) c3307 c56822 (by decide) (by decide) (by decide)
private theorem w466 : hasWitness 466 := useWitness (by norm_num : Nat.Prime 3313) c3313 c30854 (by decide) (by decide) (by decide)
private theorem w467 : hasWitness 467 := useWitness (by norm_num : Nat.Prime 3319) c3319 c86162 (by decide) (by decide) (by decide)
private theorem w468 : hasWitness 468 := useWitness (by norm_num : Nat.Prime 3323) c3323 c25602 (by decide) (by decide) (by decide)
private theorem w469 : hasWitness 469 := useWitness (by norm_num : Nat.Prime 3329) c3329 c138518 (by decide) (by decide) (by decide)
private theorem w470 : hasWitness 470 := useWitness (by norm_num : Nat.Prime 3331) c3331 c31268 (by decide) (by decide) (by decide)
private theorem w471 : hasWitness 471 := useWitness (by norm_num : Nat.Prime 3343) c3343 c1280 (by decide) (by decide) (by decide)
private theorem w472 : hasWitness 472 := useWitness (by norm_num : Nat.Prime 3347) c3347 c12672 (by decide) (by decide) (by decide)
private theorem w473 : hasWitness 473 := useWitness (by norm_num : Nat.Prime 3359) c3359 c18914 (by decide) (by decide) (by decide)
private theorem w474 : hasWitness 474 := useWitness (by norm_num : Nat.Prime 3361) c3361 c42644 (by decide) (by decide) (by decide)
private theorem w475 : hasWitness 475 := useWitness (by norm_num : Nat.Prime 3371) c3371 c26634 (by decide) (by decide) (by decide)
private theorem w476 : hasWitness 476 := useWitness (by norm_num : Nat.Prime 3373) c3373 c39410 (by decide) (by decide) (by decide)
private theorem w477 : hasWitness 477 := useWitness (by norm_num : Nat.Prime 3389) c3389 c81084 (by decide) (by decide) (by decide)
private theorem w478 : hasWitness 478 := useWitness (by norm_num : Nat.Prime 3391) c3391 c41912 (by decide) (by decide) (by decide)
private theorem w479 : hasWitness 479 := useWitness (by norm_num : Nat.Prime 3407) c3407 c49958 (by decide) (by decide) (by decide)
private theorem w480 : hasWitness 480 := useWitness (by norm_num : Nat.Prime 3413) c3413 c114218 (by decide) (by decide) (by decide)
private theorem w481 : hasWitness 481 := useWitness (by norm_num : Nat.Prime 3433) c3433 c6984 (by decide) (by decide) (by decide)
private theorem w482 : hasWitness 482 := useWitness (by norm_num : Nat.Prime 3449) c3449 c4028 (by decide) (by decide) (by decide)
private theorem w483 : hasWitness 483 := useWitness (by norm_num : Nat.Prime 3457) c3457 c20720 (by decide) (by decide) (by decide)
private theorem w484 : hasWitness 484 := useWitness (by norm_num : Nat.Prime 3461) c3461 c63720 (by decide) (by decide) (by decide)
private theorem w485 : hasWitness 485 := useWitness (by norm_num : Nat.Prime 3463) c3463 c43992 (by decide) (by decide) (by decide)
private theorem w486 : hasWitness 486 := useWitness (by norm_num : Nat.Prime 3467) c3467 c12810 (by decide) (by decide) (by decide)
private theorem w487 : hasWitness 487 := useWitness (by norm_num : Nat.Prime 3469) c3469 c4350 (by decide) (by decide) (by decide)
private theorem w488 : hasWitness 488 := useWitness (by norm_num : Nat.Prime 3491) c3491 c37508 (by decide) (by decide) (by decide)
private theorem w489 : hasWitness 489 := useWitness (by norm_num : Nat.Prime 3499) c3499 c7370 (by decide) (by decide) (by decide)
private theorem w490 : hasWitness 490 := useWitness (by norm_num : Nat.Prime 3511) c3511 c12698 (by decide) (by decide) (by decide)
private theorem w491 : hasWitness 491 := useWitness (by norm_num : Nat.Prime 3517) c3517 c23228 (by decide) (by decide) (by decide)
private theorem w492 : hasWitness 492 := useWitness (by norm_num : Nat.Prime 3527) c3527 c7790 (by decide) (by decide) (by decide)
private theorem w493 : hasWitness 493 := useWitness (by norm_num : Nat.Prime 3529) c3529 c17240 (by decide) (by decide) (by decide)
private theorem w494 : hasWitness 494 := useWitness (by norm_num : Nat.Prime 3533) c3533 c122744 (by decide) (by decide) (by decide)
private theorem w495 : hasWitness 495 := useWitness (by norm_num : Nat.Prime 3539) c3539 c728 (by decide) (by decide) (by decide)
private theorem w496 : hasWitness 496 := useWitness (by norm_num : Nat.Prime 3541) c3541 c10614 (by decide) (by decide) (by decide)
private theorem w497 : hasWitness 497 := useWitness (by norm_num : Nat.Prime 3547) c3547 c3362 (by decide) (by decide) (by decide)
private theorem w498 : hasWitness 498 := useWitness (by norm_num : Nat.Prime 3557) c3557 c12714 (by decide) (by decide) (by decide)
private theorem w499 : hasWitness 499 := useWitness (by norm_num : Nat.Prime 3559) c3559 c19854 (by decide) (by decide) (by decide)
private theorem w500 : hasWitness 500 := useWitness (by norm_num : Nat.Prime 3571) c3571 c68210 (by decide) (by decide) (by decide)

theorem OMA.solution : OMA.R_oeis_a167790_R1.H1 := by
  intro n hn hN
  by_cases cut250 : n ≤ 250
  ·
    by_cases cut125 : n ≤ 125
    ·
      by_cases cut63 : n ≤ 63
      ·
        by_cases cut32 : n ≤ 32
        ·
          by_cases cut16 : n ≤ 16
          ·
            by_cases cut8 : n ≤ 8
            ·
              have lb : 1 ≤ n := by omega
              have ub : n ≤ 8 := by omega
              interval_cases n
              · exact w1
              · exact w2
              · exact w3
              · exact w4
              · exact w5
              · exact w6
              · exact w7
              · exact w8
            ·
              have lb : 9 ≤ n := by omega
              have ub : n ≤ 16 := by omega
              interval_cases n
              · exact w9
              · exact w10
              · exact w11
              · exact w12
              · exact w13
              · exact w14
              · exact w15
              · exact w16
          ·
            by_cases cut24 : n ≤ 24
            ·
              have lb : 17 ≤ n := by omega
              have ub : n ≤ 24 := by omega
              interval_cases n
              · exact w17
              · exact w18
              · exact w19
              · exact w20
              · exact w21
              · exact w22
              · exact w23
              · exact w24
            ·
              have lb : 25 ≤ n := by omega
              have ub : n ≤ 32 := by omega
              interval_cases n
              · exact w25
              · exact w26
              · exact w27
              · exact w28
              · exact w29
              · exact w30
              · exact w31
              · exact w32
        ·
          by_cases cut48 : n ≤ 48
          ·
            by_cases cut40 : n ≤ 40
            ·
              have lb : 33 ≤ n := by omega
              have ub : n ≤ 40 := by omega
              interval_cases n
              · exact w33
              · exact w34
              · exact w35
              · exact w36
              · exact w37
              · exact w38
              · exact w39
              · exact w40
            ·
              have lb : 41 ≤ n := by omega
              have ub : n ≤ 48 := by omega
              interval_cases n
              · exact w41
              · exact w42
              · exact w43
              · exact w44
              · exact w45
              · exact w46
              · exact w47
              · exact w48
          ·
            by_cases cut56 : n ≤ 56
            ·
              have lb : 49 ≤ n := by omega
              have ub : n ≤ 56 := by omega
              interval_cases n
              · exact w49
              · exact w50
              · exact w51
              · exact w52
              · exact w53
              · exact w54
              · exact w55
              · exact w56
            ·
              have lb : 57 ≤ n := by omega
              have ub : n ≤ 63 := by omega
              interval_cases n
              · exact w57
              · exact w58
              · exact w59
              · exact w60
              · exact w61
              · exact w62
              · exact w63
      ·
        by_cases cut94 : n ≤ 94
        ·
          by_cases cut79 : n ≤ 79
          ·
            by_cases cut71 : n ≤ 71
            ·
              have lb : 64 ≤ n := by omega
              have ub : n ≤ 71 := by omega
              interval_cases n
              · exact w64
              · exact w65
              · exact w66
              · exact w67
              · exact w68
              · exact w69
              · exact w70
              · exact w71
            ·
              have lb : 72 ≤ n := by omega
              have ub : n ≤ 79 := by omega
              interval_cases n
              · exact w72
              · exact w73
              · exact w74
              · exact w75
              · exact w76
              · exact w77
              · exact w78
              · exact w79
          ·
            by_cases cut87 : n ≤ 87
            ·
              have lb : 80 ≤ n := by omega
              have ub : n ≤ 87 := by omega
              interval_cases n
              · exact w80
              · exact w81
              · exact w82
              · exact w83
              · exact w84
              · exact w85
              · exact w86
              · exact w87
            ·
              have lb : 88 ≤ n := by omega
              have ub : n ≤ 94 := by omega
              interval_cases n
              · exact w88
              · exact w89
              · exact w90
              · exact w91
              · exact w92
              · exact w93
              · exact w94
        ·
          by_cases cut110 : n ≤ 110
          ·
            by_cases cut102 : n ≤ 102
            ·
              have lb : 95 ≤ n := by omega
              have ub : n ≤ 102 := by omega
              interval_cases n
              · exact w95
              · exact w96
              · exact w97
              · exact w98
              · exact w99
              · exact w100
              · exact w101
              · exact w102
            ·
              have lb : 103 ≤ n := by omega
              have ub : n ≤ 110 := by omega
              interval_cases n
              · exact w103
              · exact w104
              · exact w105
              · exact w106
              · exact w107
              · exact w108
              · exact w109
              · exact w110
          ·
            by_cases cut118 : n ≤ 118
            ·
              have lb : 111 ≤ n := by omega
              have ub : n ≤ 118 := by omega
              interval_cases n
              · exact w111
              · exact w112
              · exact w113
              · exact w114
              · exact w115
              · exact w116
              · exact w117
              · exact w118
            ·
              have lb : 119 ≤ n := by omega
              have ub : n ≤ 125 := by omega
              interval_cases n
              · exact w119
              · exact w120
              · exact w121
              · exact w122
              · exact w123
              · exact w124
              · exact w125
    ·
      by_cases cut188 : n ≤ 188
      ·
        by_cases cut157 : n ≤ 157
        ·
          by_cases cut141 : n ≤ 141
          ·
            by_cases cut133 : n ≤ 133
            ·
              have lb : 126 ≤ n := by omega
              have ub : n ≤ 133 := by omega
              interval_cases n
              · exact w126
              · exact w127
              · exact w128
              · exact w129
              · exact w130
              · exact w131
              · exact w132
              · exact w133
            ·
              have lb : 134 ≤ n := by omega
              have ub : n ≤ 141 := by omega
              interval_cases n
              · exact w134
              · exact w135
              · exact w136
              · exact w137
              · exact w138
              · exact w139
              · exact w140
              · exact w141
          ·
            by_cases cut149 : n ≤ 149
            ·
              have lb : 142 ≤ n := by omega
              have ub : n ≤ 149 := by omega
              interval_cases n
              · exact w142
              · exact w143
              · exact w144
              · exact w145
              · exact w146
              · exact w147
              · exact w148
              · exact w149
            ·
              have lb : 150 ≤ n := by omega
              have ub : n ≤ 157 := by omega
              interval_cases n
              · exact w150
              · exact w151
              · exact w152
              · exact w153
              · exact w154
              · exact w155
              · exact w156
              · exact w157
        ·
          by_cases cut173 : n ≤ 173
          ·
            by_cases cut165 : n ≤ 165
            ·
              have lb : 158 ≤ n := by omega
              have ub : n ≤ 165 := by omega
              interval_cases n
              · exact w158
              · exact w159
              · exact w160
              · exact w161
              · exact w162
              · exact w163
              · exact w164
              · exact w165
            ·
              have lb : 166 ≤ n := by omega
              have ub : n ≤ 173 := by omega
              interval_cases n
              · exact w166
              · exact w167
              · exact w168
              · exact w169
              · exact w170
              · exact w171
              · exact w172
              · exact w173
          ·
            by_cases cut181 : n ≤ 181
            ·
              have lb : 174 ≤ n := by omega
              have ub : n ≤ 181 := by omega
              interval_cases n
              · exact w174
              · exact w175
              · exact w176
              · exact w177
              · exact w178
              · exact w179
              · exact w180
              · exact w181
            ·
              have lb : 182 ≤ n := by omega
              have ub : n ≤ 188 := by omega
              interval_cases n
              · exact w182
              · exact w183
              · exact w184
              · exact w185
              · exact w186
              · exact w187
              · exact w188
      ·
        by_cases cut219 : n ≤ 219
        ·
          by_cases cut204 : n ≤ 204
          ·
            by_cases cut196 : n ≤ 196
            ·
              have lb : 189 ≤ n := by omega
              have ub : n ≤ 196 := by omega
              interval_cases n
              · exact w189
              · exact w190
              · exact w191
              · exact w192
              · exact w193
              · exact w194
              · exact w195
              · exact w196
            ·
              have lb : 197 ≤ n := by omega
              have ub : n ≤ 204 := by omega
              interval_cases n
              · exact w197
              · exact w198
              · exact w199
              · exact w200
              · exact w201
              · exact w202
              · exact w203
              · exact w204
          ·
            by_cases cut212 : n ≤ 212
            ·
              have lb : 205 ≤ n := by omega
              have ub : n ≤ 212 := by omega
              interval_cases n
              · exact w205
              · exact w206
              · exact w207
              · exact w208
              · exact w209
              · exact w210
              · exact w211
              · exact w212
            ·
              have lb : 213 ≤ n := by omega
              have ub : n ≤ 219 := by omega
              interval_cases n
              · exact w213
              · exact w214
              · exact w215
              · exact w216
              · exact w217
              · exact w218
              · exact w219
        ·
          by_cases cut235 : n ≤ 235
          ·
            by_cases cut227 : n ≤ 227
            ·
              have lb : 220 ≤ n := by omega
              have ub : n ≤ 227 := by omega
              interval_cases n
              · exact w220
              · exact w221
              · exact w222
              · exact w223
              · exact w224
              · exact w225
              · exact w226
              · exact w227
            ·
              have lb : 228 ≤ n := by omega
              have ub : n ≤ 235 := by omega
              interval_cases n
              · exact w228
              · exact w229
              · exact w230
              · exact w231
              · exact w232
              · exact w233
              · exact w234
              · exact w235
          ·
            by_cases cut243 : n ≤ 243
            ·
              have lb : 236 ≤ n := by omega
              have ub : n ≤ 243 := by omega
              interval_cases n
              · exact w236
              · exact w237
              · exact w238
              · exact w239
              · exact w240
              · exact w241
              · exact w242
              · exact w243
            ·
              have lb : 244 ≤ n := by omega
              have ub : n ≤ 250 := by omega
              interval_cases n
              · exact w244
              · exact w245
              · exact w246
              · exact w247
              · exact w248
              · exact w249
              · exact w250
  ·
    by_cases cut375 : n ≤ 375
    ·
      by_cases cut313 : n ≤ 313
      ·
        by_cases cut282 : n ≤ 282
        ·
          by_cases cut266 : n ≤ 266
          ·
            by_cases cut258 : n ≤ 258
            ·
              have lb : 251 ≤ n := by omega
              have ub : n ≤ 258 := by omega
              interval_cases n
              · exact w251
              · exact w252
              · exact w253
              · exact w254
              · exact w255
              · exact w256
              · exact w257
              · exact w258
            ·
              have lb : 259 ≤ n := by omega
              have ub : n ≤ 266 := by omega
              interval_cases n
              · exact w259
              · exact w260
              · exact w261
              · exact w262
              · exact w263
              · exact w264
              · exact w265
              · exact w266
          ·
            by_cases cut274 : n ≤ 274
            ·
              have lb : 267 ≤ n := by omega
              have ub : n ≤ 274 := by omega
              interval_cases n
              · exact w267
              · exact w268
              · exact w269
              · exact w270
              · exact w271
              · exact w272
              · exact w273
              · exact w274
            ·
              have lb : 275 ≤ n := by omega
              have ub : n ≤ 282 := by omega
              interval_cases n
              · exact w275
              · exact w276
              · exact w277
              · exact w278
              · exact w279
              · exact w280
              · exact w281
              · exact w282
        ·
          by_cases cut298 : n ≤ 298
          ·
            by_cases cut290 : n ≤ 290
            ·
              have lb : 283 ≤ n := by omega
              have ub : n ≤ 290 := by omega
              interval_cases n
              · exact w283
              · exact w284
              · exact w285
              · exact w286
              · exact w287
              · exact w288
              · exact w289
              · exact w290
            ·
              have lb : 291 ≤ n := by omega
              have ub : n ≤ 298 := by omega
              interval_cases n
              · exact w291
              · exact w292
              · exact w293
              · exact w294
              · exact w295
              · exact w296
              · exact w297
              · exact w298
          ·
            by_cases cut306 : n ≤ 306
            ·
              have lb : 299 ≤ n := by omega
              have ub : n ≤ 306 := by omega
              interval_cases n
              · exact w299
              · exact w300
              · exact w301
              · exact w302
              · exact w303
              · exact w304
              · exact w305
              · exact w306
            ·
              have lb : 307 ≤ n := by omega
              have ub : n ≤ 313 := by omega
              interval_cases n
              · exact w307
              · exact w308
              · exact w309
              · exact w310
              · exact w311
              · exact w312
              · exact w313
      ·
        by_cases cut344 : n ≤ 344
        ·
          by_cases cut329 : n ≤ 329
          ·
            by_cases cut321 : n ≤ 321
            ·
              have lb : 314 ≤ n := by omega
              have ub : n ≤ 321 := by omega
              interval_cases n
              · exact w314
              · exact w315
              · exact w316
              · exact w317
              · exact w318
              · exact w319
              · exact w320
              · exact w321
            ·
              have lb : 322 ≤ n := by omega
              have ub : n ≤ 329 := by omega
              interval_cases n
              · exact w322
              · exact w323
              · exact w324
              · exact w325
              · exact w326
              · exact w327
              · exact w328
              · exact w329
          ·
            by_cases cut337 : n ≤ 337
            ·
              have lb : 330 ≤ n := by omega
              have ub : n ≤ 337 := by omega
              interval_cases n
              · exact w330
              · exact w331
              · exact w332
              · exact w333
              · exact w334
              · exact w335
              · exact w336
              · exact w337
            ·
              have lb : 338 ≤ n := by omega
              have ub : n ≤ 344 := by omega
              interval_cases n
              · exact w338
              · exact w339
              · exact w340
              · exact w341
              · exact w342
              · exact w343
              · exact w344
        ·
          by_cases cut360 : n ≤ 360
          ·
            by_cases cut352 : n ≤ 352
            ·
              have lb : 345 ≤ n := by omega
              have ub : n ≤ 352 := by omega
              interval_cases n
              · exact w345
              · exact w346
              · exact w347
              · exact w348
              · exact w349
              · exact w350
              · exact w351
              · exact w352
            ·
              have lb : 353 ≤ n := by omega
              have ub : n ≤ 360 := by omega
              interval_cases n
              · exact w353
              · exact w354
              · exact w355
              · exact w356
              · exact w357
              · exact w358
              · exact w359
              · exact w360
          ·
            by_cases cut368 : n ≤ 368
            ·
              have lb : 361 ≤ n := by omega
              have ub : n ≤ 368 := by omega
              interval_cases n
              · exact w361
              · exact w362
              · exact w363
              · exact w364
              · exact w365
              · exact w366
              · exact w367
              · exact w368
            ·
              have lb : 369 ≤ n := by omega
              have ub : n ≤ 375 := by omega
              interval_cases n
              · exact w369
              · exact w370
              · exact w371
              · exact w372
              · exact w373
              · exact w374
              · exact w375
    ·
      by_cases cut438 : n ≤ 438
      ·
        by_cases cut407 : n ≤ 407
        ·
          by_cases cut391 : n ≤ 391
          ·
            by_cases cut383 : n ≤ 383
            ·
              have lb : 376 ≤ n := by omega
              have ub : n ≤ 383 := by omega
              interval_cases n
              · exact w376
              · exact w377
              · exact w378
              · exact w379
              · exact w380
              · exact w381
              · exact w382
              · exact w383
            ·
              have lb : 384 ≤ n := by omega
              have ub : n ≤ 391 := by omega
              interval_cases n
              · exact w384
              · exact w385
              · exact w386
              · exact w387
              · exact w388
              · exact w389
              · exact w390
              · exact w391
          ·
            by_cases cut399 : n ≤ 399
            ·
              have lb : 392 ≤ n := by omega
              have ub : n ≤ 399 := by omega
              interval_cases n
              · exact w392
              · exact w393
              · exact w394
              · exact w395
              · exact w396
              · exact w397
              · exact w398
              · exact w399
            ·
              have lb : 400 ≤ n := by omega
              have ub : n ≤ 407 := by omega
              interval_cases n
              · exact w400
              · exact w401
              · exact w402
              · exact w403
              · exact w404
              · exact w405
              · exact w406
              · exact w407
        ·
          by_cases cut423 : n ≤ 423
          ·
            by_cases cut415 : n ≤ 415
            ·
              have lb : 408 ≤ n := by omega
              have ub : n ≤ 415 := by omega
              interval_cases n
              · exact w408
              · exact w409
              · exact w410
              · exact w411
              · exact w412
              · exact w413
              · exact w414
              · exact w415
            ·
              have lb : 416 ≤ n := by omega
              have ub : n ≤ 423 := by omega
              interval_cases n
              · exact w416
              · exact w417
              · exact w418
              · exact w419
              · exact w420
              · exact w421
              · exact w422
              · exact w423
          ·
            by_cases cut431 : n ≤ 431
            ·
              have lb : 424 ≤ n := by omega
              have ub : n ≤ 431 := by omega
              interval_cases n
              · exact w424
              · exact w425
              · exact w426
              · exact w427
              · exact w428
              · exact w429
              · exact w430
              · exact w431
            ·
              have lb : 432 ≤ n := by omega
              have ub : n ≤ 438 := by omega
              interval_cases n
              · exact w432
              · exact w433
              · exact w434
              · exact w435
              · exact w436
              · exact w437
              · exact w438
      ·
        by_cases cut469 : n ≤ 469
        ·
          by_cases cut454 : n ≤ 454
          ·
            by_cases cut446 : n ≤ 446
            ·
              have lb : 439 ≤ n := by omega
              have ub : n ≤ 446 := by omega
              interval_cases n
              · exact w439
              · exact w440
              · exact w441
              · exact w442
              · exact w443
              · exact w444
              · exact w445
              · exact w446
            ·
              have lb : 447 ≤ n := by omega
              have ub : n ≤ 454 := by omega
              interval_cases n
              · exact w447
              · exact w448
              · exact w449
              · exact w450
              · exact w451
              · exact w452
              · exact w453
              · exact w454
          ·
            by_cases cut462 : n ≤ 462
            ·
              have lb : 455 ≤ n := by omega
              have ub : n ≤ 462 := by omega
              interval_cases n
              · exact w455
              · exact w456
              · exact w457
              · exact w458
              · exact w459
              · exact w460
              · exact w461
              · exact w462
            ·
              have lb : 463 ≤ n := by omega
              have ub : n ≤ 469 := by omega
              interval_cases n
              · exact w463
              · exact w464
              · exact w465
              · exact w466
              · exact w467
              · exact w468
              · exact w469
        ·
          by_cases cut485 : n ≤ 485
          ·
            by_cases cut477 : n ≤ 477
            ·
              have lb : 470 ≤ n := by omega
              have ub : n ≤ 477 := by omega
              interval_cases n
              · exact w470
              · exact w471
              · exact w472
              · exact w473
              · exact w474
              · exact w475
              · exact w476
              · exact w477
            ·
              have lb : 478 ≤ n := by omega
              have ub : n ≤ 485 := by omega
              interval_cases n
              · exact w478
              · exact w479
              · exact w480
              · exact w481
              · exact w482
              · exact w483
              · exact w484
              · exact w485
          ·
            by_cases cut493 : n ≤ 493
            ·
              have lb : 486 ≤ n := by omega
              have ub : n ≤ 493 := by omega
              interval_cases n
              · exact w486
              · exact w487
              · exact w488
              · exact w489
              · exact w490
              · exact w491
              · exact w492
              · exact w493
            ·
              have lb : 494 ≤ n := by omega
              have ub : n ≤ 500 := by omega
              interval_cases n
              · exact w494
              · exact w495
              · exact w496
              · exact w497
              · exact w498
              · exact w499
              · exact w500
