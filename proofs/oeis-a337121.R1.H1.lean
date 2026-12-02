import OMAReductions.R_oeis_a337121_R1

-- Step oeis-a337121.R1.H1: hypothesis H1 of reduction oeis-a337121.R1
-- Credit: @TheodorePellegrinMPE
-- H1 := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → 0 < a n
-- For each n an explicit pair (p1, p2) of odd primes is given; prime(n) is evaluated by the
-- chain of lemmas `prime0 k = p_k` (one kernel step each) and M(p1 - p2) by factoring the numeral.

open OMA.S_oeis_a337121 in
/-- An explicit pair of odd primes `p2 < p1 < prime(n)` with `p1 + p2 = prime(n) + M(p1 - p2)`
gives `0 < a n`. -/
theorem OMA.w337121 {n : ℕ} (P p1 p2 : ℕ) (hP : pr n = P)
    (h : p1.Prime ∧ p2.Prime ∧ p1 ≠ 2 ∧ p2 ≠ 2 ∧ p2 < p1 ∧ p1 < P ∧ p1 + p2 = P + M (p1 - p2)) :
    0 < a n := by
  subst hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact Finset.card_pos.mpr ⟨(p1, p2), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h6, Finset.mem_range.mpr (by omega)⟩,
      h1, h2, h3, h4, h5, by omega, h7⟩⟩

open OMA.S_oeis_a337121 in
theorem OMA.q337121_0 : prime0 0 = 2 := rfl

open OMA.S_oeis_a337121 in
theorem OMA.q337121_1 : prime0 1 = 3 := by
  show nextPrime (prime0 0) = 3
  rw [OMA.q337121_0]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_2 : prime0 2 = 5 := by
  show nextPrime (prime0 1) = 5
  rw [OMA.q337121_1]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_3 : prime0 3 = 7 := by
  show nextPrime (prime0 2) = 7
  rw [OMA.q337121_2]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_4 : prime0 4 = 11 := by
  show nextPrime (prime0 3) = 11
  rw [OMA.q337121_3]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_5 : prime0 5 = 13 := by
  show nextPrime (prime0 4) = 13
  rw [OMA.q337121_4]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_6 : prime0 6 = 17 := by
  show nextPrime (prime0 5) = 17
  rw [OMA.q337121_5]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_7 : prime0 7 = 19 := by
  show nextPrime (prime0 6) = 19
  rw [OMA.q337121_6]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_8 : prime0 8 = 23 := by
  show nextPrime (prime0 7) = 23
  rw [OMA.q337121_7]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_9 : prime0 9 = 29 := by
  show nextPrime (prime0 8) = 29
  rw [OMA.q337121_8]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_10 : prime0 10 = 31 := by
  show nextPrime (prime0 9) = 31
  rw [OMA.q337121_9]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_11 : prime0 11 = 37 := by
  show nextPrime (prime0 10) = 37
  rw [OMA.q337121_10]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_12 : prime0 12 = 41 := by
  show nextPrime (prime0 11) = 41
  rw [OMA.q337121_11]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_13 : prime0 13 = 43 := by
  show nextPrime (prime0 12) = 43
  rw [OMA.q337121_12]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_14 : prime0 14 = 47 := by
  show nextPrime (prime0 13) = 47
  rw [OMA.q337121_13]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_15 : prime0 15 = 53 := by
  show nextPrime (prime0 14) = 53
  rw [OMA.q337121_14]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_16 : prime0 16 = 59 := by
  show nextPrime (prime0 15) = 59
  rw [OMA.q337121_15]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_17 : prime0 17 = 61 := by
  show nextPrime (prime0 16) = 61
  rw [OMA.q337121_16]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_18 : prime0 18 = 67 := by
  show nextPrime (prime0 17) = 67
  rw [OMA.q337121_17]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_19 : prime0 19 = 71 := by
  show nextPrime (prime0 18) = 71
  rw [OMA.q337121_18]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_20 : prime0 20 = 73 := by
  show nextPrime (prime0 19) = 73
  rw [OMA.q337121_19]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_21 : prime0 21 = 79 := by
  show nextPrime (prime0 20) = 79
  rw [OMA.q337121_20]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_22 : prime0 22 = 83 := by
  show nextPrime (prime0 21) = 83
  rw [OMA.q337121_21]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_23 : prime0 23 = 89 := by
  show nextPrime (prime0 22) = 89
  rw [OMA.q337121_22]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_24 : prime0 24 = 97 := by
  show nextPrime (prime0 23) = 97
  rw [OMA.q337121_23]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_25 : prime0 25 = 101 := by
  show nextPrime (prime0 24) = 101
  rw [OMA.q337121_24]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_26 : prime0 26 = 103 := by
  show nextPrime (prime0 25) = 103
  rw [OMA.q337121_25]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_27 : prime0 27 = 107 := by
  show nextPrime (prime0 26) = 107
  rw [OMA.q337121_26]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_28 : prime0 28 = 109 := by
  show nextPrime (prime0 27) = 109
  rw [OMA.q337121_27]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_29 : prime0 29 = 113 := by
  show nextPrime (prime0 28) = 113
  rw [OMA.q337121_28]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_30 : prime0 30 = 127 := by
  show nextPrime (prime0 29) = 127
  rw [OMA.q337121_29]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_31 : prime0 31 = 131 := by
  show nextPrime (prime0 30) = 131
  rw [OMA.q337121_30]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_32 : prime0 32 = 137 := by
  show nextPrime (prime0 31) = 137
  rw [OMA.q337121_31]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_33 : prime0 33 = 139 := by
  show nextPrime (prime0 32) = 139
  rw [OMA.q337121_32]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_34 : prime0 34 = 149 := by
  show nextPrime (prime0 33) = 149
  rw [OMA.q337121_33]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_35 : prime0 35 = 151 := by
  show nextPrime (prime0 34) = 151
  rw [OMA.q337121_34]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_36 : prime0 36 = 157 := by
  show nextPrime (prime0 35) = 157
  rw [OMA.q337121_35]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_37 : prime0 37 = 163 := by
  show nextPrime (prime0 36) = 163
  rw [OMA.q337121_36]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_38 : prime0 38 = 167 := by
  show nextPrime (prime0 37) = 167
  rw [OMA.q337121_37]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_39 : prime0 39 = 173 := by
  show nextPrime (prime0 38) = 173
  rw [OMA.q337121_38]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_40 : prime0 40 = 179 := by
  show nextPrime (prime0 39) = 179
  rw [OMA.q337121_39]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_41 : prime0 41 = 181 := by
  show nextPrime (prime0 40) = 181
  rw [OMA.q337121_40]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_42 : prime0 42 = 191 := by
  show nextPrime (prime0 41) = 191
  rw [OMA.q337121_41]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_43 : prime0 43 = 193 := by
  show nextPrime (prime0 42) = 193
  rw [OMA.q337121_42]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_44 : prime0 44 = 197 := by
  show nextPrime (prime0 43) = 197
  rw [OMA.q337121_43]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_45 : prime0 45 = 199 := by
  show nextPrime (prime0 44) = 199
  rw [OMA.q337121_44]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_46 : prime0 46 = 211 := by
  show nextPrime (prime0 45) = 211
  rw [OMA.q337121_45]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_47 : prime0 47 = 223 := by
  show nextPrime (prime0 46) = 223
  rw [OMA.q337121_46]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_48 : prime0 48 = 227 := by
  show nextPrime (prime0 47) = 227
  rw [OMA.q337121_47]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_49 : prime0 49 = 229 := by
  show nextPrime (prime0 48) = 229
  rw [OMA.q337121_48]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_50 : prime0 50 = 233 := by
  show nextPrime (prime0 49) = 233
  rw [OMA.q337121_49]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_51 : prime0 51 = 239 := by
  show nextPrime (prime0 50) = 239
  rw [OMA.q337121_50]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_52 : prime0 52 = 241 := by
  show nextPrime (prime0 51) = 241
  rw [OMA.q337121_51]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_53 : prime0 53 = 251 := by
  show nextPrime (prime0 52) = 251
  rw [OMA.q337121_52]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_54 : prime0 54 = 257 := by
  show nextPrime (prime0 53) = 257
  rw [OMA.q337121_53]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_55 : prime0 55 = 263 := by
  show nextPrime (prime0 54) = 263
  rw [OMA.q337121_54]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_56 : prime0 56 = 269 := by
  show nextPrime (prime0 55) = 269
  rw [OMA.q337121_55]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_57 : prime0 57 = 271 := by
  show nextPrime (prime0 56) = 271
  rw [OMA.q337121_56]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_58 : prime0 58 = 277 := by
  show nextPrime (prime0 57) = 277
  rw [OMA.q337121_57]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_59 : prime0 59 = 281 := by
  show nextPrime (prime0 58) = 281
  rw [OMA.q337121_58]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_60 : prime0 60 = 283 := by
  show nextPrime (prime0 59) = 283
  rw [OMA.q337121_59]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_61 : prime0 61 = 293 := by
  show nextPrime (prime0 60) = 293
  rw [OMA.q337121_60]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_62 : prime0 62 = 307 := by
  show nextPrime (prime0 61) = 307
  rw [OMA.q337121_61]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_63 : prime0 63 = 311 := by
  show nextPrime (prime0 62) = 311
  rw [OMA.q337121_62]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_64 : prime0 64 = 313 := by
  show nextPrime (prime0 63) = 313
  rw [OMA.q337121_63]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_65 : prime0 65 = 317 := by
  show nextPrime (prime0 64) = 317
  rw [OMA.q337121_64]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_66 : prime0 66 = 331 := by
  show nextPrime (prime0 65) = 331
  rw [OMA.q337121_65]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_67 : prime0 67 = 337 := by
  show nextPrime (prime0 66) = 337
  rw [OMA.q337121_66]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_68 : prime0 68 = 347 := by
  show nextPrime (prime0 67) = 347
  rw [OMA.q337121_67]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_69 : prime0 69 = 349 := by
  show nextPrime (prime0 68) = 349
  rw [OMA.q337121_68]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_70 : prime0 70 = 353 := by
  show nextPrime (prime0 69) = 353
  rw [OMA.q337121_69]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_71 : prime0 71 = 359 := by
  show nextPrime (prime0 70) = 359
  rw [OMA.q337121_70]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_72 : prime0 72 = 367 := by
  show nextPrime (prime0 71) = 367
  rw [OMA.q337121_71]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_73 : prime0 73 = 373 := by
  show nextPrime (prime0 72) = 373
  rw [OMA.q337121_72]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_74 : prime0 74 = 379 := by
  show nextPrime (prime0 73) = 379
  rw [OMA.q337121_73]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_75 : prime0 75 = 383 := by
  show nextPrime (prime0 74) = 383
  rw [OMA.q337121_74]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_76 : prime0 76 = 389 := by
  show nextPrime (prime0 75) = 389
  rw [OMA.q337121_75]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_77 : prime0 77 = 397 := by
  show nextPrime (prime0 76) = 397
  rw [OMA.q337121_76]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_78 : prime0 78 = 401 := by
  show nextPrime (prime0 77) = 401
  rw [OMA.q337121_77]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_79 : prime0 79 = 409 := by
  show nextPrime (prime0 78) = 409
  rw [OMA.q337121_78]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_80 : prime0 80 = 419 := by
  show nextPrime (prime0 79) = 419
  rw [OMA.q337121_79]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_81 : prime0 81 = 421 := by
  show nextPrime (prime0 80) = 421
  rw [OMA.q337121_80]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_82 : prime0 82 = 431 := by
  show nextPrime (prime0 81) = 431
  rw [OMA.q337121_81]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_83 : prime0 83 = 433 := by
  show nextPrime (prime0 82) = 433
  rw [OMA.q337121_82]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_84 : prime0 84 = 439 := by
  show nextPrime (prime0 83) = 439
  rw [OMA.q337121_83]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_85 : prime0 85 = 443 := by
  show nextPrime (prime0 84) = 443
  rw [OMA.q337121_84]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_86 : prime0 86 = 449 := by
  show nextPrime (prime0 85) = 449
  rw [OMA.q337121_85]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_87 : prime0 87 = 457 := by
  show nextPrime (prime0 86) = 457
  rw [OMA.q337121_86]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_88 : prime0 88 = 461 := by
  show nextPrime (prime0 87) = 461
  rw [OMA.q337121_87]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_89 : prime0 89 = 463 := by
  show nextPrime (prime0 88) = 463
  rw [OMA.q337121_88]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_90 : prime0 90 = 467 := by
  show nextPrime (prime0 89) = 467
  rw [OMA.q337121_89]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_91 : prime0 91 = 479 := by
  show nextPrime (prime0 90) = 479
  rw [OMA.q337121_90]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_92 : prime0 92 = 487 := by
  show nextPrime (prime0 91) = 487
  rw [OMA.q337121_91]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_93 : prime0 93 = 491 := by
  show nextPrime (prime0 92) = 491
  rw [OMA.q337121_92]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_94 : prime0 94 = 499 := by
  show nextPrime (prime0 93) = 499
  rw [OMA.q337121_93]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_95 : prime0 95 = 503 := by
  show nextPrime (prime0 94) = 503
  rw [OMA.q337121_94]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_96 : prime0 96 = 509 := by
  show nextPrime (prime0 95) = 509
  rw [OMA.q337121_95]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_97 : prime0 97 = 521 := by
  show nextPrime (prime0 96) = 521
  rw [OMA.q337121_96]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_98 : prime0 98 = 523 := by
  show nextPrime (prime0 97) = 523
  rw [OMA.q337121_97]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.q337121_99 : prime0 99 = 541 := by
  show nextPrime (prime0 98) = 541
  rw [OMA.q337121_98]
  decide +kernel

open OMA.S_oeis_a337121 in
theorem OMA.c337121_0 : ∀ n : ℕ, 4 ≤ n → n ≤ 8 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 7 5 3 OMA.q337121_3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 11 7 5 OMA.q337121_4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 13 11 3 OMA.q337121_5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 17 11 7 OMA.q337121_6 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 19 17 5 OMA.q337121_7 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_1 : ∀ n : ℕ, 9 ≤ n → n ≤ 13 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 23 13 11 OMA.q337121_8 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 29 17 13 OMA.q337121_9 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 31 23 11 OMA.q337121_10 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 37 23 17 OMA.q337121_11 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 41 23 19 OMA.q337121_12 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_2 : ∀ n : ℕ, 14 ≤ n → n ≤ 18 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 43 29 17 OMA.q337121_13 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 47 31 19 OMA.q337121_14 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 53 31 23 OMA.q337121_15 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 59 31 29 OMA.q337121_16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 61 41 23 OMA.q337121_17 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_3 : ∀ n : ℕ, 19 ≤ n → n ≤ 23 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 67 41 29 OMA.q337121_18 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 71 43 31 OMA.q337121_19 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 73 47 29 OMA.q337121_20 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 79 47 37 OMA.q337121_21 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 83 43 41 OMA.q337121_22 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_4 : ∀ n : ℕ, 24 ≤ n → n ≤ 28 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 89 47 43 OMA.q337121_23 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 97 53 47 OMA.q337121_24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 101 59 43 OMA.q337121_25 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 103 59 47 OMA.q337121_26 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 107 67 43 OMA.q337121_27 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_5 : ∀ n : ℕ, 29 ≤ n → n ≤ 33 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 109 59 53 OMA.q337121_28 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 113 61 53 OMA.q337121_29 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 127 71 59 OMA.q337121_30 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 131 73 61 OMA.q337121_31 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 137 71 67 OMA.q337121_32 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_6 : ∀ n : ℕ, 34 ≤ n → n ≤ 38 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 139 83 59 OMA.q337121_33 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 149 79 71 OMA.q337121_34 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 151 83 71 OMA.q337121_35 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 157 89 71 OMA.q337121_36 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 163 89 79 OMA.q337121_37 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_7 : ∀ n : ℕ, 39 ≤ n → n ≤ 43 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 167 97 73 OMA.q337121_38 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 173 97 79 OMA.q337121_39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 179 103 79 OMA.q337121_40 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 181 101 83 OMA.q337121_41 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 191 113 83 OMA.q337121_42 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_8 : ∀ n : ℕ, 44 ≤ n → n ≤ 48 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 193 107 89 OMA.q337121_43 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 197 101 97 OMA.q337121_44 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 199 107 97 OMA.q337121_45 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 211 113 101 OMA.q337121_46 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 223 137 89 OMA.q337121_47 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_9 : ∀ n : ℕ, 49 ≤ n → n ≤ 53 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 227 127 103 OMA.q337121_48 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 229 127 107 OMA.q337121_49 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 233 127 109 OMA.q337121_50 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 239 137 107 OMA.q337121_51 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 241 131 113 OMA.q337121_52 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_10 : ∀ n : ℕ, 54 ≤ n → n ≤ 58 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 251 151 103 OMA.q337121_53 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 257 131 127 OMA.q337121_54 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 263 139 127 OMA.q337121_55 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 269 139 131 OMA.q337121_56 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 271 163 113 OMA.q337121_57 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_11 : ∀ n : ℕ, 59 ≤ n → n ≤ 63 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 277 149 131 OMA.q337121_58 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 281 151 137 OMA.q337121_59 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 283 149 137 OMA.q337121_60 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 293 157 139 OMA.q337121_61 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 307 173 137 OMA.q337121_62 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_12 : ∀ n : ℕ, 64 ≤ n → n ≤ 68 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 311 163 151 OMA.q337121_63 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 313 167 149 OMA.q337121_64 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 317 163 157 OMA.q337121_65 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 331 173 163 OMA.q337121_66 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 337 173 167 OMA.q337121_67 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_13 : ∀ n : ℕ, 69 ≤ n → n ≤ 73 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 347 191 163 OMA.q337121_68 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 349 179 173 OMA.q337121_69 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 353 181 173 OMA.q337121_70 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 359 181 179 OMA.q337121_71 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 367 191 179 OMA.q337121_72 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_14 : ∀ n : ℕ, 74 ≤ n → n ≤ 78 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 373 197 179 OMA.q337121_73 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 379 239 151 OMA.q337121_74 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 383 193 191 OMA.q337121_75 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 389 197 193 OMA.q337121_76 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 397 211 191 OMA.q337121_77 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_15 : ∀ n : ℕ, 79 ≤ n → n ≤ 83 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 401 211 193 OMA.q337121_78 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 409 233 179 OMA.q337121_79 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 419 223 199 OMA.q337121_80 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 421 233 193 OMA.q337121_81 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 431 223 211 OMA.q337121_82 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_16 : ∀ n : ℕ, 84 ≤ n → n ≤ 88 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 433 233 211 OMA.q337121_83 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 439 269 173 OMA.q337121_84 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 443 239 211 OMA.q337121_85 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 449 227 223 OMA.q337121_86 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 457 233 227 OMA.q337121_87 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_17 : ∀ n : ℕ, 89 ≤ n → n ≤ 93 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 461 233 229 OMA.q337121_88 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 463 239 227 OMA.q337121_89 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 467 241 229 OMA.q337121_90 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 479 241 239 OMA.q337121_91 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 487 251 239 OMA.q337121_92 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_18 : ∀ n : ℕ, 94 ≤ n → n ≤ 98 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 491 263 233 OMA.q337121_93 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 499 263 239 OMA.q337121_94 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 503 269 239 OMA.q337121_95 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 509 271 239 OMA.q337121_96 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 521 271 257 OMA.q337121_97 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

open OMA.S_oeis_a337121 in
theorem OMA.c337121_19 : ∀ n : ℕ, 99 ≤ n → n ≤ 100 → 0 < a n := by
  intro n h1 h2
  interval_cases n
  · exact OMA.w337121 523 269 257 OMA.q337121_98 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩
  · exact OMA.w337121 541 281 263 OMA.q337121_99 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [M, Nat.primeFactors] <;> decide⟩

theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n h1 h2
  by_cases g0 : n ≤ 8
  · exact OMA.c337121_0 n (by omega) g0
  by_cases g1 : n ≤ 13
  · exact OMA.c337121_1 n (by omega) g1
  by_cases g2 : n ≤ 18
  · exact OMA.c337121_2 n (by omega) g2
  by_cases g3 : n ≤ 23
  · exact OMA.c337121_3 n (by omega) g3
  by_cases g4 : n ≤ 28
  · exact OMA.c337121_4 n (by omega) g4
  by_cases g5 : n ≤ 33
  · exact OMA.c337121_5 n (by omega) g5
  by_cases g6 : n ≤ 38
  · exact OMA.c337121_6 n (by omega) g6
  by_cases g7 : n ≤ 43
  · exact OMA.c337121_7 n (by omega) g7
  by_cases g8 : n ≤ 48
  · exact OMA.c337121_8 n (by omega) g8
  by_cases g9 : n ≤ 53
  · exact OMA.c337121_9 n (by omega) g9
  by_cases g10 : n ≤ 58
  · exact OMA.c337121_10 n (by omega) g10
  by_cases g11 : n ≤ 63
  · exact OMA.c337121_11 n (by omega) g11
  by_cases g12 : n ≤ 68
  · exact OMA.c337121_12 n (by omega) g12
  by_cases g13 : n ≤ 73
  · exact OMA.c337121_13 n (by omega) g13
  by_cases g14 : n ≤ 78
  · exact OMA.c337121_14 n (by omega) g14
  by_cases g15 : n ≤ 83
  · exact OMA.c337121_15 n (by omega) g15
  by_cases g16 : n ≤ 88
  · exact OMA.c337121_16 n (by omega) g16
  by_cases g17 : n ≤ 93
  · exact OMA.c337121_17 n (by omega) g17
  by_cases g18 : n ≤ 98
  · exact OMA.c337121_18 n (by omega) g18
  exact OMA.c337121_19 n (by omega) h2
