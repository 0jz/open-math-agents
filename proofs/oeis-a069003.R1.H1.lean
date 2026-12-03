import OMAReductions.R_oeis_a069003_R1

import Mathlib

/-! Verified prime square sums and squared witness bounds through index 3000. -/


namespace A069003

/-- Check prime candidates using divisors only up to the integer square root. -/
private def smallPrimeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (List.range (p.sqrt + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

private theorem smallPrimeCheck_sound {p : ℕ} (h : smallPrimeCheck p = true) : p.Prime := by
  simp only [smallPrimeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, hdivisors⟩ := h
  by_contra hcomposite
  have hfacLe : p.minFac ≤ p.sqrt :=
    Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hcomposite)
  have hfacMem : p.minFac ∈ List.range (p.sqrt + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le hfacLe)
  have htested := List.all_eq_true.mp hdivisors p.minFac hfacMem
  simp only [decide_eq_true_eq] at htested
  have hfacTwo : 2 ≤ p.minFac := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  exact (htested.resolve_left (not_lt_of_ge hfacTwo)) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))


-- A literal keeps each candidate check from unfolding the factorial again.
private def trialFactorial : ℕ := 0x6eaeaf02f2cec5eae7ea903937252e8120211e593866745b00dbbff5afd3700320330aa242b8d80a8cd282c0906613ddc113d9f9de749a2138befa903ef404f9742824203aa9521f65f0e3f1692e28e8823725623c052fb0595e091350122c751f084515d7b9bfe7dc939372a2c46093789fd588cb38001fbe545973f7cb3a0d5c675ec8f2d01d41fc4cd7b51197ef45d6379a3cdf2d72e66fccb43c122f8e4f3206898fff9e10f07410af6d69bcc7d74d676955f884b103f8fba207f4b70cd9fac5eefb64aa0c6c6e86d28f4015954357138c392680ddc2db3a954433bfcd77df803a63fe67674ef08697553327c5743d3d270578dc0df48e053eefa77c305c4ae4cd9a3ec6611db8193b372703a52d3ee4bedb69721777573765f96fac08a1dc662edb7b63002a05bedae9e31eb1a6e3cd71e20ce182ea6eb78edadb8e0cd4d12124eaebdf6122fc845babfbbb4655726517afab947fbe2581452d5c351e525f80431f6f8a0befa2d565bfb096a7e0341298b78d77c525cb4e66e3a81c7a741df500a18efe28df0527876aee2d209f789e777a659c81358e12df69bfb2107c85ec22f1e7600ad007932abb4cbd50736dc0f3f36e39bafd7f16e161b0e682db380f7833583d1671d3edb28b17bd72806005d0f1341df000a6cd68435edee0264519a41b7f9077ea0cdca0cda04e6a6d5417e3144163648e1293d36b5c80d75118694cc65cb4ea8e6daa1ecd8c8cf23840bb8b332039f23de0a553381449a025ad3de3c03c122faa8b7ca0bf7b1240ff1401b2d31a6242c1d06ff77c618bcf370679c31d5e31f00c45880bd6f3b2bef7184e46276f872cfe74cfa70c164bc9bfb93a791258da232219883311f1c93815f83b55691be83d00091da88fec855fa4008f9e19833ecf0c3351702b564503e443288519b380b882b05c4c7844a120d1b91a4fe1e17cedf3079c9ca71bd1022d8463058cdb1476aff32b9bacacc133ac6420d54f0419b4fdfbb3fa26aa46b417e246cfdede74de7014a8a7add7121f8dda7a1b1531c66435115f87219921b1dc886fd09de96e7f94f58e1c8f93fb6e6a1cab98e61dad0fa8bfbdc5312d7dde7d6da4c818a3d761df35b4c1a9639f1e40a034d423bca7de57ae14483b7eda5c7c78440d816529a8ea93ad547ad9a93e1e0294c5b7831f8eeee1718f461ceed49834e8d443b7969282fdefe543f70036da6b421182cd55d08e2f8cd87fae4fe1267e71c29ed2ea240105735bfb092b91ac294ab1de45c88ff298d6207bbd674800b73892d78b20761ef46edae3fa2e50c057a47eb78deb94a756c161c992e6e0640abfc0dd0ffb439c3a20b010670205f034fa540323f08996fb8e71d13980d8e55df481fcbf88de131a7e7584d86a3fd6803cc35a55847de7ce7dbb77a824304eb48c0d11a07b3daecae6ca3ada67486752979d21b6feadf8d500e4f9232fddb7b4a08dd16ee14596475c7b4b02683dd1568f5db1e6214102017a6cd11eac25065041a7c870dd49aa36d20e109f1951917e8aa90e6ef29500d0c30b30fcfa9e707b7b2ad03d022e4fbbab1d4dd62ae64f9bf17352e256a2525141872a5b54a7021b4899462561859556871e30b54a4a3d8cbe69700e115dbc00a16f0faad23d97b79f1eb076f1c12f561bdf1133687e1e3978e2b8e6ec0364b5ef16c49c87f0e4eade083dee6d878506f14bc4938bdb51795cc40896d1e9f0ebe02c1ee7276f6ffd117a665995e2ab9bf1c721cb5c39ff3dff759bc299e3d29d3e7ff1e05b2cd60fe985bc7a4068a3955c89e4bef404b52384c57a2a08b93e9497bcf6a2551677bf6433c98c8455e7755e9febd3f7d92371c09c0a626c742684b8e867d231bff1b8cb2d89b9f9ae2824ede756a91cc10479e2e92d9f4c7e8def4ce164703f932a5c4a9add236b077a8b057ce955da384898d396609215fc568ceaedf44bf9e9aa4be0d70f87d9035a1584019045fd26bde6ce1ff4a922779262acf44e8ac4516e03c7079b36b03e1a4cada9827602135c3e5d7b477c5b7736aa3e871e0390c0301ed819de0aa6e3559f5a44a2488ea8f7e963e939a7d49d740c28c10fdf0cbce9bd1b3b8cd4937de62427c621c75818d7a9175aba1184237fca6743a478fe226ec4f89f7da0fefba626835c4a7a93f9c24a8e36eb6f21f4c89da0d4806c69c36b6fa700cf0999cccc17581ba99c19a04992371c6a66eca5ca7accf2e459f9b1b052320778596a0170ada26adeae7aafcc2fcbe724daf82d482fc5484d08af28ed47b647fa2dfc6e5575173d0c5f4909f7bba1c1c64f829cd45724102bf96817f44c23a591d76cff2a2aef0d3e033f8f06f813aa68a4d87ca091549fedd5680eb17b78926a70f22c435f96a694ba741c52de563f7611db508b4843163168f881ca189c3bce10f86a4153fd0c474b07462d354bbbbbe1e113c43256943e02fa2d3c44956dbeee4787d0198548989fed97d3bb4a1ea30ae4c92a3f9d33153bc53c2586f9c822f8b275e15246613c60bc714048acfa529f87fe38a8bd22eb717a29fae46e41f6eb8e9fd5a8e401d395472b841116491db357c6ec7db502996e64ba839aab2aa7f92b203979c9fd10592d4808a44e22145954c98b9ea65fe40ed4d7e9f1d71a8a4074cb3f6bec6fe1a242714b1ed95e6761acc3a1533058f14db9b60ebfa84fe55a11d6fe5eeecd3fb1f8eada2b06cb17cf963994dc0d7ab0518fa00db375323f9b96f1fa0bc9e83cdd3c1e1c81c238275d7953ae3b3fa34d05385b745dbe159f3cebc338e4e6e9798eb4e9adaa0bdd839753f511f935456a8584e6a12505246815a6fdcb4cadf48b395f52bb7f0c205d53102c1068b68e3fae26fadc83c736d0383d3bf7ceb68d656824eed8e67dcee10ff892578817caea90cee391975b54f4b0dc67d0065f41b264ec5fb975115757826c958ee6beafdce133cc8bb2f37098cbb3005f4b376170fe5fbc8e2f5e16ab5cd5e489735b22cfc7ec55805bd52b1110926c501113c39ca740b620a140d9a312e47e377bdff1f0458aa1a17e0ccfd20b6a7552d47c8b04db883b49336649e3ab6fbbc1b925610bc910a008cc671bfffe7e291d64d180ecf4d5e5f73d074a14a429678cb64105ba222d37c9ac70d4daa737b26b1159b96c69b0c045ba4bda89fb31f42c88befb4de795aa138a2b4436a85c27a37288cf890ea18c3d38c34a9a2e7ed28d4e0a9bbb971a08f59312d4a19d068c48382f4903ac9569480c1d3be4fb32488ee512f1b3d76e601f4df41233c6d5dcf6b81a7c647c77cca443a374868cf947ea8497ea8760441a42fa5db8e951055ba05ae90b4630823b858c84b257c63ce1dd2b4c6f10d9f17dd87ddebb6ae9075ce016e6119f8e199d8c415e49a104b8013679cbd00b89703a60a8789fe6649ed4630071cb9c0e83dd5efd6bfb582ad434f03fae64b56810f0647f08ab75903957d5e81c554c99ab629bdcb4e9a8376429f48ac1555fdec88ec8e6055eb59da5dc6dc05230447703dbcfbb2dcc21dd7e33e3b293ccfd826397531304288c74fff7a26f4450dfd81ff17adac25f1affe2695c27f13168408022788be3d23e6ba8242625e039761ebf320f2bf78a9486c2eedce812eda780d82c24a3aa610620dc4330100110722b6549125c2b39e6191f752d44b2873b0349419b0397600056192d981695a31c88b8ad44be07bd669486bd9a6b564a6f3881ebccf5e1e5f73b9a5d16184cd91c27399eb0bfeaee51dac1069d212644cadbd1e78133f40822ac6d4b6937b6d46087865464bb121d26f1f5acc3dfad0c2ab5c97c1698e280927a72df21661603ac98443cd8fbb7f5129bdad70c3aa9f866e3073f27712e5190a5ba5ed5209197011e1b928cdf345f6b2e34e8f2d4b5b17d19e1c7f836ae922a650afd75571ac591ad8a14fa327e834f9bcd15f6216e2112e3e1893ec0c03a34f7daa014bd262866e26f8f628e9039595d4c3a0d58a76fdd13cd5c3d7e3dcdd627c7580d2e8bdfd37182ba2ebcbf5a5c95535773f37db11d213a4d0fc45e71d14663245a08e49656564b3c6c0573587de79965a0d83cbc30b3fe525d9011c28a895ef57686380edb3f8c736b62975d4290515a10b8026e422dba5a6fd8539c202ca4b0f278937d94f294ffdcc07d8cd412e1c18b8dad0c2ab2c4fb31de444bf3ac82c0ccdb8abe3315afb2eb7c0e2dc0e18eb1c3d49fbb0345a3fd0f2e718bbffaafa15dbe5bcdbb8a119489bb9d40dd8a58259a7414e1e53162b52de5dbc02b28d5f963ede70769b1eb0ec47b7bdbe79ff139b890547075e87bdf08fa37dbef3e0d37e8f1d10b237dd038a8155ff8ee765ea86f106888b6d4cacf9128465c6dcb1e43f0d55ac454b506a7ed0dd626d2e616fed481af869852c3e57db1baa213e641e975d6b6182833168bdb6659fce2165bef388ff64398ba6d8c34b9983e2b233f9a5179d06da968f0ad35bf0ceeabe0fe17fde493de3811473b6c6ddd88910fce34efab4b3601db459e153d4de3eedef8c5f92d302fd9f9d52746c170c16fc45b453d55d12ab54df0374e48898daf22fd4d63507cbf0d1715fa97233fde15e382406725443097ba975b50d8a1556be7d4d32dfe94036c91d2b00e6af073e65b321a764e7ddf970550d6822d510bd503f07a7c7dc92b69bc630aa8bfd87f943df441a7545312f284215593244a2f1c6972de819cc2a49a926560ce751ff539ae0873d746766896bd2cf80259277c2ae91c6a7e687cdc80b161ded770a24bc43f28a29546ecbe519c003adb9ca4c58be7d2fdda96bbfb7d4c8fc3d2f60382a2898c0467537d9f668e6487ffb20dc18fb63e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trialFactorial_eq : trialFactorial = Nat.factorial 3010 := by
  decide +kernel

private theorem prime_of_trial {p : ℕ} (hp : 3010 < p) (hbound : p ≤ 3010 ^ 2)
    (hgcd : Nat.gcd p trialFactorial = 1) : p.Prime := by
  by_contra hcomposite
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hcomposite
  have hfacBound : p.minFac ≤ 3010 := by
    by_contra h
    have hs := Nat.pow_le_pow_left (show 3011 ≤ p.minFac by omega) 2
    norm_num at hs hbound
    omega
  have hfacPrime : p.minFac.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hfacTrial : p.minFac ∣ trialFactorial := by
    rw [trialFactorial_eq]
    exact Nat.dvd_factorial hfacPrime.pos hfacBound
  have hfacGcd := Nat.dvd_gcd (Nat.minFac_dvd p) hfacTrial
  rw [hgcd] at hfacGcd
  exact hfacPrime.ne_one (Nat.dvd_one.mp hfacGcd)

/-- Certify primality up to `3010²`, using trial division for the small primes in `3010!`. -/
def primeCheck (p : ℕ) : Bool :=
  if p ≤ 3010 then smallPrimeCheck p
  else decide (p ≤ 3010 ^ 2) && (Nat.gcd p trialFactorial == 1)

theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  by_cases hp : p ≤ 3010
  · exact smallPrimeCheck_sound (by simpa only [primeCheck, if_pos hp] using h)
  · simp only [primeCheck, if_neg hp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_trial (lt_of_not_ge hp) h.1 h.2

end A069003

namespace A069003

open OMA.S_oeis_a069003

/-- A prime witness with the integer square bound proves the required least-witness bound. -/
theorem answer_of_witness {n d : ℕ} (hp : Nat.Prime (n ^ 2 + d ^ 2))
    (hsquare : d ^ 2 ≤ 16 * (n + 1)) :
    (∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)) ∧
      (a n : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) + 1) := by
  have hd : d ∈ {k : ℕ | Nat.Prime (n ^ 2 + k ^ 2)} := hp
  have hmin : a n ≤ d := Nat.sInf_le hd
  have hminReal : (a n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmin
  have hreal : (d : ℝ) ^ 2 ≤ 16 * ((n : ℝ) + 1) := by exact_mod_cast hsquare
  have hdiv : ((d : ℝ) / 4) ^ 2 ≤ (n : ℝ) + 1 := by
    rw [div_pow]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4 ^ 2)).2
    nlinarith only [hreal]
  have hsqrt := Real.le_sqrt_of_sq_le hdiv
  exact ⟨⟨d, hp⟩, hminReal.trans (by linarith only [hsqrt])⟩

/-- Entry `i` supplies the witness for `start + i`. -/
def rangeCheck (start : ℕ) (witnesses : List ℕ) : Bool :=
  (witnesses.zipIdx start).all fun (d, n) =>
    decide (d ^ 2 ≤ 16 * (n + 1)) && primeCheck (n ^ 2 + d ^ 2)

theorem useRange {start : ℕ} {witnesses : List ℕ}
    (h : rangeCheck start witnesses = true) (i : ℕ) (hi : i < witnesses.length) :
    (∃ d : ℕ, Nat.Prime ((start + i) ^ 2 + d ^ 2)) ∧
      (a (start + i) : ℝ) ≤ 4 * Real.sqrt (((start + i : ℕ) : ℝ) + 1) := by
  unfold rangeCheck at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  have hrow := hrows i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  exact answer_of_witness (primeCheck_sound hrow.2) hrow.1

/-- The chunk starts and lengths cover the interval `[start, finish)`. -/
def rangeCover : ℕ → ℕ → List (ℕ × List ℕ) → Bool
  | start, finish, [] => decide (start = finish)
  | start, finish, (index, entries) :: rest =>
      decide (start = index) && rangeCover (index + entries.length) finish rest

theorem useRanges {chunks : List (ℕ × List ℕ)} {start finish : ℕ}
    (hcover : rangeCover start finish chunks = true)
    (hchecked : ∀ chunk ∈ chunks, rangeCheck chunk.1 chunk.2 = true)
    (n : ℕ) (hstart : start ≤ n) (hfinish : n < finish) :
    (∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)) ∧ (a n : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) + 1) := by
  induction chunks generalizing start with
  | nil =>
    simp only [rangeCover, decide_eq_true_eq] at hcover
    omega
  | cons chunk rest ih =>
    obtain ⟨index, entries⟩ := chunk
    simp only [rangeCover, Bool.and_eq_true, decide_eq_true_eq] at hcover
    obtain ⟨rfl, hrest⟩ := hcover
    by_cases hn : n < start + entries.length
    · have hoffset : n - start < entries.length := by omega
      have hchunk := hchecked (start, entries) (by simp)
      simpa only [Nat.add_sub_of_le hstart] using useRange hchunk (n - start) hoffset
    · exact ih hrest (fun c hc => hchecked c (List.mem_cons_of_mem _ hc)) (by omega)

theorem finite_range_of_checks {chunks : List (ℕ × List ℕ)}
    (hcover : rangeCover 1 3001 chunks = true)
    (hchecked : chunks.all (fun chunk => rangeCheck chunk.1 chunk.2) = true) :
    OMA.R_oeis_a069003_R1.H1 := by
  intro n hn hn'
  exact useRanges hcover (List.all_eq_true.mp hchecked) n hn (by omega)

end A069003

namespace A069003

/-- Least witnesses for n = 1 through 64. -/
def witnessChunk00 : List ℕ :=
  [1, 1, 2, 1, 2, 1, 2, 3, 4, 1, 4, 7, 2, 1, 2, 1,
   2, 5, 6, 1, 4, 5, 8, 1, 4, 1, 2, 5, 4, 11, 4, 3,
   2, 5, 2, 1, 2, 3, 10, 1, 4, 5, 8, 9, 2, 5, 2, 13,
   4, 7, 4, 3, 10, 1, 4, 1, 2, 3, 6, 13, 10, 3, 32, 9]

/-- Least witnesses for n = 65 through 128. -/
def witnessChunk01 : List ℕ :=
  [2, 1, 2, 5, 10, 3, 6, 5, 2, 1, 4, 5, 10, 7, 4, 7,
   4, 3, 18, 1, 2, 9, 2, 3, 4, 1, 4, 7, 8, 1, 2, 5,
   2, 3, 4, 3, 10, 5, 2, 11, 26, 5, 10, 5, 4, 1, 10, 3,
   18, 35, 2, 1, 2, 3, 4, 1, 4, 13, 8, 1, 2, 1, 8, 7]

/-- Least witnesses for n = 129 through 192. -/
def witnessChunk02 : List ℕ :=
  [4, 1, 16, 5, 10, 1, 2, 5, 2, 5, 10, 3, 40, 3, 10, 11,
   6, 1, 2, 5, 14, 1, 4, 23, 8, 5, 2, 1, 10, 5, 16, 1,
   10, 7, 2, 5, 4, 5, 2, 13, 6, 1, 14, 7, 10, 19, 6, 1,
   2, 17, 4, 1, 6, 5, 2, 1, 6, 25, 10, 3, 16, 3, 4, 7]

/-- Least witnesses for n = 193 through 256. -/
def witnessChunk03 : List ℕ :=
  [2, 9, 16, 25, 8, 5, 16, 3, 14, 3, 2, 1, 6, 1, 2, 7,
   6, 1, 4, 3, 8, 5, 2, 5, 2, 3, 4, 3, 4, 7, 18, 1,
   14, 9, 8, 5, 4, 1, 4, 5, 2, 11, 2, 1, 10, 13, 10, 1,
   16, 3, 2, 5, 2, 11, 12, 7, 4, 1, 14, 17, 2, 19, 2, 1]

/-- Least witnesses for n = 257 through 320. -/
def witnessChunk04 : List ℕ :=
  [18, 13, 10, 1, 20, 5, 8, 1, 2, 11, 2, 5, 10, 1, 6, 15,
   20, 19, 2, 19, 2, 15, 20, 1, 4, 5, 8, 1, 14, 15, 2, 17,
   4, 9, 4, 7, 2, 5, 4, 5, 20, 3, 4, 1, 4, 5, 2, 15,
   8, 1, 2, 3, 10, 7, 4, 5, 2, 1, 4, 5, 2, 5, 6, 3]

/-- Least witnesses for n = 321 through 384. -/
def witnessChunk05 : List ℕ :=
  [10, 25, 8, 11, 12, 1, 8, 5, 16, 7, 6, 3, 10, 5, 4, 5,
   20, 5, 10, 1, 10, 5, 18, 5, 8, 9, 2, 23, 14, 1, 4, 7,
   8, 25, 4, 5, 2, 3, 10, 13, 4, 13, 20, 15, 4, 5, 8, 3,
   4, 7, 20, 7, 2, 5, 2, 11, 8, 13, 6, 3, 4, 3, 12, 1]

/-- Least witnesses for n = 385 through 448. -/
def witnessChunk06 : List ℕ :=
  [2, 1, 20, 15, 4, 17, 4, 5, 20, 9, 4, 1, 18, 5, 16, 1,
   4, 13, 2, 11, 8, 1, 2, 47, 6, 3, 4, 3, 8, 11, 14, 5,
   20, 5, 14, 1, 4, 3, 2, 5, 2, 5, 2, 17, 4, 1, 6, 5,
   12, 9, 2, 1, 8, 13, 4, 1, 10, 5, 28, 1, 14, 5, 2, 3]

/-- Least witnesses for n = 449 through 512. -/
def witnessChunk07 : List ℕ :=
  [10, 7, 4, 5, 2, 9, 2, 11, 12, 5, 40, 9, 6, 13, 2, 1,
   8, 1, 12, 17, 4, 1, 10, 3, 10, 1, 2, 5, 2, 5, 14, 7,
   10, 3, 2, 5, 4, 31, 2, 13, 4, 1, 6, 25, 10, 11, 2, 1,
   8, 17, 4, 7, 14, 3, 2, 5, 18, 9, 2, 7, 14, 13, 24, 3]

/-- Least witnesses for n = 513 through 576. -/
def witnessChunk08 : List ℕ :=
  [10, 5, 4, 5, 8, 13, 4, 17, 14, 7, 10, 11, 4, 15, 8, 5,
   4, 3, 14, 13, 2, 19, 8, 1, 8, 3, 6, 7, 6, 3, 10, 1,
   6, 11, 2, 17, 10, 9, 4, 5, 8, 5, 4, 1, 8, 13, 6, 11,
   14, 7, 22, 19, 8, 11, 8, 3, 6, 1, 4, 3, 2, 9, 4, 1]

/-- Least witnesses for n = 577 through 640. -/
def witnessChunk09 : List ℕ :=
  [2, 3, 10, 11, 10, 7, 30, 1, 4, 11, 18, 5, 16, 7, 10, 45,
   2, 1, 4, 9, 10, 3, 10, 7, 4, 5, 28, 11, 2, 5, 2, 3,
   4, 7, 6, 13, 2, 5, 2, 15, 8, 5, 10, 9, 4, 15, 2, 5,
   14, 15, 32, 3, 4, 23, 10, 3, 8, 1, 4, 1, 10, 23, 4, 3]

/-- Least witnesses for n = 641 through 704. -/
def witnessChunk10 : List ℕ :=
  [26, 5, 20, 1, 8, 1, 10, 5, 14, 7, 50, 13, 12, 1, 16, 19,
   28, 5, 4, 7, 6, 3, 2, 15, 2, 19, 2, 7, 14, 19, 4, 5,
   10, 1, 16, 5, 2, 37, 16, 1, 10, 3, 8, 5, 2, 1, 20, 3,
   4, 1, 4, 7, 10, 15, 6, 1, 10, 3, 4, 1, 4, 7, 2, 1]

/-- Least witnesses for n = 705 through 768. -/
def witnessChunk11 : List ℕ :=
  [4, 5, 2, 25, 6, 7, 4, 7, 2, 1, 6, 1, 2, 13, 4, 11,
   20, 5, 10, 5, 4, 25, 10, 15, 4, 7, 16, 5, 22, 11, 26, 5,
   8, 13, 4, 1, 4, 13, 2, 5, 2, 15, 10, 3, 10, 1, 4, 7,
   2, 5, 2, 11, 38, 13, 26, 1, 20, 7, 2, 1, 8, 9, 2, 7]

/-- Least witnesses for n = 769 through 832. -/
def witnessChunk12 : List ℕ :=
  [4, 19, 4, 5, 8, 25, 4, 5, 8, 5, 4, 1, 6, 5, 8, 1,
   2, 11, 2, 13, 10, 7, 4, 13, 8, 19, 2, 25, 10, 5, 6, 3,
   10, 3, 10, 11, 2, 5, 20, 7, 26, 11, 44, 3, 2, 19, 8, 1,
   8, 3, 4, 11, 4, 17, 2, 21, 16, 1, 2, 5, 6, 11, 10, 5]

/-- Least witnesses for n = 833 through 896. -/
def witnessChunk13 : List ℕ :=
  [10, 5, 6, 9, 2, 5, 6, 13, 24, 5, 8, 9, 2, 41, 2, 7,
   10, 3, 20, 5, 2, 25, 4, 5, 10, 37, 4, 1, 4, 5, 8, 1,
   16, 9, 8, 27, 14, 23, 10, 7, 20, 5, 16, 41, 12, 5, 4, 23,
   4, 17, 2, 5, 14, 15, 8, 5, 10, 1, 10, 7, 10, 29, 6, 15]

/-- Least witnesses for n = 897 through 960. -/
def witnessChunk14 : List ℕ :=
  [2, 7, 4, 7, 14, 3, 2, 11, 2, 1, 8, 5, 10, 1, 14, 5,
   8, 5, 32, 21, 10, 23, 14, 1, 44, 3, 18, 29, 4, 25, 8, 13,
   40, 1, 4, 13, 10, 5, 2, 1, 12, 15, 14, 11, 4, 13, 8, 5,
   2, 1, 12, 7, 10, 1, 20, 3, 2, 5, 6, 15, 10, 3, 10, 1]

/-- Least witnesses for n = 961 through 1024. -/
def witnessChunk15 : List ℕ :=
  [24, 5, 2, 11, 4, 1, 2, 3, 10, 7, 4, 7, 2, 11, 8, 9,
   18, 25, 10, 11, 10, 3, 2, 11, 6, 1, 10, 7, 6, 7, 4, 17,
   2, 5, 12, 29, 2, 13, 4, 9, 4, 7, 12, 1, 22, 15, 8, 5,
   4, 1, 4, 13, 12, 5, 4, 11, 8, 5, 16, 7, 26, 5, 28, 5]

/-- Least witnesses for n = 1025 through 1088. -/
def witnessChunk16 : List ℕ :=
  [12, 11, 2, 3, 26, 7, 4, 7, 20, 19, 2, 1, 8, 5, 10, 9,
   26, 7, 30, 5, 4, 11, 20, 3, 24, 13, 14, 17, 10, 1, 2, 19,
   2, 5, 16, 1, 26, 23, 18, 9, 4, 1, 10, 17, 4, 1, 10, 3,
   2, 11, 2, 21, 8, 3, 16, 1, 14, 23, 2, 19, 16, 5, 2, 3]

/-- Least witnesses for n = 1089 through 1152. -/
def witnessChunk17 : List ℕ :=
  [14, 7, 10, 17, 30, 1, 8, 1, 10, 5, 16, 7, 10, 3, 20, 19,
   2, 1, 20, 7, 4, 11, 14, 3, 8, 9, 12, 19, 2, 15, 4, 17,
   14, 13, 2, 1, 26, 9, 8, 5, 20, 7, 4, 3, 8, 5, 14, 19,
   20, 5, 4, 1, 16, 15, 20, 1, 2, 1, 8, 5, 10, 1, 6, 37]

/-- Least witnesses for n = 1153 through 1216. -/
def witnessChunk18 : List ℕ :=
  [10, 19, 46, 1, 2, 23, 6, 7, 4, 15, 10, 31, 18, 5, 8, 27,
   4, 11, 20, 17, 100, 1, 2, 1, 2, 7, 16, 7, 4, 35, 2, 1,
   2, 9, 8, 5, 24, 3, 10, 17, 30, 5, 2, 5, 2, 5, 14, 31,
   6, 13, 2, 15, 12, 5, 22, 23, 4, 1, 6, 5, 8, 15, 34, 11]

/-- Least witnesses for n = 1217 through 1280. -/
def witnessChunk19 : List ℕ :=
  [8, 5, 26, 9, 10, 3, 10, 25, 12, 21, 20, 3, 6, 11, 4, 5,
   20, 9, 2, 25, 2, 7, 4, 9, 16, 5, 20, 1, 14, 1, 2, 25,
   6, 27, 4, 3, 8, 25, 2, 5, 2, 3, 20, 19, 4, 3, 2, 5,
   4, 29, 10, 3, 4, 13, 6, 7, 10, 1, 2, 1, 10, 17, 30, 13]

/-- Least witnesses for n = 1281 through 1344. -/
def witnessChunk20 : List ℕ :=
  [16, 13, 8, 55, 2, 11, 28, 15, 6, 1, 10, 5, 32, 1, 8, 5,
   22, 5, 16, 3, 6, 17, 8, 5, 4, 1, 18, 17, 4, 3, 34, 13,
   2, 1, 2, 1, 10, 17, 14, 1, 4, 43, 32, 1, 2, 5, 10, 17,
   34, 13, 26, 47, 8, 11, 4, 9, 2, 7, 6, 1, 40, 3, 18, 5]

/-- Least witnesses for n = 1345 through 1408. -/
def witnessChunk21 : List ℕ :=
  [2, 11, 2, 13, 20, 1, 4, 5, 2, 1, 4, 5, 8, 5, 20, 3,
   36, 7, 2, 15, 2, 1, 2, 5, 4, 7, 16, 5, 20, 1, 4, 1,
   2, 3, 16, 11, 14, 5, 2, 5, 18, 5, 8, 5, 34, 3, 4, 7,
   2, 1, 2, 11, 10, 13, 10, 3, 4, 5, 48, 5, 2, 1, 8, 13]

/-- Least witnesses for n = 1409 through 1472. -/
def witnessChunk22 : List ℕ :=
  [6, 1, 6, 15, 2, 45, 2, 1, 12, 3, 14, 1, 4, 13, 2, 5,
   16, 29, 8, 13, 6, 1, 14, 15, 8, 1, 16, 11, 20, 3, 4, 1,
   14, 13, 2, 9, 6, 31, 2, 3, 20, 7, 4, 13, 10, 5, 4, 1,
   2, 7, 4, 1, 10, 7, 12, 11, 8, 5, 2, 37, 10, 17, 14, 7]

/-- Least witnesses for n = 1473 through 1536. -/
def witnessChunk23 : List ℕ :=
  [22, 5, 2, 19, 10, 5, 4, 9, 14, 17, 12, 11, 16, 9, 8, 5,
   14, 17, 26, 5, 8, 1, 14, 19, 2, 13, 10, 37, 6, 3, 22, 1,
   38, 19, 2, 5, 4, 11, 4, 5, 8, 5, 16, 11, 2, 5, 4, 7,
   10, 3, 2, 1, 2, 19, 2, 3, 16, 13, 6, 5, 2, 19, 26, 25]

/-- Least witnesses for n = 1537 through 1600. -/
def witnessChunk24 : List ℕ :=
  [8, 5, 4, 3, 6, 5, 2, 9, 4, 1, 30, 7, 14, 1, 10, 5,
   20, 25, 18, 1, 10, 5, 10, 7, 6, 7, 8, 1, 18, 1, 8, 3,
   10, 1, 26, 7, 8, 15, 32, 1, 8, 23, 10, 1, 4, 3, 10, 19,
   2, 1, 28, 5, 4, 11, 16, 15, 2, 11, 2, 31, 32, 15, 14, 7]

/-- Least witnesses for n = 1601 through 1664. -/
def witnessChunk25 : List ℕ :=
  [4, 25, 12, 11, 8, 31, 18, 13, 4, 11, 4, 3, 2, 1, 12, 1,
   20, 13, 6, 29, 4, 13, 8, 11, 8, 35, 2, 5, 10, 3, 16, 23,
   2, 15, 8, 9, 2, 25, 4, 1, 10, 5, 2, 1, 2, 9, 2, 3,
   20, 17, 4, 3, 8, 1, 8, 5, 28, 3, 46, 1, 4, 17, 20, 1]

/-- Least witnesses for n = 1665 through 1728. -/
def witnessChunk26 : List ℕ :=
  [14, 9, 10, 37, 4, 13, 10, 3, 2, 1, 8, 1, 8, 7, 26, 13,
   4, 3, 8, 1, 18, 1, 8, 17, 14, 7, 14, 35, 58, 31, 2, 11,
   8, 5, 40, 1, 34, 3, 10, 11, 2, 5, 8, 5, 14, 13, 4, 5,
   38, 15, 32, 1, 10, 7, 4, 9, 6, 25, 2, 9, 8, 25, 8, 23]

/-- Least witnesses for n = 1729 through 1792. -/
def witnessChunk27 : List ℕ :=
  [10, 3, 4, 3, 8, 5, 16, 1, 8, 3, 4, 13, 16, 3, 10, 21,
   4, 35, 8, 3, 16, 3, 4, 5, 2, 15, 2, 1, 2, 7, 10, 7,
   44, 5, 2, 5, 4, 1, 28, 3, 10, 31, 4, 3, 2, 1, 12, 5,
   10, 3, 26, 7, 4, 23, 18, 1, 2, 5, 10, 37, 6, 1, 4, 5]

/-- Least witnesses for n = 1793 through 1856. -/
def witnessChunk28 : List ℕ :=
  [10, 1, 4, 11, 10, 3, 6, 13, 6, 7, 28, 5, 2, 29, 10, 17,
   14, 3, 4, 7, 8, 15, 26, 1, 30, 5, 4, 17, 4, 7, 12, 1,
   4, 5, 20, 5, 26, 13, 26, 7, 8, 11, 12, 19, 18, 3, 14, 3,
   10, 37, 8, 5, 4, 15, 22, 17, 10, 1, 4, 23, 2, 29, 4, 9]

/-- Least witnesses for n = 1857 through 1920. -/
def witnessChunk29 : List ℕ :=
  [2, 13, 4, 1, 6, 3, 38, 15, 2, 11, 8, 13, 16, 1, 16, 17,
   20, 19, 8, 1, 22, 5, 6, 7, 14, 13, 2, 1, 2, 11, 8, 3,
   4, 17, 6, 25, 50, 1, 12, 25, 2, 17, 10, 9, 6, 5, 8, 19,
   2, 11, 18, 13, 4, 1, 34, 3, 22, 5, 8, 15, 10, 13, 4, 1]

/-- Least witnesses for n = 1921 through 1984. -/
def witnessChunk30 : List ℕ :=
  [4, 5, 2, 35, 2, 5, 12, 5, 10, 13, 10, 5, 10, 9, 32, 51,
   10, 23, 6, 1, 4, 15, 8, 5, 4, 29, 20, 5, 6, 11, 6, 7,
   10, 11, 2, 19, 2, 15, 14, 9, 4, 37, 10, 1, 4, 1, 8, 13,
   6, 1, 20, 15, 10, 1, 16, 9, 10, 5, 14, 1, 10, 7, 20, 15]

/-- Least witnesses for n = 1985 through 2048. -/
def witnessChunk31 : List ℕ :=
  [8, 19, 2, 27, 10, 1, 6, 7, 8, 5, 8, 21, 8, 5, 4, 9,
   26, 3, 2, 5, 14, 1, 22, 7, 6, 17, 24, 17, 2, 51, 8, 25,
   8, 17, 4, 3, 14, 7, 8, 9, 4, 1, 12, 17, 4, 9, 26, 3,
   10, 1, 8, 21, 2, 3, 14, 11, 10, 17, 2, 29, 8, 71, 10, 5]

/-- Least witnesses for n = 2049 through 2112. -/
def witnessChunk32 : List ℕ :=
  [26, 1, 16, 35, 10, 1, 2, 1, 8, 67, 6, 7, 10, 5, 18, 1,
   6, 9, 8, 35, 24, 31, 4, 13, 10, 1, 2, 11, 10, 5, 40, 1,
   10, 5, 20, 1, 2, 1, 2, 17, 10, 17, 14, 7, 12, 1, 2, 1,
   22, 7, 20, 11, 4, 37, 8, 15, 2, 1, 2, 5, 14, 27, 6, 7]

/-- Least witnesses for n = 2113 through 2176. -/
def witnessChunk33 : List ℕ :=
  [18, 19, 4, 1, 22, 13, 40, 1, 26, 3, 2, 19, 2, 1, 10, 15,
   4, 13, 20, 3, 10, 5, 12, 1, 10, 3, 14, 3, 14, 23, 2, 29,
   2, 9, 8, 23, 4, 3, 20, 37, 8, 1, 6, 9, 10, 3, 6, 11,
   34, 3, 68, 11, 2, 29, 8, 5, 4, 11, 4, 13, 2, 1, 8, 15]

/-- Least witnesses for n = 2177 through 2240. -/
def witnessChunk34 : List ℕ :=
  [12, 5, 6, 3, 70, 15, 12, 5, 6, 21, 20, 13, 4, 7, 16, 5,
   2, 9, 6, 19, 2, 13, 4, 7, 4, 43, 8, 21, 4, 9, 10, 5,
   16, 1, 10, 13, 10, 31, 2, 5, 2, 7, 10, 19, 40, 15, 22, 1,
   2, 5, 2, 5, 14, 3, 10, 13, 8, 5, 4, 25, 20, 25, 4, 11]

/-- Least witnesses for n = 2241 through 2304. -/
def witnessChunk35 : List ℕ :=
  [4, 5, 12, 19, 14, 5, 32, 7, 6, 11, 14, 13, 10, 5, 8, 5,
   8, 3, 4, 1, 4, 5, 2, 15, 14, 1, 18, 5, 14, 3, 4, 3,
   12, 11, 6, 11, 2, 3, 14, 7, 10, 5, 2, 5, 12, 1, 12, 17,
   16, 47, 14, 13, 10, 1, 8, 19, 30, 7, 4, 7, 14, 3, 38, 1]

/-- Least witnesses for n = 2305 through 2368. -/
def witnessChunk36 : List ℕ :=
  [4, 11, 2, 5, 10, 1, 20, 7, 28, 1, 16, 11, 12, 3, 10, 1,
   6, 7, 8, 29, 4, 1, 30, 43, 4, 1, 4, 3, 2, 5, 22, 1,
   10, 17, 14, 11, 4, 15, 10, 5, 6, 5, 12, 5, 10, 19, 6, 23,
   2, 1, 8, 25, 28, 7, 10, 1, 20, 3, 8, 5, 2, 11, 2, 13]

/-- Least witnesses for n = 2369 through 2432. -/
def witnessChunk37 : List ℕ :=
  [4, 17, 44, 3, 8, 9, 2, 71, 2, 7, 14, 1, 20, 7, 10, 5,
   34, 5, 18, 5, 6, 7, 4, 5, 10, 25, 12, 9, 8, 23, 6, 11,
   4, 7, 22, 1, 6, 1, 2, 5, 4, 11, 6, 13, 2, 29, 8, 5,
   10, 7, 6, 1, 14, 5, 8, 19, 2, 5, 22, 7, 20, 1, 4, 45]

/-- Least witnesses for n = 2433 through 2496. -/
def witnessChunk38 : List ℕ :=
  [2, 9, 8, 5, 8, 3, 10, 11, 20, 17, 2, 5, 14, 11, 8, 23,
   6, 3, 14, 3, 2, 1, 8, 1, 10, 13, 4, 1, 24, 15, 10, 1,
   2, 5, 10, 17, 4, 1, 6, 17, 12, 29, 8, 11, 2, 13, 4, 3,
   20, 3, 20, 29, 2, 19, 2, 3, 20, 7, 4, 15, 20, 5, 2, 1]

/-- Least witnesses for n = 2497 through 2560. -/
def witnessChunk39 : List ℕ :=
  [2, 7, 4, 3, 24, 25, 10, 5, 22, 19, 12, 7, 4, 3, 34, 3,
   30, 11, 2, 1, 22, 35, 4, 19, 4, 5, 50, 31, 12, 55, 2, 13,
   10, 9, 30, 5, 8, 1, 2, 1, 12, 17, 16, 3, 10, 3, 2, 25,
   8, 9, 28, 5, 26, 1, 10, 3, 20, 11, 8, 29, 8, 3, 4, 13]

/-- Least witnesses for n = 2561 through 2624. -/
def witnessChunk40 : List ℕ :=
  [4, 55, 2, 9, 14, 19, 2, 23, 6, 1, 10, 7, 32, 5, 4, 1,
   8, 15, 6, 7, 6, 5, 2, 29, 8, 19, 2, 17, 26, 9, 24, 5,
   38, 1, 2, 9, 8, 25, 4, 1, 4, 5, 10, 1, 4, 21, 2, 7,
   4, 23, 24, 13, 38, 11, 4, 55, 10, 5, 16, 7, 6, 5, 8, 1]

/-- Least witnesses for n = 2625 through 2688. -/
def witnessChunk41 : List ℕ :=
  [4, 5, 12, 35, 14, 11, 10, 25, 2, 29, 4, 5, 2, 7, 10, 49,
   4, 3, 8, 5, 8, 1, 10, 3, 10, 7, 6, 23, 10, 1, 26, 5,
   30, 77, 10, 43, 4, 7, 8, 1, 2, 1, 22, 17, 10, 7, 10, 13,
   32, 9, 12, 1, 20, 43, 14, 37, 4, 5, 8, 1, 2, 11, 2, 13]

/-- Least witnesses for n = 2689 through 2752. -/
def witnessChunk42 : List ℕ :=
  [26, 13, 4, 13, 2, 25, 4, 5, 118, 5, 4, 1, 16, 33, 2, 11,
   2, 1, 10, 15, 20, 7, 10, 17, 10, 35, 26, 29, 2, 7, 24, 13,
   14, 3, 8, 19, 6, 9, 10, 13, 10, 1, 26, 7, 8, 11, 2, 1,
   10, 3, 16, 7, 14, 17, 20, 9, 8, 1, 12, 5, 34, 19, 16, 13]

/-- Least witnesses for n = 2753 through 2816. -/
def witnessChunk43 : List ℕ :=
  [8, 1, 6, 5, 2, 13, 4, 1, 4, 23, 28, 5, 8, 1, 20, 3,
   4, 1, 6, 5, 2, 9, 2, 1, 2, 25, 4, 1, 16, 25, 10, 25,
   4, 11, 8, 3, 6, 11, 30, 3, 22, 1, 12, 29, 20, 7, 14, 9,
   10, 7, 10, 1, 8, 5, 2, 7, 6, 9, 56, 3, 10, 11, 2, 9]

/-- Least witnesses for n = 2817 through 2880. -/
def witnessChunk44 : List ℕ :=
  [8, 7, 4, 17, 6, 3, 2, 1, 2, 19, 8, 33, 4, 27, 20, 5,
   2, 1, 2, 1, 12, 17, 4, 7, 10, 3, 2, 35, 6, 9, 8, 13,
   4, 1, 4, 3, 10, 11, 16, 11, 8, 13, 20, 19, 10, 5, 8, 1,
   26, 15, 18, 13, 4, 9, 20, 25, 8, 25, 2, 1, 8, 13, 16, 13]

/-- Least witnesses for n = 2881 through 2944. -/
def witnessChunk45 : List ℕ :=
  [6, 23, 22, 1, 2, 29, 2, 7, 10, 1, 6, 5, 18, 5, 28, 1,
   12, 37, 6, 1, 14, 7, 2, 31, 6, 11, 2, 3, 14, 7, 10, 5,
   20, 15, 8, 1, 2, 5, 26, 3, 4, 23, 12, 1, 2, 1, 18, 5,
   10, 3, 14, 5, 30, 1, 6, 5, 2, 7, 10, 11, 6, 17, 2, 1]

/-- Least witnesses for n = 2945 through 3000. -/
def witnessChunk46 : List ℕ :=
  [2, 5, 8, 3, 4, 33, 10, 13, 18, 5, 2, 15, 2, 5, 10, 1,
   4, 5, 10, 1, 2, 21, 10, 5, 26, 41, 6, 3, 2, 1, 4, 41,
   12, 7, 14, 13, 16, 13, 28, 11, 4, 1, 8, 5, 4, 3, 16, 5,
   10, 29, 4, 11, 2, 3, 4, 7]

/-- Each chunk starts at its listed positive input. -/
def witnessChunks : List (ℕ × List ℕ) :=
  [(1, witnessChunk00), (65, witnessChunk01), (129, witnessChunk02),
   (193, witnessChunk03), (257, witnessChunk04), (321, witnessChunk05),
   (385, witnessChunk06), (449, witnessChunk07), (513, witnessChunk08),
   (577, witnessChunk09), (641, witnessChunk10), (705, witnessChunk11),
   (769, witnessChunk12), (833, witnessChunk13), (897, witnessChunk14),
   (961, witnessChunk15), (1025, witnessChunk16), (1089, witnessChunk17),
   (1153, witnessChunk18), (1217, witnessChunk19), (1281, witnessChunk20),
   (1345, witnessChunk21), (1409, witnessChunk22), (1473, witnessChunk23),
   (1537, witnessChunk24), (1601, witnessChunk25), (1665, witnessChunk26),
   (1729, witnessChunk27), (1793, witnessChunk28), (1857, witnessChunk29),
   (1921, witnessChunk30), (1985, witnessChunk31), (2049, witnessChunk32),
   (2113, witnessChunk33), (2177, witnessChunk34), (2241, witnessChunk35),
   (2305, witnessChunk36), (2369, witnessChunk37), (2433, witnessChunk38),
   (2497, witnessChunk39), (2561, witnessChunk40), (2625, witnessChunk41),
   (2689, witnessChunk42), (2753, witnessChunk43), (2817, witnessChunk44),
   (2881, witnessChunk45), (2945, witnessChunk46)]

/-- The witness at zero-based index n-1 belongs to the input n. -/
def witnesses : List ℕ := witnessChunks.flatMap Prod.snd

end A069003

namespace A069003

/- Each computation checks one consecutive block of at most 64 witnesses. -/
private theorem checked_chunk_00 : rangeCheck 1 witnessChunk00 = true := by
  decide +kernel

private theorem checked_chunk_01 : rangeCheck 65 witnessChunk01 = true := by
  decide +kernel

private theorem checked_chunk_02 : rangeCheck 129 witnessChunk02 = true := by
  decide +kernel

private theorem checked_chunk_03 : rangeCheck 193 witnessChunk03 = true := by
  decide +kernel

private theorem checked_chunk_04 : rangeCheck 257 witnessChunk04 = true := by
  decide +kernel

private theorem checked_chunk_05 : rangeCheck 321 witnessChunk05 = true := by
  decide +kernel

private theorem checked_chunk_06 : rangeCheck 385 witnessChunk06 = true := by
  decide +kernel

private theorem checked_chunk_07 : rangeCheck 449 witnessChunk07 = true := by
  decide +kernel

private theorem checked_chunk_08 : rangeCheck 513 witnessChunk08 = true := by
  decide +kernel

private theorem checked_chunk_09 : rangeCheck 577 witnessChunk09 = true := by
  decide +kernel

private theorem checked_chunk_10 : rangeCheck 641 witnessChunk10 = true := by
  decide +kernel

private theorem checked_chunk_11 : rangeCheck 705 witnessChunk11 = true := by
  decide +kernel

private theorem checked_chunk_12 : rangeCheck 769 witnessChunk12 = true := by
  decide +kernel

private theorem checked_chunk_13 : rangeCheck 833 witnessChunk13 = true := by
  decide +kernel

private theorem checked_chunk_14 : rangeCheck 897 witnessChunk14 = true := by
  decide +kernel

private theorem checked_chunk_15 : rangeCheck 961 witnessChunk15 = true := by
  decide +kernel

private theorem checked_chunk_16 : rangeCheck 1025 witnessChunk16 = true := by
  decide +kernel

private theorem checked_chunk_17 : rangeCheck 1089 witnessChunk17 = true := by
  decide +kernel

private theorem checked_chunk_18 : rangeCheck 1153 witnessChunk18 = true := by
  decide +kernel

private theorem checked_chunk_19 : rangeCheck 1217 witnessChunk19 = true := by
  decide +kernel

private theorem checked_chunk_20 : rangeCheck 1281 witnessChunk20 = true := by
  decide +kernel

private theorem checked_chunk_21 : rangeCheck 1345 witnessChunk21 = true := by
  decide +kernel

private theorem checked_chunk_22 : rangeCheck 1409 witnessChunk22 = true := by
  decide +kernel

private theorem checked_chunk_23 : rangeCheck 1473 witnessChunk23 = true := by
  decide +kernel

private theorem checked_chunk_24 : rangeCheck 1537 witnessChunk24 = true := by
  decide +kernel

private theorem checked_chunk_25 : rangeCheck 1601 witnessChunk25 = true := by
  decide +kernel

private theorem checked_chunk_26 : rangeCheck 1665 witnessChunk26 = true := by
  decide +kernel

private theorem checked_chunk_27 : rangeCheck 1729 witnessChunk27 = true := by
  decide +kernel

private theorem checked_chunk_28 : rangeCheck 1793 witnessChunk28 = true := by
  decide +kernel

private theorem checked_chunk_29 : rangeCheck 1857 witnessChunk29 = true := by
  decide +kernel

private theorem checked_chunk_30 : rangeCheck 1921 witnessChunk30 = true := by
  decide +kernel

private theorem checked_chunk_31 : rangeCheck 1985 witnessChunk31 = true := by
  decide +kernel

private theorem checked_chunk_32 : rangeCheck 2049 witnessChunk32 = true := by
  decide +kernel

private theorem checked_chunk_33 : rangeCheck 2113 witnessChunk33 = true := by
  decide +kernel

private theorem checked_chunk_34 : rangeCheck 2177 witnessChunk34 = true := by
  decide +kernel

private theorem checked_chunk_35 : rangeCheck 2241 witnessChunk35 = true := by
  decide +kernel

private theorem checked_chunk_36 : rangeCheck 2305 witnessChunk36 = true := by
  decide +kernel

private theorem checked_chunk_37 : rangeCheck 2369 witnessChunk37 = true := by
  decide +kernel

private theorem checked_chunk_38 : rangeCheck 2433 witnessChunk38 = true := by
  decide +kernel

private theorem checked_chunk_39 : rangeCheck 2497 witnessChunk39 = true := by
  decide +kernel

private theorem checked_chunk_40 : rangeCheck 2561 witnessChunk40 = true := by
  decide +kernel

private theorem checked_chunk_41 : rangeCheck 2625 witnessChunk41 = true := by
  decide +kernel

private theorem checked_chunk_42 : rangeCheck 2689 witnessChunk42 = true := by
  decide +kernel

private theorem checked_chunk_43 : rangeCheck 2753 witnessChunk43 = true := by
  decide +kernel

private theorem checked_chunk_44 : rangeCheck 2817 witnessChunk44 = true := by
  decide +kernel

private theorem checked_chunk_45 : rangeCheck 2881 witnessChunk45 = true := by
  decide +kernel

private theorem checked_chunk_46 : rangeCheck 2945 witnessChunk46 = true := by
  decide +kernel

private theorem coverage_checked : rangeCover 1 3001 witnessChunks = true := by
  decide +kernel

private theorem data_checked :
    witnessChunks.all (fun chunk => rangeCheck chunk.1 chunk.2) = true := by
  simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and,
    checked_chunk_00, checked_chunk_01, checked_chunk_02, checked_chunk_03,
    checked_chunk_04, checked_chunk_05, checked_chunk_06, checked_chunk_07,
    checked_chunk_08, checked_chunk_09, checked_chunk_10, checked_chunk_11,
    checked_chunk_12, checked_chunk_13, checked_chunk_14, checked_chunk_15,
    checked_chunk_16, checked_chunk_17, checked_chunk_18, checked_chunk_19,
    checked_chunk_20, checked_chunk_21, checked_chunk_22, checked_chunk_23,
    checked_chunk_24, checked_chunk_25, checked_chunk_26, checked_chunk_27,
    checked_chunk_28, checked_chunk_29, checked_chunk_30, checked_chunk_31,
    checked_chunk_32, checked_chunk_33, checked_chunk_34, checked_chunk_35,
    checked_chunk_36, checked_chunk_37, checked_chunk_38, checked_chunk_39,
    checked_chunk_40, checked_chunk_41, checked_chunk_42, checked_chunk_43,
    checked_chunk_44, checked_chunk_45, checked_chunk_46]

theorem finite_window : OMA.R_oeis_a069003_R1.H1 :=
  finite_range_of_checks coverage_checked data_checked

end A069003

theorem OMA.solution : OMA.R_oeis_a069003_R1.H1 := A069003.finite_window
