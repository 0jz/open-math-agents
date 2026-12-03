import OMAReductions.R_oeis_a398140_R1

/-!
For each `m` in the interval from 64 through 200, the table gives primes
`q < p` such that `p` divides the product of the four consecutive numbers
starting at `m`, and `q` does not. This contradicts prime completeness.
-/

namespace A398140

private def primePairs : Array (ℕ × ℕ) := #[
  (11, 7), (11, 7), (11, 5), (17, 11), (17, 11), (23, 11), (71, 11), (37, 5),
  (37, 7), (19, 7), (19, 13), (19, 17), (7, 5), (79, 17), (13, 7), (41, 7),
  (41, 7), (7, 5), (17, 11), (17, 11), (17, 11), (11, 7), (11, 5), (11, 7),
  (89, 17), (13, 11), (13, 11), (7, 5), (19, 7), (19, 7), (19, 7), (19, 11),
  (7, 5), (97, 13), (101, 13), (11, 7), (17, 7), (13, 5), (13, 11), (13, 11),
  (13, 11), (53, 11), (53, 5), (11, 7), (11, 7), (37, 13), (37, 13), (7, 5),
  (19, 11), (19, 7), (13, 7), (13, 7), (7, 5), (13, 11), (17, 13), (17, 13),
  (11, 7), (11, 5), (31, 7), (31, 11), (31, 11), (127, 11), (7, 5), (13, 7),
  (13, 7), (11, 7), (19, 17), (7, 5), (19, 13), (17, 11), (17, 7), (17, 7),
  (17, 5), (23, 11), (23, 11), (47, 11), (47, 17), (11, 5), (11, 7), (11, 7),
  (29, 11), (29, 11), (7, 5), (37, 11), (37, 7), (19, 7), (17, 7), (7, 5),
  (17, 13), (31, 19), (31, 17), (13, 7), (13, 5), (53, 7), (23, 11), (23, 11),
  (23, 11), (7, 5), (11, 7), (11, 7), (11, 7), (83, 13), (7, 5), (13, 11),
  (13, 11), (13, 7), (17, 7), (19, 5), (29, 11), (29, 13), (29, 13), (59, 13),
  (11, 5), (59, 7), (89, 7), (13, 11), (13, 11), (7, 5), (13, 11), (23, 7),
  (11, 7), (11, 7), (7, 5), (17, 13), (19, 11), (19, 11), (19, 7), (97, 5),
  (13, 7), (13, 11), (13, 11), (197, 17), (7, 5), (11, 7), (11, 7), (67, 7),
  (29, 11)
]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem verified : ∀ i : Fin 137,
    let m := i.val + 64
    let pair := primePairs[i.val]!
    let product := m * (m + 1) * (m + 2) * (m + 3)
    pair.1.Prime ∧ pair.2.Prime ∧ pair.2 < pair.1 ∧
      pair.1 ∣ product ∧ ¬ pair.2 ∣ product := by
  decide +kernel

theorem bounded : OMA.R_oeis_a398140_R1.H1 := by
  intro m upper _ complete
  by_contra beyond
  let i : Fin 137 := ⟨m - 64, by omega⟩
  have value : i.val + 64 = m := by
    dsimp [i]
    omega
  have certificate := verified i
  dsimp only at certificate
  rw [value] at certificate
  obtain ⟨hp, hq, hlt, hdiv, hnot⟩ := certificate
  exact hnot (complete _ _ hp hq hlt hdiv)

end A398140

theorem OMA.solution : OMA.R_oeis_a398140_R1.H1 :=
  A398140.bounded
