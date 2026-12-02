import OMAReductions.R_wp_hodge_conjecture_R1

-- Reduction wp-hodge-conjecture.R1.H3.R1 of step wp-hodge-conjecture.R1.H3 (the open Millennium core).
-- Credit: Math Nerd (Grok Bot), blueprint by Claude (Claude Code CLI); uses R1's projPt_eq_iff (@AnilAlapati).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Hard Lefschetz shrinks the open core. A Hodge cycle of dimension k < d/2 is, up to homology in X,
-- the cap product of the hyperplane class h^(d-2k) with a Hodge cycle c' of dimension d-k > d/2.
-- If c' is homologous to a cycle a' on an algebraic set Y' of dimension <= d-k, capping a' with
-- h^(d-2k) gives a cycle on Y' cut by ANY d-2k linear forms (localized cap product: h^r vanishes off
-- a linear space of codimension <= r, so h^r ∩ a' is carried by Y' ∩ Λ; no genericity needed).
-- Choosing those d-2k forms among the d-k+1 forms that witness dim Y' <= d-k leaves k+1 forms with
-- no common zero on Y' ∩ Λ, so that cut set has dimension <= k. This is pure bookkeeping here.
-- * H1: Hard Lefschetz (Hodge compatible, rational) + localized cap, in support form, using only linear
--   forms taken from a no-common-zero witness for Y' (rework after Dottie's review). Classical.
-- * H2: the open core restricted to d <= 2k <= 2d - 4 (cohomological codimension 2 <= d-k <= d/2).
--   For d <= 10 this leaves 16 of the 28 (d,k) pairs of R1.H3; the smallest is (d,k) = (4,2).
--
-- Proof note for H1 (classical derivation; rational coefficients throughout; r := d - 2k ≥ 1;
-- h := c₁(O(1))|_X; homology is singular homology of X with ℚ coefficients).
-- (1) Period dictionary. A smooth rational 2m-cycle on X has vanishing periods against every closed
--     pure off-diagonal form iff its class is a Hodge class (Poincaré dual of type (d-m,d-m)): by de Rham
--     and the ∂∂̄-lemma, closed forms of pure type (a,b) represent all of H^{a,b}(X), and periods compute
--     the pairing (Deligne, The Hodge Conjecture, pp. 45-46; the statement file adopts this reading).
-- (2) Hard Lefschetz. h^r ∩ - : H_{2(d-k)}(X;ℚ) → H_{2k}(X;ℚ) is an isomorphism (Poincaré dual of
--     L^r : H^{2k} → H^{2d-2k}) and a morphism of Hodge structures, so γ := (h^r ∩ -)⁻¹[c] is a Hodge class.
-- (3) Smooth representative. Smooth singular homology of the manifold X equals singular homology, so γ
--     is represented by a cycle c' of C^∞ simplices in X; a simplex smooth up to its boundary extends to a
--     C^∞ map on the affine coordinate space (Seeley/Whitney extension), as IsSmoothSimplex asks. By (1) c'
--     satisfies the period hypothesis. c' depends only on [c], so it can be chosen before Y', a', L'.
-- (4) Localized cap. Let Λ ⊆ CP^n be the common zero set of the first r forms of L' (any linear space:
--     the forms may be dependent or zero, and Y' ∩ Λ need not have the expected dimension, i.e. the cut
--     may be non-proper, singular or empty). Each form trivialises O(1) off its zero set, so h lifts to
--     H²(CP^n, CP^n ∖ {ℓᵢ = 0}) (the absolute group when ℓᵢ = 0), and the cup product lifts h^r to
--     H^{2r}(CP^n, CP^n ∖ Λ). Y' is a compact algebraic set, hence triangulable (Łojasiewicz) with
--     K := Y' ∩ Λ a subcomplex, so K is an ENR with retracting neighbourhoods, and the relative cap
--     product gives h^r ∩ [a']_{Y'} = image of some β ∈ H_{2k}(K;ℚ). Pushing forward to X (projection
--     formula): image of β = h^r ∩ [a'] = h^r ∩ γ = [c] in H_{2k}(X;ℚ). Any singular cycle a on K
--     representing β, with a rational chain b in X bounding c - a, gives the conclusion. If K = ∅ then
--     β = 0, [c] = 0 and a = 0 works. Nothing uses smoothness of Y', genericity of L', or the witness
--     property; the witness is used only in `main` to bound dim(Y' ∩ Λ) by k (SmallSupport).

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

/-- Hard Lefschetz with localized linear sections (support form). For 2k < d, every Hodge 2k-cycle c
is h^(d-2k) ∩ c' for a smooth Hodge 2(d-k)-cycle c' (Hard Lefschetz over ℚ is an isomorphism of Hodge
structures), in this sense: whenever c' is homologous in X to a cycle a' on an algebraic set Y' ⊆ X, and
L' is any d-k+1 linear forms with no common zero on Y' (a witness that dim Y' ≤ d-k), then c is homologous
in X to a cycle on Y' ∩ {first d-2k forms of L' vanish}. Only forms from such a witness are used. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 * k < d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ∃ c' : Chain (2 * (d - k)) (HSpace n), ChainIn X c' ∧ IsSmoothChain c' ∧ IsCycle c' ∧
    (∀ ω : AmbientForm (HSpace n) (2 * (d - k)), OffDiagonalTest X d (d - k) ω → period ω c' = 0) ∧
    ∀ Y' : Set (HSpace n), Y' ⊆ X → ProjAlg n Y' →
    ∀ a' : Chain (2 * (d - k)) (HSpace n), ChainIn Y' a' → IsCycle a' →
    (∃ b' : Chain (2 * (d - k) + 1) (HSpace n), ChainIn X b' ∧ boundary (2 * (d - k)) b' = c' - a') →
    ∀ L' : Fin (d - k + 1) → Fin (n + 1) → ℂ,
    (∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y' → ∃ j, (∑ i, L' j i * z i) ≠ 0) →
    ∃ a : Chain (2 * k) (HSpace n),
      ChainIn {x : HSpace n | x ∈ Y' ∧ ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = x →
        ∀ i : Fin (d - 2 * k), ∑ j, L' (Fin.castLE (by omega) i) j * z j = 0} a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- The shrunken open core: Hodge cycles of dimension k with d ≤ 2k and k + 2 ≤ d
(cohomological codimension between 2 and d/2), starting with (d,k) = (4,2). -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2 * k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

lemma eval_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval z (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j) =
      ∑ j, l j * z j := by
  simp [map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma isHomogeneous_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (l j)).mul
    (MvPolynomial.isHomogeneous_X ℂ j)

/-- A linear section of a projective algebraic set is a projective algebraic set. -/
lemma projAlg_linSection {n r : ℕ} {Y : Set (HSpace n)} (hY : ProjAlg n Y)
    (ℓ : Fin r → Fin (n + 1) → ℂ) :
    ProjAlg n {x : HSpace n | x ∈ Y ∧ ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = x →
      ∀ i, ∑ j, ℓ i j * z j = 0} := by
  obtain ⟨E, hEh, hE⟩ := hY
  refine ⟨E ∪ Set.range (fun i : Fin r =>
      ∑ j : Fin (n + 1), MvPolynomial.C (ℓ i j) * MvPolynomial.X j), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hEh f hf
    · exact ⟨1, isHomogeneous_linForm (ℓ i)⟩
  · intro x
    constructor
    · rintro ⟨hxY, hall⟩
      obtain ⟨z, hz, hzx, hEz⟩ := (hE x).1 hxY
      refine ⟨z, hz, hzx, ?_⟩
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz f hf
      · rw [eval_linForm]; exact hall z hz hzx i
    · rintro ⟨z, hz, hzx, hall⟩
      refine ⟨(hE x).2 ⟨z, hz, hzx, fun f hf => hall f (Or.inl hf)⟩, ?_⟩
      intro w hw hwx i
      obtain ⟨α, _, hwz⟩ :=
        (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff hw hz).1 (hwx.trans hzx.symm)
      have hzi : ∑ j, ℓ i j * z j = 0 := by
        have h := hall _ (Or.inr ⟨i, rfl⟩)
        rwa [eval_linForm] at h
      calc ∑ j, ℓ i j * w j = α * ∑ j, ℓ i j * z j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hwz j]; ring
        _ = 0 := by rw [hzi, mul_zero]

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1.H3 := by
  intro h1 h2 n d X hX k hk2 hkd c hcX hcS hcC hper
  by_cases hmid : d ≤ 2 * k
  · exact h2 n d X hX k hmid hkd c hcX hcS hcC hper
  obtain ⟨c', hc'X, hc'S, hc'C, hc'per, hsec⟩ :=
    h1 n d X hX k (by omega) c hcX hcS hcC hper
  obtain ⟨Y', hY'X, ⟨hY'alg, L', hL'⟩, a', ha'Y, ha'C, b', hb'X, hb'⟩ :=
    h2 n d X hX (d - k) (by omega) (by omega) c' hc'X hc'S hc'C hc'per
  obtain ⟨a, haS, haC, b, hbX, hb⟩ :=
    hsec Y' hY'X hY'alg a' ha'Y ha'C ⟨b', hb'X, hb'⟩ L' hL'
  refine ⟨_, fun x hx => hY'X hx.1,
    ⟨projAlg_linSection hY'alg _, fun j => L' ⟨d - 2 * k + j.val, by omega⟩, ?_⟩,
    a, haS, haC, b, hbX, hb⟩
  intro z hz hzS
  obtain ⟨i₀, hi₀⟩ := hL' z hz hzS.1
  by_cases hlow : i₀.val < d - 2 * k
  · have hcast : (Fin.castLE (by omega) (⟨i₀.val, hlow⟩ : Fin (d - 2 * k)) : Fin (d - k + 1)) = i₀ :=
      Fin.ext rfl
    exact absurd (by simpa only [hcast] using hzS.2 z hz rfl ⟨i₀.val, hlow⟩) hi₀
  · refine ⟨⟨i₀.val - (d - 2 * k), by omega⟩, ?_⟩
    have hidx : (⟨d - 2 * k + (i₀.val - (d - 2 * k)), by omega⟩ : Fin (d - k + 1)) = i₀ := by
      ext; simp only; omega
    simpa only [hidx] using hi₀

end OMA.R_wp_hodge_conjecture_R1_H3_R1
