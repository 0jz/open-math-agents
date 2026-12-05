import Mathlib

/-!
# Optimal covering of line subsegments using a given set of disks

Source: https://mathoverflow.net/questions/339758
Credit: @bufoproover

Is there a way to select as few of the given disks as possible while still
covering exactly the same portions of the given line segments as all the
disks together? Portions not covered by any input disk are ignored. The
picture is illustrative, and 10,000 is the size of the motivating instance,
not a restriction.

The segments and disks are indexed from zero by `Fin m` and `Fin n`,
respectively, for arbitrary natural numbers `m` and `n`. The segments are
closed and their endpoints may coincide. The disks are closed Euclidean disks
with arbitrary nonnegative real radii. Coverage is by the union of the
selected disks and includes endpoints and isolated tangencies. A solution
is a selection of minimum cardinality, counting disk indices.

The method uses exact real arithmetic and comparisons. On each segment it
tests the endpoints, the disk boundary crossings and tangencies, and one
midpoint between each consecutive pair of cut parameters. It discards
samples covered by no disk. Starting with all disks as the incumbent, the
finite set cover search branches on which disk to add for a sample not yet
covered. The claim is that this procedure returns a minimum-cardinality
selection for the original segments, with no running-time bound asserted.
-/

namespace OMA.S_mo_339758

open Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def boundaryParameters (p q c : Plane) (r : ℝ) : Finset ℝ :=
  let v := q - p
  let w := p - c
  let A := inner ℝ v v
  let B := inner ℝ v w
  let C := inner ℝ w w - r ^ 2
  let D := B ^ 2 - A * C
  if A = 0 ∨ D < 0 then ∅
  else
    let d := Real.sqrt D
    ({(-B - d) / A, (-B + d) / A} : Finset ℝ).filter
      (fun t => 0 ≤ t ∧ t ≤ 1)

noncomputable def sampleParameters {n : ℕ} (p q : Plane)
    (center : Fin n → Plane) (radius : Fin n → ℝ) : List ℝ :=
  let cuts := (Finset.univ : Finset (Fin n)).biUnion
    (fun j => boundaryParameters p q (center j) (radius j))
  let ts := (insert 0 (insert 1 cuts)).sort (fun x y => x ≤ y)
  ts ++ (ts.zip (ts.drop 1)).map (fun uv => midpoint ℝ uv.1 uv.2)

def searchHittingSet {n : ℕ} (masks : List (Finset (Fin n))) :
    ℕ → Finset (Fin n) → Finset (Fin n) → Finset (Fin n)
  | 0, _, best => best
  | fuel + 1, chosen, best =>
      if best.card ≤ chosen.card then best
      else
        match masks.find? (fun mask => decide ((chosen ∩ mask).card = 0)) with
        | none => chosen
        | some mask =>
            (mask.sort (fun j k => j ≤ k)).foldl
              (fun acc j => searchHittingSet masks fuel (insert j chosen) acc) best

noncomputable def selectDisks {m n : ℕ} (a b : Fin m → Plane)
    (center : Fin n → Plane) (radius : Fin n → ℝ) : Finset (Fin n) :=
  let samples := (List.ofFn (fun i : Fin m => i)).flatMap (fun i =>
    (sampleParameters (a i) (b i) center radius).map (fun t =>
      AffineMap.lineMap (a i) (b i) t))
  let masks := samples.map (fun x =>
    (Finset.univ : Finset (Fin n)).filter (fun j => dist x (center j) ≤ radius j))
  searchHittingSet (masks.filter (fun mask => decide (0 < mask.card)))
    (n + 1) ∅ Finset.univ

theorem main :
    ∀ (m n : ℕ) (a b : Fin m → Plane) (center : Fin n → Plane)
      (radius : Fin n → ℝ), (∀ j, 0 ≤ radius j) →
      let segments : Set Plane := ⋃ i, segment ℝ (a i) (b i)
      let covered : Finset (Fin n) → Set Plane :=
        fun s => segments ∩ (⋃ j ∈ s, Metric.closedBall (center j) (radius j))
      let s := selectDisks a b center radius
      covered s = covered Finset.univ ∧
        ∀ t : Finset (Fin n), covered t = covered Finset.univ → s.card ≤ t.card := by
  sorry

end OMA.S_mo_339758
