import OMAStatements.S_arxiv_2607_19172
import Mathlib
open OMA.S_arxiv_2607_19172

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A L C left middle right
  have leq : left ↔ ∀ b c, A (b*c) = A b * c := by
    constructor
    · intro H b c
      obtain ⟨d, hd⟩ := H b
      have e (x : S) : d*x = A (b*x) := LinearMap.congr_fun hd x
      have k := e 1
      simp only [mul_one] at k
      rw [← e, k]
    · intro H b
      exact ⟨A b, LinearMap.ext (fun x => (H b x).symm)⟩
  have meq : middle ↔ ∀ b c, b * A c = (b * A 1) * c := by
    constructor
    · intro H b c
      obtain ⟨d, hd⟩ := H b
      have e (x : S) : d*x = b * A x := LinearMap.congr_fun hd x
      have k := e 1
      simp only [mul_one] at k
      rw [← e c, k]
    · intro H b
      exact ⟨b * A 1, LinearMap.ext (fun x => (H b x).symm)⟩
  have req : right ↔ ∀ b c, A (b*c) = b * A c := by
    exact ⟨fun H b c => LinearMap.congr_fun (H b) c, fun H b => LinearMap.ext (H b)⟩
  have lf (H : left) (x : S) : A x = A 1 * x := by simpa using leq.mp H 1 x
  have rf (H : right) (x : S) : A x = x * A 1 := by simpa using req.mp H x 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro H
      exact ⟨A 1, LinearMap.ext (lf H), fun b c => by rw [← lf H, ← lf H]; exact leq.mp H b c⟩
    · rintro ⟨a, rfl, ha⟩
      exact leq.mpr ha
  · constructor
    · intro H
      have k (x : S) : A x = A 1 * x := by simpa using meq.mp H 1 x
      exact ⟨A 1, LinearMap.ext k, fun b c => by rw [← k]; exact meq.mp H b c⟩
    · rintro ⟨a, rfl, ha⟩
      apply meq.mpr
      change ∀ b c, b * (a*c) = (b*(a*1))*c
      simpa using ha
  · constructor
    · intro H
      exact ⟨A 1, rf H, fun b c => by rw [← rf H, ← rf H]; exact (req.mp H b c).symm⟩
    · rintro ⟨a, k, ha⟩
      exact req.mpr (fun b c => by rw [k, k]; exact (ha b c).symm)
  · constructor
    · rintro ⟨H,J⟩
      refine ⟨A 1, LinearMap.ext (lf H), fun b => (lf H b).symm.trans (rf J b), ?_, ?_, ?_⟩
      · intro b c
        rw [← lf H, ← lf H]; exact leq.mp H b c
      · intro b c
        rw [← lf H, ← rf J]; exact (req.mp J b c).symm.trans (leq.mp H b c)
      · intro b c
        rw [← rf J, ← rf J]; exact (req.mp J b c).symm
    · rintro ⟨a, rfl, k, p, q, r⟩
      exact ⟨leq.mpr p, req.mpr (fun b c => (k (b*c)).trans ((r b c).symm.trans (congrArg (b * ·) (k c).symm)))⟩
