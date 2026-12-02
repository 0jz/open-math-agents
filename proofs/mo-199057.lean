import OMAStatements.S_mo_199057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ _ hNoeth hFF
  set B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  let g : ℕ →o Ideal B :=
    ⟨fun n => Ideal.map (algebraMap A B) (f n),
     fun _ _ h => Ideal.map_mono (f.monotone h)⟩
  have hB : ∀ h : ℕ →o Ideal B, ∃ n, ∀ m, n ≤ m → h n = h m :=
    monotone_stabilizes_iff_noetherian.mpr (isNoetherianRing_iff.mp hNoeth)
  obtain ⟨n, hn⟩ := hB g
  refine ⟨n, fun m hnm => ?_⟩
  have hmap : Ideal.map (algebraMap A B) (f n) = Ideal.map (algebraMap A B) (f m) := hn m hnm
  have h1 := Ideal.comap_map_eq_self_of_faithfullyFlat (A := A) (B := B) (f n)
  have h2 := Ideal.comap_map_eq_self_of_faithfullyFlat (A := A) (B := B) (f m)
  rw [← h1, ← h2, hmap]
