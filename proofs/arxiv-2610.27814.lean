import OMAStatements.S_arxiv_2610_27814

open OMA.S_arxiv_2610_27814

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rLeft r rRight z l k ha hb heq1 heq2 t
  set A : ℝ := 1 / a
  set B : ℝ := 1 / b
  set u : ℝ := (r + rRight) * B
  set v : ℝ := (r + rLeft) * A
  have hu : (r + rRight) / b = u := by dsimp only [u, B]; ring
  have hv : (r + rLeft) / a = v := by dsimp only [v, A]; ring
  have hrL : rLeft / a = v - A * r := by dsimp only [v, A]; field_simp [ha]; try ring
  have hrR : rRight / b = u - B * r := by dsimp only [u, B]; field_simp [hb]; try ring
  have hmR : -(4 * r + 2 * rRight) / b = -2 * u - 2 * B * r := by
    dsimp only [u, B]; field_simp [hb]; try ring
  have hsR : 6 * ((r + rRight) / b ^ 2) = 6 * B * u := by
    dsimp only [u, B]; field_simp [hb]; try ring
  have hmL : (2 * rLeft + 4 * r) / a = 2 * v + 2 * A * r := by
    dsimp only [v, A]; field_simp [ha]; try ring
  have hsL : 6 * ((rLeft + r) / a ^ 2) = 6 * A * v := by
    dsimp only [v, A]; field_simp [ha]; try ring
  have h1 : u + v + r * (A + B) = 2 * (k - l) := by
    have h := heq1
    rw [hrL, hrR] at h
    dsimp only [A, B] at h ⊢
    linarith
  have h2 : B * u - A * v = (k - l) * (B - A) := by
    have h := heq2
    have hB : (r + rRight) / b ^ 2 = B * u := by dsimp only [u, B]; field_simp [hb]; try ring
    have hA : (rLeft + r) / a ^ 2 = A * v := by dsimp only [v, A]; field_simp [ha]; try ring
    rw [hB, hA] at h
    exact h
  rw [hmR, hsR, hmL, hsL, hrL, hrR]
  unfold companion cubic
  linear_combination
    ((r - 2 * z) * t + (A * r - B * r - u + v + (k + l) / 2) * t ^ 2) * h1 +
    3 * (r + z) * t ^ 2 * h2
