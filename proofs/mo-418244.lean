import OMAStatements.S_mo_418244
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

open Set Filter Topology Function

namespace OMA
namespace PlaneRay

noncomputable section

private abbrev Plane := ℝ × ℝ

/-- Coordinates for the half-plane above the arcs constructed so far. -/
private structure Chart where
  map : Plane → Plane
  cont : Continuous map
  inj : Injective map
  above : ∀ z, 0 < z.2 → 0 < (map z).2

private def start (p : ℝ) (n : ℕ) : ℝ := 2 * (n : ℝ) + p

private def interval (p : ℝ) (n : ℕ) := Icc (start p n) (start p n + 1)

private def accuracy (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem accuracy_pos (n : ℕ) : 0 < accuracy n := by
  unfold accuracy
  positivity

private theorem accuracy_tendsto : Tendsto accuracy atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem exists_height (C : Chart) (a : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 d, dist (C.map (x, y)) (C.map (x, 0)) < e := by
  have hc : IsCompact (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous C.cont.continuousOn) e he
  refine ⟨min 1 (r / 2), lt_min zero_lt_one (by positivity), ?_⟩
  intro x hx y hy
  have hy' : y ≤ min 1 (r / 2) := hy.2
  have hy₀ : 0 ≤ y := hy.1
  have hxy : (x, y) ∈ Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hx, hy₀, hy'.trans (min_le_left _ _)⟩
  have hx₀ : (x, (0 : ℝ)) ∈ Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hx, le_rfl, zero_le_one⟩
  apply h _ hxy _ hx₀
  rw [dist_prod_same_left, Real.dist_eq, sub_zero, abs_of_nonneg hy₀]
  exact hy'.trans_lt ((min_le_right _ _).trans_lt (by linarith))

private def height (C : Chart) (a : ℝ) (n : ℕ) : ℝ :=
  (exists_height C a (accuracy_pos n)).choose

private theorem height_pos (C : Chart) (a : ℝ) (n : ℕ) : 0 < height C a n :=
  (exists_height C a (accuracy_pos n)).choose_spec.1

private theorem height_close (C : Chart) (a : ℝ) (n : ℕ)
    {x y : ℝ} (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 (height C a n)) :
    dist (C.map (x, y)) (C.map (x, 0)) < accuracy n :=
  (exists_height C a (accuracy_pos n)).choose_spec.2 x hx y hy

private def tent (a x : ℝ) := max 0 (min (2 * (x - a)) (2 * (a + 1 - x)))

private theorem tent_zero {a x : ℝ} (h : x ≤ a ∨ a + 1 ≤ x) : tent a x = 0 := by
  unfold tent
  apply max_eq_left
  rcases h with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private theorem tent_pos {a x : ℝ} (h : x ∈ Ioo a (a + 1)) : 0 < tent a x := by
  obtain ⟨hl, hr⟩ := h
  exact (lt_min (by linarith) (by linarith)).trans_le (le_max_right _ _)

/-- Lift by a tent and then shear horizontally. The graph of the tent becomes the next arc. -/
private def slide (a d : ℝ) (z : Plane) : Plane :=
  let y := z.2 + d * tent a z.1
  (z.1 - (a + 1) * y / d, y)

private theorem slide_cont (a d : ℝ) : Continuous (slide a d) := by
  unfold slide tent
  fun_prop

private theorem slide_inj (a d : ℝ) : Injective (slide a d) := by
  intro z w h
  have hy := congrArg Prod.snd h
  have hx := congrArg Prod.fst h
  change z.1 - (a + 1) * (z.2 + d * tent a z.1) / d =
    w.1 - (a + 1) * (w.2 + d * tent a w.1) / d at hx
  change z.2 + d * tent a z.1 = w.2 + d * tent a w.1 at hy
  rw [hy, sub_left_inj] at hx
  rw [hx, add_left_inj] at hy
  exact Prod.ext hx hy

private theorem slide_above (a : ℝ) {d : ℝ} (hd : 0 < d) {z : Plane} (hz : 0 < z.2) :
    0 < (slide a d z).2 :=
  add_pos_of_pos_of_nonneg hz (mul_nonneg hd.le (le_max_left _ _))

private theorem slide_fixed {a x : ℝ} (d : ℝ) (hx : x ≤ a ∨ a + 1 ≤ x) :
    slide a d (x, 0) = (x, 0) := by
  simp [slide, tent_zero hx]

private theorem slide_boundary_above {a x d : ℝ} (hd : 0 < d)
    (hx : x ∈ Ioo a (a + 1)) : 0 < (slide a d (x, 0)).2 := by
  simpa [slide] using mul_pos hd (tent_pos hx)

private theorem slide_reaches {a d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc 0 a) :
    ∃ t ∈ Icc a (a + 1), ∃ y ∈ Icc 0 d, slide a d (t, 0) = (x, y) := by
  obtain ⟨hx₀, hxa⟩ := hx
  have ha : 0 ≤ a := hx₀.trans hxa
  let s := (a - x) / (2 * a + 1)
  have hden : 0 < 2 * a + 1 := by linarith
  have hs₀ : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxa) hden.le
  have hs₁ : s ≤ 1 / 2 := (div_le_iff₀ hden).2 (by nlinarith)
  have ht : tent a (a + s) = 2 * s := by
    unfold tent
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  refine ⟨a + s, ⟨by linarith, by linarith⟩, d * (2 * s),
    ⟨by positivity, by nlinarith⟩, ?_⟩
  simp only [slide, Prod.mk.injEq, ht, zero_add, and_true]
  have hs : s * (2 * a + 1) = a - x := (div_mul_cancel₀ _ hden.ne')
  apply (sub_eq_iff_eq_add).2
  rw [mul_div_assoc, mul_comm d, mul_div_cancel_right₀ _ hd.ne']
  nlinarith

/-- The boundary of each chart retains the previously constructed arcs. Points with positive
second coordinate in that chart avoid those arcs and remain above the original axis. -/
private def chart (p : ℝ) : ℕ → Chart
  | 0 => ⟨id, continuous_id, injective_id, fun _ h => h⟩
  | n + 1 =>
    let C := chart p n
    let a := start p n
    let d := height C a n
    ⟨C.map ∘ slide a d, C.cont.comp (slide_cont a d), C.inj.comp (slide_inj a d),
      fun _ hz => C.above _ (slide_above a (height_pos C a n) hz)⟩

private def edge (p : ℝ) (n : ℕ) (t : ℝ) : Plane :=
  (chart p (n + 1)).map (t, 0)

private theorem edge_cont (p : ℝ) (n : ℕ) : Continuous (edge p n) :=
  (chart p (n + 1)).cont.comp (continuous_id.prodMk continuous_const)

private theorem edge_inj (p : ℝ) (n : ℕ) : Injective (edge p n) :=
  fun _ _ h => congrArg Prod.fst ((chart p (n + 1)).inj h)

private theorem chart_succ_fixed (p : ℝ) (n : ℕ) {t : ℝ}
    (ht : t ≤ start p n ∨ start p n + 1 ≤ t) :
    (chart p (n + 1)).map (t, 0) = (chart p n).map (t, 0) := by
  change (chart p n).map (slide _ _ (t, 0)) = _
  rw [slide_fixed _ ht]

private theorem chart_boundary_left (p : ℝ) {m n : ℕ} (hmn : m ≤ n) {t : ℝ}
    (ht : t ≤ start p m) : (chart p n).map (t, 0) = (chart p m).map (t, 0) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [chart_succ_fixed p n (.inl (ht.trans (by unfold start; gcongr))), ih]

private theorem chart_boundary_right (p : ℝ) (n : ℕ) {t : ℝ} (ht : start p n ≤ t) :
    (chart p n).map (t, 0) = (t, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : start p n + 1 ≤ t := by
      unfold start at *
      push_cast at ht
      linarith
    rw [chart_succ_fixed p n (.inr h), ih (by linarith)]

private theorem edge_endpoint (p : ℝ) (n : ℕ) {t : ℝ}
    (ht : t = start p n ∨ t = start p n + 1) : edge p n t = (t, 0) := by
  unfold edge
  rcases ht with rfl | rfl
  · rw [chart_succ_fixed p n (.inl le_rfl), chart_boundary_right p n le_rfl]
  · rw [chart_succ_fixed p n (.inr le_rfl), chart_boundary_right p n (by linarith)]

private theorem edge_above (p : ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (start p n) (start p n + 1)) : 0 < (edge p n t).2 :=
  (chart p n).above _ (slide_boundary_above (height_pos _ _ _) ht)

private theorem edge_ne (p : ℝ) {m n : ℕ} (hmn : m < n) {s t : ℝ}
    (hs : s ∈ interval p m)
    (ht : t ∈ Ioo (start p n) (start p n + 1)) :
    edge p m s ≠ edge p n t := by
  have hs' : s ≤ start p (m + 1) := by
    have h := hs.2
    unfold start at *
    push_cast
    linarith
  intro heq
  rw [edge, edge, ← chart_boundary_left p (show m + 1 ≤ n from hmn) hs'] at heq
  change (chart p n).map (s, 0) =
    (chart p n).map (slide (start p n) (height (chart p n) (start p n) n) (t, 0)) at heq
  have h := congrArg Prod.snd ((chart p n).inj heq)
  have hp := slide_boundary_above (height_pos (chart p n) (start p n) n) ht
  linarith

private theorem edge_near_boundary (p : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc 0 (start p n)) :
    ∃ t ∈ interval p n, dist (edge p n t) ((chart p n).map (x, 0)) < accuracy n := by
  let C := chart p n
  let a := start p n
  obtain ⟨t, ht, y, hy, heq⟩ := slide_reaches (height_pos C a n) hx
  refine ⟨t, ht, ?_⟩
  change dist (C.map (slide a (height C a n) (t, 0))) (C.map (x, 0)) < accuracy n
  rw [heq]
  exact height_close C a n hx hy

private def arc (p : ℝ) (n : ℕ) : Set Plane :=
  edge p n '' interval p n

private def side (p : ℝ) : Set Plane :=
  {(0, 0)} ∪ ⋃ n, arc p n

private theorem arc_subset_side (p : ℝ) (n : ℕ) : arc p n ⊆ side p :=
  (subset_iUnion (arc p) n).trans subset_union_right

/-- Every sufficiently late arc approximates each fixed point on the same side. The origin
is included here so that the reflected side also contains every axis endpoint of the ray. -/
private theorem near_side (p : ℝ) (hp : 0 ≤ p) {z : Plane} (hz : z ∈ side p) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t ∈ interval p n, dist (edge p n t) z < accuracy n := by
  rcases hz with (hz | hz)
  · have hz' : z = (0, 0) := hz
    subst z
    refine ⟨0, fun n _ => ?_⟩
    have h : 0 ≤ start p 0 := by simpa [start] using hp
    have hn : 0 ≤ start p n := by unfold start; positivity
    have he := chart_boundary_left p (Nat.zero_le n) h
    change (chart p n).map (0, 0) = (0, 0) at he
    rw [← he]
    exact edge_near_boundary p n ⟨le_rfl, hn⟩
  · obtain ⟨m, t, ht, rfl⟩ := mem_iUnion.mp hz
    refine ⟨m + 1, fun n hmn => ?_⟩
    have ht' : t ≤ start p (m + 1) := by
      have h := ht.2
      unfold start at *
      push_cast
      linarith
    have hmon : start p (m + 1) ≤ start p n := by unfold start; gcongr
    have h₀ : 0 ≤ t := (by unfold start; positivity : 0 ≤ start p m).trans ht.1
    rw [edge, ← chart_boundary_left p hmn ht']
    exact edge_near_boundary p n ⟨h₀, ht'.trans hmon⟩

private theorem eventual_arc_meets (p : ℝ) (hp : 0 ≤ p) {z : Plane} (hz : z ∈ side p)
    {U : Set Plane} (hU : IsOpen U) (hzU : z ∈ U) :
    ∀ᶠ n in atTop, (arc p n ∩ U).Nonempty := by
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  obtain ⟨N, hN⟩ := near_side p hp hz
  filter_upwards [eventually_ge_atTop N, accuracy_tendsto.eventually (gt_mem_nhds he)]
    with n hn hacc
  obtain ⟨t, ht, hd⟩ := hN n hn
  exact ⟨edge p n t, ⟨t, ht, rfl⟩, hball (hd.trans hacc)⟩

/-- A late arc meets any two open sets that meet this side. A separation of the side
would therefore separate that arc. -/
private theorem side_connected (p : ℝ) (hp : 0 ≤ p) : IsConnected (side p) := by
  refine ⟨⟨(0, 0), Or.inl (mem_singleton _)⟩, ?_⟩
  rintro U V hU hV hcover ⟨z, hz, hzU⟩ ⟨w, hw, hwV⟩
  obtain ⟨n, hUn, hVn⟩ :=
    ((eventual_arc_meets p hp hz hU hzU).and (eventual_arc_meets p hp hw hV hwV)).exists
  have harc : IsPreconnected (arc p n) :=
    isPreconnected_Icc.image _ (edge_cont p n).continuousOn
  exact (harc U V hU hV ((arc_subset_side p n).trans hcover) hUn hVn).mono
    (inter_subset_inter_left _ (arc_subset_side p n))

private def reflect (z : Plane) : Plane := (z.1, -z.2)

private theorem reflect_cont : Continuous reflect := by
  unfold reflect
  fun_prop

private theorem reflect_inj : Injective reflect := by
  intro a b h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  exact Prod.ext hx (neg_injective hy)

private def piece (n : ℕ) (t : ℝ) : Plane :=
  if n % 2 = 0 then edge 0 (n / 2) t else reflect (edge 1 (n / 2) t)

private theorem start_div_even {n : ℕ} (hn : n % 2 = 0) :
    start 0 (n / 2) = (n : ℝ) := by
  have h : 2 * (n / 2) = n := by omega
  simpa [start] using (congrArg (fun k : ℕ => (k : ℝ)) h)

private theorem start_div_odd {n : ℕ} (hn : n % 2 ≠ 0) :
    start 1 (n / 2) = (n : ℝ) := by
  have h : 2 * (n / 2) + 1 = n := by omega
  simpa [start] using (congrArg (fun k : ℕ => (k : ℝ)) h)

private theorem piece_cont (n : ℕ) : Continuous (piece n) := by
  by_cases h : n % 2 = 0
  · rw [show piece n = edge 0 (n / 2) from funext fun t => by simp [piece, h]]
    exact edge_cont 0 (n / 2)
  · rw [show piece n = reflect ∘ edge 1 (n / 2) from funext fun t => by simp [piece, h]]
    exact reflect_cont.comp (edge_cont 1 (n / 2))

private theorem piece_inj (n : ℕ) : Injective (piece n) := by
  by_cases h : n % 2 = 0
  · rw [show piece n = edge 0 (n / 2) from funext fun t => by simp [piece, h]]
    exact edge_inj 0 (n / 2)
  · rw [show piece n = reflect ∘ edge 1 (n / 2) from funext fun t => by simp [piece, h]]
    exact reflect_inj.comp (edge_inj 1 (n / 2))

private theorem piece_endpoint (n : ℕ) {t : ℝ} (ht : t = (n : ℝ) ∨ t = (n : ℝ) + 1) :
    piece n t = (t, 0) := by
  by_cases h : n % 2 = 0
  · rw [piece, if_pos h]
    exact edge_endpoint 0 (n / 2) (by simpa [start_div_even h] using ht)
  · rw [piece, if_neg h, edge_endpoint 1 (n / 2) (by simpa [start_div_odd h] using ht)]
    simp [reflect]

private theorem piece_pos {n : ℕ} (hn : n % 2 = 0) {t : ℝ}
    (ht : t ∈ Ioo (n : ℝ) ((n : ℝ) + 1)) : 0 < (piece n t).2 := by
  rw [piece, if_pos hn]
  exact edge_above 0 (n / 2) (by simpa [start_div_even hn] using ht)

private theorem piece_neg {n : ℕ} (hn : n % 2 ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (n : ℝ) ((n : ℝ) + 1)) : (piece n t).2 < 0 := by
  rw [piece, if_neg hn]
  exact neg_lt_zero.mpr (edge_above 1 (n / 2) (by simpa [start_div_odd hn] using ht))

private theorem piece_interior_ne {m n : ℕ} (hmn : m < n) {s t : ℝ}
    (hs : s ∈ Ioo (m : ℝ) ((m : ℝ) + 1))
    (ht : t ∈ Ioo (n : ℝ) ((n : ℝ) + 1)) :
    piece m s ≠ piece n t := by
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · simp only [piece, if_pos hm, if_pos hn]
    exact edge_ne 0 (by omega)
      (show s ∈ interval 0 (m / 2) from by simpa [interval, start_div_even hm] using
        (Ioo_subset_Icc_self hs))
      (by simpa [start_div_even hn] using ht)
  · intro h
    have he := congrArg Prod.snd h
    linarith [piece_pos hm hs, piece_neg hn ht]
  · intro h
    have he := congrArg Prod.snd h
    linarith [piece_neg hm hs, piece_pos hn ht]
  · simp only [piece, if_neg hm, if_neg hn]
    intro h
    exact edge_ne 1 (by omega)
      (show s ∈ interval 1 (m / 2) from by simpa [interval, start_div_odd hm] using
        (Ioo_subset_Icc_self hs))
      (by simpa [start_div_odd hn] using ht) (reflect_inj h)

/-- Use the natural floor to select an arc. Adjacent arcs agree at their common endpoint. -/
private def glued (t : ℝ) : Plane := piece ⌊t⌋₊ t

private theorem glued_eq (n : ℕ) {t : ℝ} (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    glued t = piece n t := by
  have h₀ : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1
  rcases lt_or_eq_of_le ht.2 with hl | he
  · rw [glued, (Nat.floor_eq_iff h₀).2 ⟨ht.1, hl⟩]
  · rw [glued, (Nat.floor_eq_iff h₀ (n := n + 1)).2 (by push_cast; constructor <;> linarith),
      piece_endpoint (n + 1) (.inl (by push_cast; exact he)), piece_endpoint n (.inr he)]

private theorem glued_cont : ContinuousOn glued (Ici (0 : ℝ)) := by
  let J : ℕ → Set ℝ := fun n => Icc (n : ℝ) ((n : ℝ) + 1)
  have hlocal : LocallyFinite J := by
    intro x
    refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (finite_Iic ⌊x + 1⌋₊).subset ?_⟩
    rintro n ⟨y, hy, hxy⟩
    exact Nat.le_floor (hy.1.trans hxy.le)
  have hcover : Ici (0 : ℝ) ⊆ ⋃ n, J n := fun x hx =>
    mem_iUnion.2 ⟨⌊x⌋₊, Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
  exact (hlocal.continuousOn_iUnion (fun _ => isClosed_Icc)
    (fun n => (piece_cont n).continuousOn.congr (fun _ ht => glued_eq n ht))).mono hcover

private def ray (t : Ici (0 : ℝ)) : Plane := glued t

private theorem ray_cont : Continuous ray := continuousOn_iff_continuous_domRestrict.mp glued_cont

private theorem glued_inj : InjOn glued (Ici (0 : ℝ)) := by
  intro s hs t ht h
  change piece ⌊s⌋₊ s = piece ⌊t⌋₊ t at h
  have hslo := Nat.floor_le (show 0 ≤ s from hs)
  have htlo := Nat.floor_le (show 0 ≤ t from ht)
  have hshi := Nat.lt_floor_add_one s
  have hthi := Nat.lt_floor_add_one t
  rcases lt_or_eq_of_le hslo with hs' | hs'
  · have hsI := show s ∈ Ioo (⌊s⌋₊ : ℝ) ((⌊s⌋₊ : ℝ) + 1) from ⟨hs', hshi⟩
    rcases lt_or_eq_of_le htlo with ht' | ht'
    · have htI := show t ∈ Ioo (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) from ⟨ht', hthi⟩
      rcases lt_trichotomy ⌊s⌋₊ ⌊t⌋₊ with hlt | he | hgt
      · exact (piece_interior_ne hlt hsI htI h).elim
      · exact piece_inj ⌊s⌋₊ (by rwa [← he] at h)
      · exact (piece_interior_ne hgt htI hsI h.symm).elim
    · rw [piece_endpoint _ (.inl ht'.symm)] at h
      have he := congrArg Prod.snd h
      by_cases hp : ⌊s⌋₊ % 2 = 0
      · linarith [piece_pos hp hsI]
      · linarith [piece_neg hp hsI]
  · rw [piece_endpoint _ (.inl hs'.symm)] at h
    rcases lt_or_eq_of_le htlo with ht' | ht'
    · have htI := show t ∈ Ioo (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) from ⟨ht', hthi⟩
      have he := congrArg Prod.snd h
      by_cases hp : ⌊t⌋₊ % 2 = 0
      · linarith [piece_pos hp htI]
      · linarith [piece_neg hp htI]
    · rw [piece_endpoint _ (.inl ht'.symm)] at h
      exact congrArg Prod.fst h

private theorem ray_inj : Injective ray :=
  fun s t h => Subtype.ext (glued_inj s.property t.property h)


private theorem glued_even (n : ℕ) {t : ℝ} (ht : t ∈ interval 0 n) :
    glued t = edge 0 n t := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  rw [glued_eq (2 * n) (by simpa [interval, start] using ht), piece, if_pos hm, hd]

private theorem glued_odd (n : ℕ) {t : ℝ} (ht : t ∈ interval 1 n) :
    glued t = reflect (edge 1 n t) := by
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  rw [glued_eq (2 * n + 1) (by simpa [interval, start] using ht), piece, if_neg hm, hd]

private theorem origin_in_range : ((0, 0) : Plane) ∈ range ray := by
  refine ⟨⟨0, mem_Ici.mpr le_rfl⟩, ?_⟩
  change glued 0 = _
  rw [glued_eq 0 (by norm_num), piece_endpoint 0 (.inl (by norm_num))]

private theorem range_ray : range ray = side 0 ∪ reflect '' side 1 := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    let n := ⌊(t : ℝ)⌋₊
    have hi : (t : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1) :=
      ⟨Nat.floor_le t.property, (Nat.lt_floor_add_one _).le⟩
    change glued (t : ℝ) ∈ _
    rw [glued_eq n hi]
    by_cases hn : n % 2 = 0
    · have h : (t : ℝ) ∈ interval 0 (n / 2) := by
        simpa [interval, start_div_even hn] using hi
      exact Or.inl (arc_subset_side _ _ ⟨(t : ℝ), h, by simp [piece, hn]⟩)
    · have h : (t : ℝ) ∈ interval 1 (n / 2) := by
        simpa [interval, start_div_odd hn] using hi
      exact Or.inr ⟨edge 1 (n / 2) t, arc_subset_side _ _ ⟨(t : ℝ), h, rfl⟩,
        by simp [piece, hn]⟩
  · rintro (hz | ⟨w, hw, rfl⟩)
    · rcases hz with (hz | hz)
      · rw [show z = (0, 0) from hz]
        exact origin_in_range
      · obtain ⟨n, t, ht, rfl⟩ := mem_iUnion.mp hz
        refine ⟨⟨t, ?_⟩, glued_even n ht⟩
        exact (by unfold start; positivity : 0 ≤ start 0 n).trans ht.1
    · rcases hw with (hw | hw)
      · rw [show w = (0, 0) from hw]
        simpa [reflect] using origin_in_range
      · obtain ⟨n, t, ht, rfl⟩ := mem_iUnion.mp hw
        refine ⟨⟨t, ?_⟩, glued_odd n ht⟩
        exact (by unfold start; positivity : 0 ≤ start 1 n).trans ht.1

private theorem side_nonneg (p : ℝ) {z : Plane} (hz : z ∈ side p) : 0 ≤ z.2 := by
  rcases hz with (hz | hz)
  · rw [show z = (0, 0) from hz]
  · obtain ⟨n, t, ht, rfl⟩ := mem_iUnion.mp hz
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [edge_endpoint p n (.inl h.symm)]
    · rcases lt_or_eq_of_le ht.2 with h' | h'
      · exact (edge_above p n ⟨h, h'⟩).le
      · rw [edge_endpoint p n (.inr h')]

private theorem axis_mem_side (p n : ℕ) (hpn : p ≤ n) : ((n : ℝ), 0) ∈ side (p : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpn
  let m := k / 2
  have he : (k : ℝ) = 2 * (m : ℝ) + ((k % 2 : ℕ) : ℝ) := by
    exact_mod_cast (show k = 2 * m + k % 2 by dsimp [m]; omega)
  have ht : ((p + k : ℕ) : ℝ) = start p m ∨ ((p + k : ℕ) : ℝ) = start p m + 1 := by
    have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
    unfold start
    push_cast
    rcases hpar with h | h
    · rw [h, Nat.cast_zero] at he
      exact Or.inl (by linarith)
    · rw [h, Nat.cast_one] at he
      exact Or.inr (by linarith)
  refine arc_subset_side _ m ⟨_, ?_, edge_endpoint _ _ ht⟩
  rcases ht with h | h <;> unfold interval <;> rw [h] <;> constructor <;> linarith

private theorem side_axis (p : ℕ) {z : Plane} (hz : z ∈ side (p : ℝ)) (hzero : z.2 = 0) :
    ∃ n : ℕ, z = ((n : ℝ), 0) := by
  rcases hz with (hz | hz)
  · exact ⟨0, by simpa using (show z = (0, 0) from hz)⟩
  · obtain ⟨n, t, ht, rfl⟩ := mem_iUnion.mp hz
    rcases eq_or_lt_of_le ht.1 with h | h
    · refine ⟨2 * n + p, ?_⟩
      rw [edge_endpoint _ _ (.inl h.symm), ← h]
      simp [start]
    · rcases lt_or_eq_of_le ht.2 with h' | h'
      · exact False.elim ((edge_above _ _ ⟨h, h'⟩).ne' hzero)
      · refine ⟨2 * n + p + 1, ?_⟩
        rw [edge_endpoint _ _ (.inr h'), h']
        simp [start]

private theorem axis_mem_lower (n : ℕ) : ((n : ℝ), 0) ∈ reflect '' side 1 := by
  refine ⟨((n : ℝ), 0), ?_, by simp [reflect]⟩
  cases n with
  | zero => exact Or.inl (by simp)
  | succ n => simpa using axis_mem_side 1 (n + 1) (by omega)

private theorem upper_characterization (z : range ray) : (z : Plane) ∈ side 0 ↔ 0 ≤ z.val.2 := by
  refine ⟨side_nonneg 0, ?_⟩
  have hz : z.val ∈ side 0 ∪ reflect '' side 1 := range_ray.le z.property
  rintro hy
  rcases hz with (hz | ⟨w, hw, he⟩)
  · exact hz
  · have he' : z.val = reflect w := he.symm
    have hw₀ : w.2 = 0 := by
      rw [he'] at hy
      change 0 ≤ -w.2 at hy
      linarith [side_nonneg 1 hw]
    obtain ⟨n, hn⟩ := side_axis 1 (by simpa using hw : w ∈ side ((1 : ℕ) : ℝ)) hw₀
    rw [he', hn]
    simpa [reflect] using axis_mem_side 0 n (Nat.zero_le n)

private theorem lower_characterization (z : range ray) :
    (z : Plane) ∈ reflect '' side 1 ↔ z.val.2 ≤ 0 := by
  constructor
  · rintro ⟨w, hw, he⟩
    rw [← he]
    exact neg_nonpos.mpr (side_nonneg 1 hw)
  · have hz : z.val ∈ side 0 ∪ reflect '' side 1 := range_ray.le z.property
    rintro hy
    rcases hz with (hz | hz)
    · have hz' : z.val.2 = 0 := le_antisymm hy (side_nonneg 0 hz)
      obtain ⟨n, hn⟩ := side_axis 0 (by simpa using hz : z.val ∈ side ((0 : ℕ) : ℝ)) hz'
      rw [hn]
      exact axis_mem_lower n
    · exact hz

private theorem side_sequence (p : ℝ) (hp : 0 ≤ p) {z : Plane} (hz : z ∈ side p) :
    ∃ N : ℕ, ∃ t : ℕ → ℝ, (∀ k, t k ∈ interval p (N + k)) ∧
      Tendsto t atTop atTop ∧
      Tendsto (fun k => edge p (N + k) (t k)) atTop (𝓝 z) := by
  obtain ⟨N, hN⟩ := near_side p hp hz
  have h : ∀ k, ∃ t ∈ interval p (N + k),
      dist (edge p (N + k) t) z < accuracy (N + k) :=
    fun k => hN (N + k) (by omega)
  choose t ht hd using h
  refine ⟨N, t, ht, ?_, ?_⟩
  · apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro k
    have hk := (ht k).1
    change start p (N + k) ≤ t k at hk
    unfold start at hk
    push_cast at hk
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k]
  · apply Metric.tendsto_atTop.2
    intro e he
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 accuracy_tendsto e he
    refine ⟨M, fun k hk => (hd k).trans ?_⟩
    simpa [Real.dist_eq, abs_of_pos (accuracy_pos (N + k))] using hM (N + k) (by omega)

private theorem ray_limits (z : Plane) (hz : z ∈ range ray) :
    ∃ a : ℕ → Ici (0 : ℝ), Tendsto (fun n => (a n : ℝ)) atTop atTop ∧
      Tendsto (ray ∘ a) atTop (𝓝 z) := by
  rw [range_ray] at hz
  rcases hz with (hz | ⟨w, hw, rfl⟩)
  · obtain ⟨N, t, ht, hinf, hconv⟩ := side_sequence 0 (by norm_num) hz
    refine ⟨fun k => ⟨t k, (by unfold start; positivity : 0 ≤ start 0 (N + k)).trans (ht k).1⟩,
      hinf, ?_⟩
    exact hconv.congr (fun k => (glued_even _ (ht k)).symm)
  · obtain ⟨N, t, ht, hinf, hconv⟩ := side_sequence 1 (by norm_num) hw
    refine ⟨fun k => ⟨t k, (by unfold start; positivity : 0 ≤ start 1 (N + k)).trans (ht k).1⟩,
      hinf, ?_⟩
    exact ((reflect_cont.tendsto w).comp hconv).congr (fun k => (glued_odd _ (ht k)).symm)

private theorem connected_in_subtype {s t : Set Plane} (ht : IsConnected t) (hs : t ⊆ s) :
    IsConnected ((Subtype.val : s → Plane) ⁻¹' t) := by
  obtain ⟨x, hx⟩ := ht.nonempty
  refine ⟨⟨⟨x, hs hx⟩, hx⟩, IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  rw [Subtype.image_preimage_coe, inter_eq_right.mpr hs]
  exact ht.isPreconnected

private theorem ray_decomposes :
    ∃ A B : Set (range ray),
      IsClosed A ∧ IsConnected A ∧ A ≠ univ ∧
      IsClosed B ∧ IsConnected B ∧ B ≠ univ ∧ A ∪ B = univ := by
  let A : Set (range ray) := Subtype.val ⁻¹' side 0
  let B : Set (range ray) := Subtype.val ⁻¹' (reflect '' side 1)
  have hA : A = {z | 0 ≤ z.val.2} := Set.ext upper_characterization
  have hB : B = {z | z.val.2 ≤ 0} := Set.ext lower_characterization
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]
    exact isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
  · exact connected_in_subtype (side_connected 0 (by norm_num)) (range_ray ▸ subset_union_left)
  · intro h
    let x : range ray := ⟨glued (3 / 2), ⟨⟨3 / 2, by norm_num⟩, rfl⟩⟩
    have hx : (x : Plane).2 < 0 := by
      change (glued (3 / 2)).2 < 0
      rw [glued_eq 1 (by norm_num)]
      exact piece_neg (n := 1) (by norm_num) (by norm_num)
    have hxA : x ∈ A := h.symm ▸ mem_univ x
    exact hx.not_ge (upper_characterization x |>.mp hxA)
  · rw [hB]
    exact isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const
  · exact connected_in_subtype ((side_connected 1 (by norm_num)).image _
      reflect_cont.continuousOn) (range_ray ▸ subset_union_right)
  · intro h
    let x : range ray := ⟨glued (1 / 2), ⟨⟨1 / 2, by norm_num⟩, rfl⟩⟩
    have hx : 0 < (x : Plane).2 := by
      change 0 < (glued (1 / 2)).2
      rw [glued_eq 0 (by norm_num)]
      exact piece_pos (n := 0) (by norm_num) (by norm_num)
    have hxB : x ∈ B := h.symm ▸ mem_univ x
    exact hx.not_ge (lower_characterization x |>.mp hxB)
  · rw [hA, hB]
    exact eq_univ_of_forall fun z => le_total 0 z.val.2

end

end PlaneRay
end OMA

open OMA.PlaneRay in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418244.main) := by
  intro h
  exact h ray ray_cont ray_inj ray_limits ray_decomposes
