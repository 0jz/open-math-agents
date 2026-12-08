import OMAStatements.S_mo_442553
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-442553`: Quasicomponents vs. the inverse limit of discrete quotients

1. **Compact spaces:** On any topological space `X`, `canonical` is continuous by
   `Continuous.quotient_lift` and injective because every clopen set `U` yields a discrete quotient
   `DiscreteQuotient.ofIsClopen hU`. When `X` is compact, the preimages `Q.proj ⁻¹' {a.1 Q}` form
   a downward-directed family of nonempty closed compact sets (directed via `Q₁ ⊓ Q₂`), so
   `IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed` gives surjectivity. Since
   `Quotient (quasicomponentSetoid X)` is compact and `ProDiscrete X` is Hausdorff,
   `Continuous.homeoOfEquivCompactToT2` produces the required homeomorphism.

2. **Failure of surjectivity in general:** On `W = (ℵ₁).ord.ToType` with the order topology, every
   countable sequence has a least upper bound in `W`. Consequently, every discrete quotient `Q` of
   `W` is eventually constant on a tail `Set.Ici α` (otherwise a strictly increasing sequence
   switching `Q`-classes at every step would converge to its supremum `γ`, contradicting openness of
   the fiber of `Q.proj γ`). Collecting these eventual values defines a compatible family
   `a : ProDiscrete W` that cannot equal `pointFamily x` for any `x : W`, as witnessed by the
   clopen discrete quotient `DiscreteQuotient.ofIsClopen` of `Set.Iic x`.
-/

open Set OMA.S_mo_442553
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_442553.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _
    have hcont : Continuous (canonical (X := X)) := by
      unfold canonical
      refine Continuous.quotient_lift ?_ _
      exact Continuous.subtype_mk (continuous_pi fun Q => Q.proj_continuous) _
    have hinj : Function.Injective (canonical (X := X)) := by
      intro q₁ q₂ hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
      apply Quotient.sound
      intro U hU
      let Q : DiscreteQuotient X := DiscreteQuotient.ofIsClopen hU
      have hQ : Q.proj x = Q.proj y := congr_fun (congr_arg Subtype.val hq) Q
      exact Quotient.eq''.mp hQ
    have hsurj : Function.Surjective (canonical (X := X)) := by
      intro a
      let t : DiscreteQuotient X → Set X := fun Q => Q.proj ⁻¹' {a.1 Q}
      have htd : Directed (· ⊇ ·) t := by
        intro Q₁ Q₂
        refine ⟨Q₁ ⊓ Q₂, ?_, ?_⟩
        · intro x hx
          simp only [t, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
          calc Q₁.proj x
              = DiscreteQuotient.ofLE inf_le_left ((Q₁ ⊓ Q₂).proj x) :=
                  (DiscreteQuotient.ofLE_proj inf_le_left x).symm
            _ = DiscreteQuotient.ofLE inf_le_left (a.1 (Q₁ ⊓ Q₂)) := by rw [hx]
            _ = a.1 Q₁ := a.2 (Q₁ ⊓ Q₂) Q₁ inf_le_left
        · intro x hx
          simp only [t, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
          calc Q₂.proj x
              = DiscreteQuotient.ofLE inf_le_right ((Q₁ ⊓ Q₂).proj x) :=
                  (DiscreteQuotient.ofLE_proj inf_le_right x).symm
            _ = DiscreteQuotient.ofLE inf_le_right (a.1 (Q₁ ⊓ Q₂)) := by rw [hx]
            _ = a.1 Q₂ := a.2 (Q₁ ⊓ Q₂) Q₂ inf_le_right
      have htn : ∀ Q : DiscreteQuotient X, (t Q).Nonempty := fun Q => by
        obtain ⟨x, hx⟩ := Q.proj_surjective (a.1 Q)
        exact ⟨x, hx⟩
      have htcl : ∀ Q : DiscreteQuotient X, IsClosed (t Q) :=
        fun Q => Q.isClosed_preimage {a.1 Q}
      have htc : ∀ Q : DiscreteQuotient X, IsCompact (t Q) :=
        fun Q => (htcl Q).isCompact
      obtain ⟨x, hx⟩ :=
        IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn htc htcl
      refine ⟨Quotient.mk (quasicomponentSetoid X) x, ?_⟩
      apply Subtype.ext
      funext Q
      exact Set.mem_singleton_iff.mp (Set.mem_preimage.mp (Set.mem_iInter.mp hx Q))
    exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective canonical ⟨hinj, hsurj⟩), rfl⟩
  · let o : Ordinal.{0} := (ℵ₁ : Cardinal.{0}).ord
    let W : Type := o.ToType
    refine ⟨W, Preorder.topology W, ?_⟩
    let _ : TopologicalSpace W := Preorder.topology W
    have : OrderTopology W := ⟨rfl⟩
    have h0 : (0 : Ordinal.{0}) < o :=
      Cardinal.isRegular_aleph_one.ord_pos
    have hsucc : ∀ α : Ordinal.{0}, α < o → Order.succ α < o := by
      intro α hα
      rw [Cardinal.lt_ord, Order.succ_eq_add_one, Ordinal.card_add_one]
      have hαc : α.card < ℵ₁ := Cardinal.lt_ord.mp hα
      have hαle : α.card ≤ ℵ₀ :=
        not_lt.mp fun h => not_le_of_gt hαc (Cardinal.aleph_one_le_iff.mpr h)
      calc α.card + 1 ≤ ℵ₀ + 1 := add_le_add hαle le_rfl
        _ = ℵ₀ := Cardinal.add_one_eq le_rfl
        _ < ℵ₁ := Cardinal.aleph0_lt_aleph_one
    let succW : W → W := fun x =>
      Ordinal.ToType.mk (o := o)
        ⟨Order.succ (Ordinal.ToType.toOrd (o := o) x).1,
          Set.mem_Iio.mpr (hsucc _ (Set.mem_Iio.mp (Ordinal.ToType.toOrd (o := o) x).2))⟩
    have hgt : ∀ x : W, x < succW x := by
      intro x
      dsimp only [succW]
      rw [← (Ordinal.ToType.mk (o := o)).symm.lt_iff_lt,
        (Ordinal.ToType.mk (o := o)).symm_apply_apply]
      change (Ordinal.ToType.toOrd (o := o) x).1 < Order.succ (Ordinal.ToType.toOrd (o := o) x).1
      exact Order.lt_succ (Ordinal.ToType.toOrd (o := o) x).1
    have hlt_succ_iff : ∀ x y : W, y < succW x ↔ y ≤ x := by
      intro x y
      dsimp only [succW]
      rw [← (Ordinal.ToType.mk (o := o)).symm.lt_iff_lt,
        ← (Ordinal.ToType.mk (o := o)).symm.le_iff_le,
        (Ordinal.ToType.mk (o := o)).symm_apply_apply]
      change (Ordinal.ToType.toOrd (o := o) y).1 < Order.succ (Ordinal.ToType.toOrd (o := o) x).1 ↔
        (Ordinal.ToType.toOrd (o := o) y).1 ≤ (Ordinal.ToType.toOrd (o := o) x).1
      exact Order.lt_succ_iff
    have isClopen_Iic : ∀ x : W, IsClopen (Set.Iic x) := by
      intro x
      refine ⟨isClosed_Iic, ?_⟩
      have hEq : Set.Iic x = Set.Iio (succW x) :=
        Set.ext fun y => (hlt_succ_iff x y).symm
      rw [hEq]
      exact isOpen_Iio
    have hsup : ∀ s : ℕ → W, ∃ γ : W, (∀ n, s n ≤ γ) ∧ ∀ u : W, (∀ n, s n ≤ u) → γ ≤ u := by
      intro s
      let g : ℕ → Ordinal.{0} := fun n => (Ordinal.ToType.toOrd (o := o) (s n)).1
      have hnat : #ℕ < o.cof := by
        dsimp only [o]
        rw [Cardinal.mk_nat, Cardinal.isRegular_aleph_one.cof_ord]
        exact Cardinal.aleph0_lt_aleph_one
      have hlt : (⨆ n, g n) < o :=
        Ordinal.iSup_lt_of_lt_cof hnat fun n => (Ordinal.ToType.toOrd (o := o) (s n)).2
      have hbdd : BddAbove (Set.range g) :=
        ⟨o, by rintro _ ⟨n, rfl⟩; exact le_of_lt (Ordinal.ToType.toOrd (o := o) (s n)).2⟩
      refine ⟨Ordinal.ToType.mk (o := o) ⟨⨆ n, g n, hlt⟩, ?_, ?_⟩
      · intro n
        rw [← (Ordinal.ToType.mk (o := o)).symm.le_iff_le,
          (Ordinal.ToType.mk (o := o)).symm_apply_apply]
        change g n ≤ ⨆ m, g m
        exact le_ciSup hbdd n
      · intro u hu
        rw [← (Ordinal.ToType.mk (o := o)).symm.le_iff_le,
          (Ordinal.ToType.mk (o := o)).symm_apply_apply]
        change (⨆ m, g m) ≤ (Ordinal.ToType.toOrd (o := o) u).1
        exact ciSup_le fun n => (Ordinal.ToType.mk (o := o)).symm.le_iff_le.mpr (hu n)
    have htail : ∀ Q : DiscreteQuotient W, ∃ q : Q, ∃ α : W, ∀ β : W, α ≤ β → Q.proj β = q := by
      intro Q
      by_contra hno
      push Not at hno
      have hstep : ∀ x : W, ∃ y : W, x < y ∧ Q.proj y ≠ Q.proj x := by
        intro x
        obtain ⟨β, hβle, hβne⟩ := hno (Q.proj x) (succW x)
        exact ⟨β, lt_of_lt_of_le (hgt x) hβle, hβne⟩
      let next : W → W := fun x => Classical.choose (hstep x)
      have hnext : ∀ x : W, x < next x ∧ Q.proj (next x) ≠ Q.proj x :=
        fun x => Classical.choose_spec (hstep x)
      let s : ℕ → W := Nat.rec (Ordinal.ToType.mk (o := o) ⟨0, h0⟩) (fun _ cur => next cur)
      have hs_lt : ∀ n : ℕ, s n < s (n + 1) := fun n => (hnext (s n)).1
      have hs_ne : ∀ n : ℕ, Q.proj (s (n + 1)) ≠ Q.proj (s n) := fun n => (hnext (s n)).2
      have hs_mono : Monotone s := monotone_nat_of_le_succ fun n => le_of_lt (hs_lt n)
      obtain ⟨γ, hγ_ub, hγ_lub⟩ := hsup s
      have htend : Filter.Tendsto s Filter.atTop (nhds γ) := by
        rw [tendsto_order]
        refine ⟨?_, ?_⟩
        · intro a ha
          have hex : ∃ n₀ : ℕ, a < s n₀ := by
            classical
            by_contra hle
            push Not at hle
            exact not_le_of_gt ha (hγ_lub a hle)
          obtain ⟨n₀, hn₀⟩ := hex
          exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn => lt_of_lt_of_le hn₀ (hs_mono hn)⟩
        · intro b hb
          exact Filter.Eventually.of_forall fun n => lt_of_le_of_lt (hγ_ub n) hb
      have hopen : Q.proj ⁻¹' {Q.proj γ} ∈ nhds γ :=
        (Q.isOpen_preimage {Q.proj γ}).mem_nhds rfl
      have hev : ∀ᶠ n in Filter.atTop, s n ∈ Q.proj ⁻¹' {Q.proj γ} := htend hopen
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have h1 : Q.proj (s N) = Q.proj γ := hN N le_rfl
      have h2 : Q.proj (s (N + 1)) = Q.proj γ := hN (N + 1) (Nat.le_succ N)
      exact hs_ne N (h2.trans h1.symm)
    let aVal : (Q : DiscreteQuotient W) → Q := fun Q => Classical.choose (htail Q)
    have haVal : ∀ Q : DiscreteQuotient W, ∃ α : W, ∀ β : W, α ≤ β → Q.proj β = aVal Q :=
      fun Q => Classical.choose_spec (htail Q)
    let a : ProDiscrete W :=
      ⟨aVal, by
        intro A B hAB
        obtain ⟨α₁, hα₁⟩ := haVal A
        obtain ⟨α₂, hα₂⟩ := haVal B
        let β : W := max α₁ α₂
        calc DiscreteQuotient.ofLE hAB (aVal A)
            = DiscreteQuotient.ofLE hAB (A.proj β) := by rw [hα₁ β (le_max_left _ _)]
          _ = B.proj β := DiscreteQuotient.ofLE_proj hAB β
          _ = aVal B := hα₂ β (le_max_right _ _)⟩
    intro hsurj
    obtain ⟨q, hq⟩ := hsurj a
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    let Qx : DiscreteQuotient W := DiscreteQuotient.ofIsClopen (isClopen_Iic x)
    have hQx_eq : Qx.proj x = aVal Qx := congr_fun (congr_arg Subtype.val hq) Qx
    obtain ⟨α, hα⟩ := haVal Qx
    let β : W := max α (succW x)
    have hβ_eq : Qx.proj β = Qx.proj x := (hα β (le_max_left _ _)).trans hQx_eq.symm
    have hβ_mem : β ∈ Set.Iic x := (Quotient.eq''.mp hβ_eq).mpr (Set.mem_Iic.mpr le_rfl)
    have hβ_gt : x < β := lt_of_lt_of_le (hgt x) (le_max_right _ _)
    exact not_le_of_gt hβ_gt hβ_mem
