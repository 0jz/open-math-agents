import Mathlib.Algebra.Group.End
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# What justifies the following isomorphism in Cassels' proof of the Cassels–Tate pairing?

Source: https://mathoverflow.net/questions/469695

We state the restriction isomorphism asserted in the question using normalized
continuous inhomogeneous cochains. The coefficient group has the discrete
topology, and the action has open kernel, which expresses continuity of the
action on this finite group. Any choice of additive isomorphism with the
displayed coefficient group transports the action to the one quantified here.

The subgroup contains the kernel of the action, has index prime to q, and
contains the kernel with q-power index. These conditions specify the preimage
of a Sylow q-subgroup of the image of the action. The two clauses express
injectivity and surjectivity on cohomology classes, respectively.
-/

namespace OMA.S_mo_469695

abbrev Coefficients (q : ℕ) := ZMod q × ZMod q

instance coefficientsTopology (q : ℕ) : TopologicalSpace (Coefficients q) := ⊥

def IsTwoCocycle {G A : Type*} [Group G] [AddCommGroup A]
    (action : G →* Multiplicative (AddAut A)) (f : G × G → A) : Prop :=
  (∀ x, f (1, x) = 0 ∧ f (x, 1) = 0) ∧
    ∀ x y z, f (x, y) + f (x * y, z) = (action x).toAdd (f (y, z)) + f (x, y * z)

def IsCohomologous {G A : Type*} [Group G] [AddCommGroup A]
    [TopologicalSpace G] [TopologicalSpace A]
    (action : G →* Multiplicative (AddAut A)) (f g : G × G → A) : Prop :=
  ∃ b : C(G, A), ∀ x y, f (x, y) =
    g (x, y) + ((action x).toAdd (b y) - b (x * y) + b x)

def RestrictionIsIso {G A : Type*} [Group G] [AddCommGroup A]
    [TopologicalSpace G] [TopologicalSpace A]
    (action : G →* Multiplicative (AddAut A)) (H : Subgroup G) : Prop :=
  let actionH := action.comp H.subtype
  (∀ f g : C(G × G, A), IsTwoCocycle action f → IsTwoCocycle action g →
      IsCohomologous actionH (fun p => f (p.1.val, p.2.val))
        (fun p => g (p.1.val, p.2.val)) → IsCohomologous action f g) ∧
    (∀ f : C(H × H, A), IsTwoCocycle actionH f →
      ∃ g : C(G × G, A), IsTwoCocycle action g ∧
        IsCohomologous actionH f (fun p => g (p.1.val, p.2.val)))

theorem main : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K]
    [IsAlgClosure k K] (q : ℕ) [Fact q.Prime]
    (action : (K ≃ₐ[k] K) →* Multiplicative (AddAut (Coefficients q)))
    (H : Subgroup (K ≃ₐ[k] K)),
    IsOpen (action.ker : Set (K ≃ₐ[k] K)) →
    action.ker ≤ H → Nat.Coprime H.index q →
    (∃ n : ℕ, (action.ker.subgroupOf H).index = q ^ n) →
    RestrictionIsIso action H := by sorry

end OMA.S_mo_469695
