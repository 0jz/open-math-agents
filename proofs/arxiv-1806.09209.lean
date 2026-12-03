import OMAStatements.S_arxiv_1806_09209
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Order.RelClasses
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Quot
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Basic
namespace U3DigraphSmall
open scoped BigOperators
abbrev PairIx (n:ℕ):={p:Fin n × Fin n // p.1 < p.2}
def weight {n k:ℕ} (f:PairIx n→Fin k) (u v:Fin n):ℕ:=
  if h:u < v then (f ⟨(u,v),h⟩).val
  else if h:v < u then (f ⟨(v,u),h⟩).val else 0
def degreeOn {n k:ℕ} (f:PairIx n→Fin k) (s:Finset (Fin n)) (u:Fin n):ℕ:=
  ∑ v ∈ s,weight f u v
def edgeOn {n k:ℕ} (f:PairIx n→Fin k) (s:Finset (Fin n)):ℕ:=
  ∑ u ∈ s,∑ v ∈ s,if u < v then weight f u v else 0
def z1140 {n:ℕ} (f:PairIx n→Fin 2) (s:Finset (Fin n)):ℕ:=
  ∑ v ∈ (s.powersetCard 3).image (fun t=>edgeOn f t),2 ^ v
def z1104 (f:PairIx 5→Fin 2):ℕ:=
  ∑ v ∈ ((Finset.univ:Finset (Fin 5)).powersetCard 4).image (z1140 f),2 ^ v
def degreeMax {n k:ℕ} (f:PairIx n→Fin k):ℕ:=
  (Finset.univ:Finset (Fin n)).sup (degreeOn f Finset.univ)
def simpleFourMax (key:ℕ):ℕ:=
  match key with
  | 1=>0
  | 2=>1
  | 3=>1
  | 4=>2
  | 5=>3
  | 6=>2
  | 7=>2
  | 8=>3
  | 10=>2
  | 12=>3
  | 14=>3
  | _=>0
def z1118:List ℕ:=[34,256,4112,4128,4352,16388,16424,17664,20544,20640,20736]
noncomputable def z1027 {n:ℕ} (G:SimpleGraph (Fin n)):PairIx n→Fin 2:=by
  classical
  exact fun p=>⟨if G.Adj p.val.1 p.val.2 then 1 else 0,by split_ifs <;> decide⟩
theorem pairWeights_decode {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v:Fin n):
    weight (z1027 G) u v=if G.Adj u v then 1 else 0:=by
  classical
  by_cases hlt:u < v
  · simp [weight,hlt,z1027]
  by_cases hgt:v < u
  · simp [weight,hlt,hgt,z1027,G.adj_comm]
  · have he:u=v:=le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
    subst v
    simp [weight]
theorem degree_code {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u:Fin n):
    degreeOn (z1027 G) Finset.univ u=G.degree u:=by
  classical
  simp only [degreeOn,pairWeights_decode]
  simp [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
theorem symmetric_weight_sum {n k:ℕ} (f:PairIx n→Fin k) (s:Finset (Fin n)):
    (∑ u ∈ s,∑ v ∈ s,weight f u v)=2 * edgeOn f s:=by
  have hsym (u v:Fin n):weight f u v=weight f v u:=by
    rcases lt_trichotomy u v with h | h | h
    · simp [weight,h,not_lt_of_gt h]
    · subst v; rfl
    · simp [weight,h,not_lt_of_gt h]
  have hz (u:Fin n):weight f u u=0:=by simp [weight]
  have hpair (u v:Fin n):weight f u v =
      (if u < v then weight f u v else 0) + (if v < u then weight f v u else 0):=by
    rcases lt_trichotomy u v with h | h | h
    · simp [h,not_lt_of_gt h]
    · subst v; simp [hz]
    · simp [h,not_lt_of_gt h,hsym]
  calc
    _=∑ u ∈ s,∑ v ∈ s,
        ((if u < v then weight f u v else 0) + (if v < u then weight f v u else 0)):=by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact hpair u v
    _=edgeOn f s + edgeOn f s:=by
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _=_:=by omega
theorem edge_code {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (s:Finset (Fin n)):
    edgeOn (z1027 G) s=(G.induce (s:Set (Fin n))).edgeFinset.card:=by
  classical
  let H:=G.induce (s:Set (Fin n))
  have hd (u:s):H.degree u=∑ v:s,if G.Adj u.val v.val then 1 else 0:=by
    simp [H,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs:2 * H.edgeFinset.card=∑ u ∈ s,∑ v ∈ s,weight (z1027 G) u v:=by
    rw [← H.sum_degrees_eq_twice_card_edges]
    calc
      (∑ u:s,H.degree u)=∑ u:s,∑ v:s,if G.Adj u.val v.val then 1 else 0:=by
        apply Finset.sum_congr rfl
        intro u _
        exact hd u
      _=∑ u ∈ s,∑ v ∈ s,if G.Adj u v then 1 else 0:=by
        rw [Finset.sum_coe_sort s (fun u=>∑ v:s,if G.Adj u v.val then 1 else 0)]
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_coe_sort s (fun v=>if G.Adj u v then 1 else 0)
      _=_:=by simp only [pairWeights_decode]
  have hw:=symmetric_weight_sum (z1027 G) s
  change edgeOn (z1027 G) s=H.edgeFinset.card
  omega
theorem max_code {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]:
    degreeMax (z1027 G)=G.maxDegree:=by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h=>simp [degreeMax,SimpleGraph.maxDegree]
  | inr h=>
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro v _
      rw [degree_code]
      exact G.degree_le_maxDegree v
    · obtain ⟨v,hv⟩:=G.exists_maximal_degree_vertex
      rw [hv,← degree_code]
      exact Finset.le_sup (Finset.mem_univ v)
end U3DigraphSmall
namespace U3DigraphSmall
def z1001 (k:ℕ):(m:ℕ)→((Fin m→Fin k)→Bool)→Bool
  | 0,f=>f (fun i=>Fin.elim0 i)
  | m + 1,f=>(List.finRange k).all (fun a=>z1001 k m (fun v=>f (Fin.cons a v)))
theorem z1150 (k m:ℕ) (f:(Fin m→Fin k)→Bool)
    (h:z1001 k m f=true) (v:Fin m→Fin k):f v=true:=by
  induction m with
  | zero=>
    have he:v=(fun i=>Fin.elim0 i):=by ext i; exact Fin.elim0 i
    simpa [z1001,he] using h
  | succ m ih=>
    have ha:=List.all_eq_true.mp h (v 0) (by simp)
    have ht:=ih (fun w=>f (Fin.cons (v 0) w)) ha (Fin.tail v)
    simpa using ht
def pairs4:Fin 6→PairIx 4:=
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,2),by decide⟩,⟨(0,3),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩]
def pairIndex4 (p:PairIx 4):Fin 6:=
  ⟨p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2,by
    have h:∀ p:PairIx 4,p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2 < 6:=by decide
    exact h p⟩
def pairEquiv4:PairIx 4 ≃ Fin 6 where
  toFun:=pairIndex4
  invFun:=pairs4
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel
def pairs5:Fin 10→PairIx 5:=
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,2),by decide⟩,⟨(0,3),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩,⟨(0,4),by decide⟩,⟨(1,4),by decide⟩,⟨(2,4),by decide⟩,⟨(3,4),by decide⟩]
def pairIndex5 (p:PairIx 5):Fin 10:=
  ⟨p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2,by
    have h:∀ p:PairIx 5,p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2 < 10:=by decide
    exact h p⟩
def pairEquiv5:PairIx 5 ≃ Fin 10 where
  toFun:=pairIndex5
  invFun:=pairs5
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel
def z1002 (v:Fin 10→Fin 2):Bool:=
  decide ((4≤degreeMax (v ∘ pairEquiv5))↔
    z1104 (v ∘ pairEquiv5) ∈ z1118)
def z1000 (p:ℕ) (v:Fin 3→Fin 2) (i:Fin 10):Fin 2:=
  if h:i.val < 7 then ⟨p / 2 ^ i.val % 2,Nat.mod_lt _ (by decide)⟩
  else v ⟨i.val - 7,by omega⟩
def z1025 (b:ℕ):(m:ℕ)→(Fin m→Fin b)→ℕ
  | 0,_=>0
  | m + 1,v=>(v 0).val + b * z1025 b m (Fin.tail v)
theorem z1139 (b m:ℕ) (hb:0 < b) (v:Fin m→Fin b):
    z1025 b m v < b ^ m:=by
  induction m with
  | zero=>simp [z1025]
  | succ m ih=>
    have h:=ih (Fin.tail v)
    have h0:=(v 0).isLt
    simp only [z1025,pow_succ]
    nlinarith
theorem z1054 (b m:ℕ) (hb:0 < b) (v:Fin m→Fin b) (i:Fin m):
    z1025 b m v / b ^ i.val % b=(v i).val:=by
  induction m with
  | zero=>exact Fin.elim0 i
  | succ m ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [z1025,Nat.mod_eq_of_lt (v 0).isLt,Nat.add_mod]
    · have hdiv:z1025 b (m+1) v / b=z1025 b m (Fin.tail v):=by
        simp [z1025,Nat.add_mul_div_left,Nat.div_eq_of_lt (v 0).isLt,hb]
      calc
        _=(z1025 b (m+1) v / b) / b ^ j.val % b:=by
          change z1025 b (m+1) v / b ^ (j.val+1) % b=_
          rw [Nat.div_div_eq_div_mul,pow_succ']
        _=_:=by rw [hdiv]; exact ih (Fin.tail v) j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk0:
    z1001 2 3 (fun v=>z1002 (z1000 0 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk1:
    z1001 2 3 (fun v=>z1002 (z1000 1 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk2:
    z1001 2 3 (fun v=>z1002 (z1000 2 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk3:
    z1001 2 3 (fun v=>z1002 (z1000 3 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk4:
    z1001 2 3 (fun v=>z1002 (z1000 4 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk5:
    z1001 2 3 (fun v=>z1002 (z1000 5 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk6:
    z1001 2 3 (fun v=>z1002 (z1000 6 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk7:
    z1001 2 3 (fun v=>z1002 (z1000 7 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk8:
    z1001 2 3 (fun v=>z1002 (z1000 8 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk9:
    z1001 2 3 (fun v=>z1002 (z1000 9 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk10:
    z1001 2 3 (fun v=>z1002 (z1000 10 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk11:
    z1001 2 3 (fun v=>z1002 (z1000 11 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk12:
    z1001 2 3 (fun v=>z1002 (z1000 12 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk13:
    z1001 2 3 (fun v=>z1002 (z1000 13 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk14:
    z1001 2 3 (fun v=>z1002 (z1000 14 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk15:
    z1001 2 3 (fun v=>z1002 (z1000 15 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk16:
    z1001 2 3 (fun v=>z1002 (z1000 16 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk17:
    z1001 2 3 (fun v=>z1002 (z1000 17 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk18:
    z1001 2 3 (fun v=>z1002 (z1000 18 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk19:
    z1001 2 3 (fun v=>z1002 (z1000 19 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk20:
    z1001 2 3 (fun v=>z1002 (z1000 20 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk21:
    z1001 2 3 (fun v=>z1002 (z1000 21 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk22:
    z1001 2 3 (fun v=>z1002 (z1000 22 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk23:
    z1001 2 3 (fun v=>z1002 (z1000 23 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk24:
    z1001 2 3 (fun v=>z1002 (z1000 24 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk25:
    z1001 2 3 (fun v=>z1002 (z1000 25 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk26:
    z1001 2 3 (fun v=>z1002 (z1000 26 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk27:
    z1001 2 3 (fun v=>z1002 (z1000 27 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk28:
    z1001 2 3 (fun v=>z1002 (z1000 28 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk29:
    z1001 2 3 (fun v=>z1002 (z1000 29 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk30:
    z1001 2 3 (fun v=>z1002 (z1000 30 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk31:
    z1001 2 3 (fun v=>z1002 (z1000 31 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk32:
    z1001 2 3 (fun v=>z1002 (z1000 32 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk33:
    z1001 2 3 (fun v=>z1002 (z1000 33 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk34:
    z1001 2 3 (fun v=>z1002 (z1000 34 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk35:
    z1001 2 3 (fun v=>z1002 (z1000 35 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk36:
    z1001 2 3 (fun v=>z1002 (z1000 36 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk37:
    z1001 2 3 (fun v=>z1002 (z1000 37 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk38:
    z1001 2 3 (fun v=>z1002 (z1000 38 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk39:
    z1001 2 3 (fun v=>z1002 (z1000 39 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk40:
    z1001 2 3 (fun v=>z1002 (z1000 40 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk41:
    z1001 2 3 (fun v=>z1002 (z1000 41 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk42:
    z1001 2 3 (fun v=>z1002 (z1000 42 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk43:
    z1001 2 3 (fun v=>z1002 (z1000 43 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk44:
    z1001 2 3 (fun v=>z1002 (z1000 44 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk45:
    z1001 2 3 (fun v=>z1002 (z1000 45 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk46:
    z1001 2 3 (fun v=>z1002 (z1000 46 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk47:
    z1001 2 3 (fun v=>z1002 (z1000 47 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk48:
    z1001 2 3 (fun v=>z1002 (z1000 48 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk49:
    z1001 2 3 (fun v=>z1002 (z1000 49 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk50:
    z1001 2 3 (fun v=>z1002 (z1000 50 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk51:
    z1001 2 3 (fun v=>z1002 (z1000 51 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk52:
    z1001 2 3 (fun v=>z1002 (z1000 52 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk53:
    z1001 2 3 (fun v=>z1002 (z1000 53 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk54:
    z1001 2 3 (fun v=>z1002 (z1000 54 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk55:
    z1001 2 3 (fun v=>z1002 (z1000 55 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk56:
    z1001 2 3 (fun v=>z1002 (z1000 56 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk57:
    z1001 2 3 (fun v=>z1002 (z1000 57 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk58:
    z1001 2 3 (fun v=>z1002 (z1000 58 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk59:
    z1001 2 3 (fun v=>z1002 (z1000 59 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk60:
    z1001 2 3 (fun v=>z1002 (z1000 60 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk61:
    z1001 2 3 (fun v=>z1002 (z1000 61 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk62:
    z1001 2 3 (fun v=>z1002 (z1000 62 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk63:
    z1001 2 3 (fun v=>z1002 (z1000 63 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk64:
    z1001 2 3 (fun v=>z1002 (z1000 64 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk65:
    z1001 2 3 (fun v=>z1002 (z1000 65 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk66:
    z1001 2 3 (fun v=>z1002 (z1000 66 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk67:
    z1001 2 3 (fun v=>z1002 (z1000 67 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk68:
    z1001 2 3 (fun v=>z1002 (z1000 68 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk69:
    z1001 2 3 (fun v=>z1002 (z1000 69 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk70:
    z1001 2 3 (fun v=>z1002 (z1000 70 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk71:
    z1001 2 3 (fun v=>z1002 (z1000 71 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk72:
    z1001 2 3 (fun v=>z1002 (z1000 72 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk73:
    z1001 2 3 (fun v=>z1002 (z1000 73 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk74:
    z1001 2 3 (fun v=>z1002 (z1000 74 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk75:
    z1001 2 3 (fun v=>z1002 (z1000 75 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk76:
    z1001 2 3 (fun v=>z1002 (z1000 76 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk77:
    z1001 2 3 (fun v=>z1002 (z1000 77 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk78:
    z1001 2 3 (fun v=>z1002 (z1000 78 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk79:
    z1001 2 3 (fun v=>z1002 (z1000 79 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk80:
    z1001 2 3 (fun v=>z1002 (z1000 80 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk81:
    z1001 2 3 (fun v=>z1002 (z1000 81 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk82:
    z1001 2 3 (fun v=>z1002 (z1000 82 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk83:
    z1001 2 3 (fun v=>z1002 (z1000 83 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk84:
    z1001 2 3 (fun v=>z1002 (z1000 84 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk85:
    z1001 2 3 (fun v=>z1002 (z1000 85 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk86:
    z1001 2 3 (fun v=>z1002 (z1000 86 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk87:
    z1001 2 3 (fun v=>z1002 (z1000 87 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk88:
    z1001 2 3 (fun v=>z1002 (z1000 88 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk89:
    z1001 2 3 (fun v=>z1002 (z1000 89 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk90:
    z1001 2 3 (fun v=>z1002 (z1000 90 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk91:
    z1001 2 3 (fun v=>z1002 (z1000 91 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk92:
    z1001 2 3 (fun v=>z1002 (z1000 92 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk93:
    z1001 2 3 (fun v=>z1002 (z1000 93 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk94:
    z1001 2 3 (fun v=>z1002 (z1000 94 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk95:
    z1001 2 3 (fun v=>z1002 (z1000 95 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk96:
    z1001 2 3 (fun v=>z1002 (z1000 96 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk97:
    z1001 2 3 (fun v=>z1002 (z1000 97 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk98:
    z1001 2 3 (fun v=>z1002 (z1000 98 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk99:
    z1001 2 3 (fun v=>z1002 (z1000 99 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk100:
    z1001 2 3 (fun v=>z1002 (z1000 100 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk101:
    z1001 2 3 (fun v=>z1002 (z1000 101 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk102:
    z1001 2 3 (fun v=>z1002 (z1000 102 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk103:
    z1001 2 3 (fun v=>z1002 (z1000 103 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk104:
    z1001 2 3 (fun v=>z1002 (z1000 104 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk105:
    z1001 2 3 (fun v=>z1002 (z1000 105 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk106:
    z1001 2 3 (fun v=>z1002 (z1000 106 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk107:
    z1001 2 3 (fun v=>z1002 (z1000 107 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk108:
    z1001 2 3 (fun v=>z1002 (z1000 108 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk109:
    z1001 2 3 (fun v=>z1002 (z1000 109 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk110:
    z1001 2 3 (fun v=>z1002 (z1000 110 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk111:
    z1001 2 3 (fun v=>z1002 (z1000 111 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk112:
    z1001 2 3 (fun v=>z1002 (z1000 112 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk113:
    z1001 2 3 (fun v=>z1002 (z1000 113 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk114:
    z1001 2 3 (fun v=>z1002 (z1000 114 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk115:
    z1001 2 3 (fun v=>z1002 (z1000 115 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk116:
    z1001 2 3 (fun v=>z1002 (z1000 116 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk117:
    z1001 2 3 (fun v=>z1002 (z1000 117 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk118:
    z1001 2 3 (fun v=>z1002 (z1000 118 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk119:
    z1001 2 3 (fun v=>z1002 (z1000 119 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk120:
    z1001 2 3 (fun v=>z1002 (z1000 120 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk121:
    z1001 2 3 (fun v=>z1002 (z1000 121 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk122:
    z1001 2 3 (fun v=>z1002 (z1000 122 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk123:
    z1001 2 3 (fun v=>z1002 (z1000 123 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk124:
    z1001 2 3 (fun v=>z1002 (z1000 124 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk125:
    z1001 2 3 (fun v=>z1002 (z1000 125 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk126:
    z1001 2 3 (fun v=>z1002 (z1000 126 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def simple_five_chunk127:
    z1001 2 3 (fun v=>z1002 (z1000 127 v))=true:=by decide +kernel
def simple_five_chunks (p:Fin 128):
    z1001 2 3 (fun v=>z1002 (z1000 p.val v))=true:=by
  fin_cases p
  · exact simple_five_chunk0
  · exact simple_five_chunk1
  · exact simple_five_chunk2
  · exact simple_five_chunk3
  · exact simple_five_chunk4
  · exact simple_five_chunk5
  · exact simple_five_chunk6
  · exact simple_five_chunk7
  · exact simple_five_chunk8
  · exact simple_five_chunk9
  · exact simple_five_chunk10
  · exact simple_five_chunk11
  · exact simple_five_chunk12
  · exact simple_five_chunk13
  · exact simple_five_chunk14
  · exact simple_five_chunk15
  · exact simple_five_chunk16
  · exact simple_five_chunk17
  · exact simple_five_chunk18
  · exact simple_five_chunk19
  · exact simple_five_chunk20
  · exact simple_five_chunk21
  · exact simple_five_chunk22
  · exact simple_five_chunk23
  · exact simple_five_chunk24
  · exact simple_five_chunk25
  · exact simple_five_chunk26
  · exact simple_five_chunk27
  · exact simple_five_chunk28
  · exact simple_five_chunk29
  · exact simple_five_chunk30
  · exact simple_five_chunk31
  · exact simple_five_chunk32
  · exact simple_five_chunk33
  · exact simple_five_chunk34
  · exact simple_five_chunk35
  · exact simple_five_chunk36
  · exact simple_five_chunk37
  · exact simple_five_chunk38
  · exact simple_five_chunk39
  · exact simple_five_chunk40
  · exact simple_five_chunk41
  · exact simple_five_chunk42
  · exact simple_five_chunk43
  · exact simple_five_chunk44
  · exact simple_five_chunk45
  · exact simple_five_chunk46
  · exact simple_five_chunk47
  · exact simple_five_chunk48
  · exact simple_five_chunk49
  · exact simple_five_chunk50
  · exact simple_five_chunk51
  · exact simple_five_chunk52
  · exact simple_five_chunk53
  · exact simple_five_chunk54
  · exact simple_five_chunk55
  · exact simple_five_chunk56
  · exact simple_five_chunk57
  · exact simple_five_chunk58
  · exact simple_five_chunk59
  · exact simple_five_chunk60
  · exact simple_five_chunk61
  · exact simple_five_chunk62
  · exact simple_five_chunk63
  · exact simple_five_chunk64
  · exact simple_five_chunk65
  · exact simple_five_chunk66
  · exact simple_five_chunk67
  · exact simple_five_chunk68
  · exact simple_five_chunk69
  · exact simple_five_chunk70
  · exact simple_five_chunk71
  · exact simple_five_chunk72
  · exact simple_five_chunk73
  · exact simple_five_chunk74
  · exact simple_five_chunk75
  · exact simple_five_chunk76
  · exact simple_five_chunk77
  · exact simple_five_chunk78
  · exact simple_five_chunk79
  · exact simple_five_chunk80
  · exact simple_five_chunk81
  · exact simple_five_chunk82
  · exact simple_five_chunk83
  · exact simple_five_chunk84
  · exact simple_five_chunk85
  · exact simple_five_chunk86
  · exact simple_five_chunk87
  · exact simple_five_chunk88
  · exact simple_five_chunk89
  · exact simple_five_chunk90
  · exact simple_five_chunk91
  · exact simple_five_chunk92
  · exact simple_five_chunk93
  · exact simple_five_chunk94
  · exact simple_five_chunk95
  · exact simple_five_chunk96
  · exact simple_five_chunk97
  · exact simple_five_chunk98
  · exact simple_five_chunk99
  · exact simple_five_chunk100
  · exact simple_five_chunk101
  · exact simple_five_chunk102
  · exact simple_five_chunk103
  · exact simple_five_chunk104
  · exact simple_five_chunk105
  · exact simple_five_chunk106
  · exact simple_five_chunk107
  · exact simple_five_chunk108
  · exact simple_five_chunk109
  · exact simple_five_chunk110
  · exact simple_five_chunk111
  · exact simple_five_chunk112
  · exact simple_five_chunk113
  · exact simple_five_chunk114
  · exact simple_five_chunk115
  · exact simple_five_chunk116
  · exact simple_five_chunk117
  · exact simple_five_chunk118
  · exact simple_five_chunk119
  · exact simple_five_chunk120
  · exact simple_five_chunk121
  · exact simple_five_chunk122
  · exact simple_five_chunk123
  · exact simple_five_chunk124
  · exact simple_five_chunk125
  · exact simple_five_chunk126
  · exact simple_five_chunk127
theorem simple_five_vector (v:Fin 10→Fin 2):z1002 v=true:=by
  let pre:Fin 7→Fin 2:=fun i=>v ⟨i.val,by omega⟩
  let post:Fin 3→Fin 2:=fun i=>v ⟨i.val + 7,by omega⟩
  let p:=z1025 2 7 pre
  have hp:p < 128:=z1139 2 7 (by decide) pre
  have he:z1000 p post=v:=by
    funext i
    unfold z1000
    split_ifs with hi
    · apply Fin.ext
      exact z1054 2 7 (by decide) pre ⟨i.val,hi⟩
    · dsimp [post]
      apply congrArg v
      exact Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_gt hi))
  have h:=z1150 2 3 (fun w=>z1002 (z1000 p w))
    (simple_five_chunks ⟨p,hp⟩) post
  rwa [he] at h
theorem simple_five (f:PairIx 5→Fin 2):
    (4≤degreeMax f)↔z1104 f ∈ z1118:=by
  have h:=simple_five_vector (f ∘ pairEquiv5.symm)
  simpa [z1002,Function.comp_def] using h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
def simple_four:∀ f:PairIx 4→Fin 2,
    degreeMax f=simpleFourMax (z1140 f Finset.univ):=by decide +kernel
end U3DigraphSmall
namespace OMA.S_arxiv_1806_09209
namespace U3Foundation
abbrev classOf (G:FinDigraph):D:=Quot.mk IsIsoRel G
theorem iso_refl (G:FinDigraph):IsIsoRel G G:=⟨Equiv.refl _,fun _ _=>Iff.rfl⟩
theorem iso_symm {G H:FinDigraph} (h:IsIsoRel G H):IsIsoRel H G:=by
  obtain ⟨e,he⟩:=h
  refine ⟨e.symm,fun a b=>?_⟩
  simpa using (he (e.symm a) (e.symm b)).symm
theorem iso_trans {G H K:FinDigraph} (h:IsIsoRel G H) (h':IsIsoRel H K):
    IsIsoRel G K:=by
  obtain ⟨e,he⟩:=h
  obtain ⟨f,hf⟩:=h'
  exact ⟨e.trans f,fun a b=>(he a b).trans (hf (e a) (e b))⟩
theorem iso_equivalence:Equivalence IsIsoRel:=⟨iso_refl,iso_symm,iso_trans⟩
theorem z1020 (G H:FinDigraph):classOf G=classOf H↔IsIsoRel G H:=by
  exact Quot.eq.trans iso_equivalence.eqvGen_iff
theorem iso_size {G H:FinDigraph} (h:IsIsoRel G H):G.1 + 1=H.1 + 1:=by
  obtain ⟨e,_⟩:=h
  simpa using Fintype.card_congr e
def rank:D→ℕ:=Quot.lift (fun G:FinDigraph=>G.1 + 1)
  (fun _ _ h=>iso_size h)
@[simp] theorem z1120 (G:FinDigraph):rank (classOf G)=G.1 + 1:=rfl
theorem rank_pos (x:D):0 < rank x:=by
  induction x using Quot.inductionOn with
  | h G=>exact Nat.succ_pos _
theorem sub_refl (G:FinDigraph):IsSubstructure G G:=
  ⟨id,Function.injective_id,fun _ _=>Iff.rfl⟩
theorem sub_trans {G H K:FinDigraph} (h:IsSubstructure G H)
    (h':IsSubstructure H K):IsSubstructure G K:=by
  obtain ⟨e,hei,he⟩:=h
  obtain ⟨f,hfi,hf⟩:=h'
  exact ⟨f ∘ e,hfi.comp hei,fun a b=>(he a b).trans (hf (e a) (e b))⟩
theorem iso_sub {G H:FinDigraph} (h:IsIsoRel G H):IsSubstructure G H:=by
  obtain ⟨e,he⟩:=h
  exact ⟨e,e.injective,he⟩
theorem sub_class (G H:FinDigraph):SubLE (classOf G) (classOf H)↔IsSubstructure G H:=by
  constructor
  · rintro ⟨G',H',heG,heH,hs⟩
    exact sub_trans (sub_trans (iso_sub (iso_symm ((z1020 G' G).mp heG))) hs)
      (iso_sub ((z1020 H' H).mp heH))
  · intro h
    exact ⟨G,H,rfl,rfl,h⟩
theorem sub_size {G H:FinDigraph} (h:IsSubstructure G H):G.1 + 1≤H.1 + 1:=by
  obtain ⟨f,hf,_⟩:=h
  simpa using Fintype.card_le_of_injective f hf
theorem sub_equal_size {G H:FinDigraph} (h:IsSubstructure G H)
    (hn:G.1 + 1=H.1 + 1):IsIsoRel G H:=by
  classical
  obtain ⟨f,hf,he⟩:=h
  have hb:Function.Bijective f:=(Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simpa using hn⟩
  exact ⟨Equiv.ofBijective f hb,he⟩
theorem sub_rank {x y:D} (h:SubLE x y):rank x≤rank y:=by
  obtain ⟨G,H,rfl,rfl,hs⟩:=h
  exact sub_size hs
theorem sub_rank_eq {x y:D} (h:SubLE x y) (hr:rank x=rank y):x=y:=by
  obtain ⟨G,H,rfl,rfl,hs⟩:=h
  exact (z1020 G H).mpr (sub_equal_size hs hr)
theorem sub_rank_lt {x y:D} (h:SubLE x y) (hne:x≠y):rank x < rank y:=by
  have hle:=sub_rank h
  have hn:rank x≠rank y:=by intro he; exact hne (sub_rank_eq h he)
  omega
theorem relation_refl (x:D):SubLE x x:=by
  induction x using Quot.inductionOn with
  | h G=>exact (sub_class G G).mpr (sub_refl G)
theorem relation_trans {x y z:D} (h:SubLE x y) (h':SubLE y z):SubLE x z:=by
  induction x using Quot.inductionOn with
  | h G=>
    induction y using Quot.inductionOn with
    | h H=>
      induction z using Quot.inductionOn with
      | h K=>exact (sub_class G K).mpr (sub_trans ((sub_class G H).mp h) ((sub_class H K).mp h'))
theorem predecessor (x:D) (hx:1 < rank x):
    ∃ y:D,SubLE y x∧rank y + 1=rank x∧y≠x:=by
  induction x using Quot.inductionOn with
  | h G=>
    rcases G with ⟨n,G⟩
    cases n with
    | zero=>simp [rank] at hx
    | succ n=>
      let H:FinDigraph:=⟨n,⟨fun a b=>G.Adj a.castSucc b.castSucc⟩⟩
      refine ⟨classOf H,(sub_class H ⟨n+1,G⟩).mpr ?_,rfl,?_⟩
      · exact ⟨Fin.castSucc,Fin.castSucc_injective _,fun _ _=>Iff.rfl⟩
      · intro he
        have hr:=congrArg rank he
        change n + 1=n + 1 + 1 at hr
        omega
theorem rank_le_image (φ:SubLE ≃r SubLE) (x:D):rank x≤rank (φ x):=by
  generalize hn:rank x=n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih=>
    by_cases he:n=1
    · have hp:=rank_pos (φ x)
      omega
    have hx:1 < rank x:=by have hp:=rank_pos x; omega
    obtain ⟨y,hyx,hny,hne⟩:=predecessor x hx
    have hly:rank y < n:=by omega
    have hih:=ih (rank y) hly y rfl
    have hmap:SubLE (φ y) (φ x):=φ.map_rel_iff.mpr hyx
    have hne':φ y≠φ x:=fun h=>hne (φ.injective h)
    have hh:=sub_rank_lt hmap hne'
    omega
theorem z1011 (φ:SubLE ≃r SubLE) (x:D):rank (φ x)=rank x:=by
  have h₁:=rank_le_image φ x
  have h₂:=rank_le_image φ.symm (φ x)
  have h₂':rank (φ x)≤rank x:=by simpa using h₂
  exact Nat.le_antisymm h₂' h₁
end U3Foundation
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209
namespace U3Foundation
noncomputable def induced (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (k:ℕ) (hs:s.card=k+1):FinDigraph:=
  ⟨k,⟨fun a b=>G.2.Adj
    ((s.equivFinOfCardEq hs).symm a).val ((s.equivFinOfCardEq hs).symm b).val⟩⟩
theorem induced_sub (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (k:ℕ) (hs:s.card=k+1):IsSubstructure (induced G s k hs) G:=by
  refine ⟨fun v=>((s.equivFinOfCardEq hs).symm v).val,?_,fun _ _=>Iff.rfl⟩
  exact Subtype.val_injective.comp (s.equivFinOfCardEq hs).symm.injective
theorem z1136 {G H:FinDigraph}
    (f:Fin (G.1+1)→Fin (H.1+1)) (hf:Function.Injective f)
    (he:∀ a b,G.2.Adj a b↔H.2.Adj (f a) (f b)):
    ∃ s:Finset (Fin (H.1+1)),∃ hs:s.card=G.1+1,
      IsIsoRel G (induced H s G.1 hs):=by
  classical
  let s:=Finset.univ.image f
  have hs:s.card=G.1+1:=by
    simpa [s] using Finset.card_image_of_injective Finset.univ hf
  let f':Fin (G.1+1)→s:=fun a=>⟨f a,by simp [s]⟩
  have hfb:Function.Bijective f':=by
    refine ⟨fun a b h=>hf (congrArg Subtype.val h),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hv
    exact ⟨a,Subtype.ext ha⟩
  let e:Fin (G.1+1) ≃ Fin (G.1+1):=
    (Equiv.ofBijective f' hfb).trans (s.equivFinOfCardEq hs)
  refine ⟨s,hs,e,?_⟩
  intro a b
  change G.2.Adj a b↔H.2.Adj
    ((s.equivFinOfCardEq hs).symm (e a)).val
    ((s.equivFinOfCardEq hs).symm (e b)).val
  simpa [e,f'] using he a b
theorem z1134 {G H:FinDigraph}:IsSubstructure G H↔
    ∃ s:Finset (Fin (H.1+1)),∃ hs:s.card=G.1+1,
      IsIsoRel G (induced H s G.1 hs):=by
  constructor
  · rintro ⟨f,hf,he⟩
    exact z1136 f hf he
  · rintro ⟨s,hs,hi⟩
    exact sub_trans (iso_sub hi) (induced_sub H s G.1 hs)
end U3Foundation
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209
namespace U3Foundation
noncomputable def deckRaw (k:ℕ) (stat:D→ℕ) (G:FinDigraph):Finset ℕ:=by
  classical
  exact ((Finset.univ:Finset (Fin (G.1+1))).powersetCard (k+1)).biUnion
    (fun s=>if hs:s.card=k+1 then {stat (classOf (induced G s k hs))} else ∅)
theorem mem_deckRaw (k:ℕ) (stat:D→ℕ) (G:FinDigraph) (t:ℕ):
    t ∈ deckRaw k stat G↔∃ y:D,rank y=k+1∧SubLE y (classOf G)∧stat y=t:=by
  classical
  constructor
  · intro ht
    obtain ⟨s,hs,hst⟩:=Finset.mem_biUnion.mp ht
    have hcard:=(Finset.mem_powersetCard.mp hs).2
    have hval:stat (classOf (induced G s k hcard))=t:=by
      simpa [hcard,eq_comm] using hst
    exact ⟨classOf (induced G s k hcard),rfl,
      (sub_class _ _).mpr (induced_sub G s k hcard),hval⟩
  · rintro ⟨y,hy,hsub,hstat⟩
    induction y using Quot.inductionOn with
    | h H=>
      have hn:H.1=k:=by change H.1 + 1=k + 1 at hy; omega
      obtain ⟨s,hs,hiso⟩:=(z1134.mp ((sub_class H G).mp hsub))
      have hcard:s.card=k+1:=by omega
      have heq:classOf H=classOf (induced G s k hcard):=by
        apply (z1020 _ _).mpr
        subst k
        exact hiso
      change t ∈ ((Finset.univ:Finset (Fin (G.1+1))).powersetCard (k+1)).biUnion _
      apply Finset.mem_biUnion.mpr
      refine ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩,?_⟩
      simpa [hcard,← heq,hstat]
theorem deckRaw_iso (k:ℕ) (stat:D→ℕ) {G H:FinDigraph} (h:IsIsoRel G H):
    deckRaw k stat G=deckRaw k stat H:=by
  classical
  ext t
  rw [mem_deckRaw,mem_deckRaw,(z1020 G H).mpr h]
noncomputable def deck (k:ℕ) (stat:D→ℕ):D→Finset ℕ:=
  Quot.lift (deckRaw k stat) (fun _ _ h=>deckRaw_iso k stat h)
theorem mem_deck (k:ℕ) (stat:D→ℕ) (x:D) (t:ℕ):
    t ∈ deck k stat x↔∃ y:D,rank y=k+1∧SubLE y x∧stat y=t:=by
  induction x using Quot.inductionOn with
  | h G=>exact mem_deckRaw k stat G t
theorem deck_image (φ:SubLE ≃r SubLE) (k:ℕ) (stat:D→ℕ)
    (hstat:∀ y,rank y=k+1→stat (φ y)=stat y) (x:D):
    deck k stat (φ x)=deck k stat x:=by
  classical
  ext t
  rw [mem_deck,mem_deck]
  constructor
  · rintro ⟨y,hyr,hyx,hyt⟩
    refine ⟨φ.symm y,?_,by simpa using φ.symm.map_rel_iff.mpr hyx,?_⟩
    · rwa [z1011 φ.symm y]
    · have hy':rank (φ.symm y)=k+1:=by rwa [z1011 φ.symm y]
      have hs:stat y=stat (φ.symm y):=by simpa using hstat (φ.symm y) hy'
      exact hs.symm.trans hyt
  · rintro ⟨y,hyr,hyx,hyt⟩
    exact ⟨φ y,(z1011 φ y).trans hyr,φ.map_rel_iff.mpr hyx,
      (hstat y hyr).trans hyt⟩
noncomputable def deckKey (k:ℕ) (stat:D→ℕ) (x:D):ℕ:=
  ∑ v ∈ deck k stat x,2 ^ v
theorem deckKey_image (φ:SubLE ≃r SubLE) (k:ℕ) (stat:D→ℕ)
    (hstat:∀ y,rank y=k+1→stat (φ y)=stat y) (x:D):
    deckKey k stat (φ x)=deckKey k stat x:=by
  unfold deckKey
  rw [deck_image φ k stat hstat x]
end U3Foundation
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209
namespace U3Foundation
variable {V W:Type} [Fintype V] [Fintype W]
def support (G:Digraph V):SimpleGraph V where
  Adj u v:=u≠v∧(G.Adj u v∨G.Adj v u)
  symm:=⟨by intro u v h; exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless:=⟨by intro v h; exact h.1 rfl⟩
def supportIso (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v↔H.Adj (e u) (e v)):support G ≃g support H where
  toEquiv:=e
  map_rel_iff':=by
    intro u v
    change e u≠e v∧(H.Adj (e u) (e v)∨H.Adj (e v) (e u))↔
      u≠v∧(G.Adj u v∨G.Adj v u)
    rw [e.injective.ne_iff,← he u v,← he v u]
noncomputable def supportEdges (G:Digraph V):ℕ:=by
  classical
  exact (support G).edgeFinset.card
noncomputable def supportMax (G:Digraph V):ℕ:=by
  classical
  exact (support G).maxDegree
noncomputable def supportProfile (G:Digraph V) (d:ℕ):ℕ:=by
  classical
  exact Fintype.card {v:V // (support G).degree v=d}
noncomputable def loopCount (G:Digraph V):ℕ:=by
  classical
  exact Fintype.card {v:V // G.Adj v v}
theorem supportEdges_iso (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v↔H.Adj (e u) (e v)):supportEdges G=supportEdges H:=by
  classical
  exact (supportIso G H e he).card_edgeFinset_eq
theorem supportMax_iso (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v↔H.Adj (e u) (e v)):supportMax G=supportMax H:=by
  classical
  exact (supportIso G H e he).maxDegree_eq
theorem supportProfile_iso (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v↔H.Adj (e u) (e v)) (d:ℕ):
    supportProfile G d=supportProfile H d:=by
  classical
  let f:=supportIso G H e he
  apply Fintype.card_congr
  refine {
    toFun:=fun v=>⟨e v.val,?_⟩
    invFun:=fun v=>⟨e.symm v.val,?_⟩
    left_inv:=?_
    right_inv:=?_ }
  · change (support H).degree (f v.val)=d
    rw [f.degree_eq]
    exact v.property
  · exact (f.symm.degree_eq v.val).trans v.property
  · intro v
    apply Subtype.ext
    exact e.symm_apply_apply v.val
  · intro v
    apply Subtype.ext
    exact e.apply_symm_apply v.val
theorem loopCount_iso (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v↔H.Adj (e u) (e v)):loopCount G=loopCount H:=by
  classical
  apply Fintype.card_congr
  refine {
    toFun:=fun v=>⟨e v.val,?_⟩
    invFun:=fun v=>⟨e.symm v.val,?_⟩
    left_inv:=?_
    right_inv:=?_ }
  · exact (he _ _).mp v.property
  · apply (he _ _).mpr
    simpa using v.property
  · intro v
    apply Subtype.ext
    exact e.symm_apply_apply v.val
  · intro v
    apply Subtype.ext
    exact e.apply_symm_apply v.val
noncomputable def edgesD:D→ℕ:=Quot.lift
  (fun G:FinDigraph=>supportEdges G.2) (by
    rintro G H ⟨e,he⟩
    exact supportEdges_iso _ _ e he)
noncomputable def maxD:D→ℕ:=Quot.lift
  (fun G:FinDigraph=>supportMax G.2) (by
    rintro G H ⟨e,he⟩
    exact supportMax_iso _ _ e he)
noncomputable def profileD (d:ℕ):D→ℕ:=Quot.lift
  (fun G:FinDigraph=>supportProfile G.2 d) (by
    rintro G H ⟨e,he⟩
    exact supportProfile_iso _ _ e he d)
noncomputable def loopsD:D→ℕ:=Quot.lift
  (fun G:FinDigraph=>loopCount G.2) (by
    rintro G H ⟨e,he⟩
    exact loopCount_iso _ _ e he)
theorem degree_witness [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (v:V) (q:ℕ) (hq:q≤G.degree v):
    ∃ s:Finset V,∃ hv:v ∈ s,s.card=q+1∧
      (G.induce (s:Set V)).degree ⟨v,hv⟩=q:=by
  classical
  obtain ⟨t,ht,hcard⟩:=Finset.exists_subset_card_eq hq
  have hvt:v ∉ t:=by
    intro h
    have hh:=ht h
    simpa using hh
  let s:=insert v t
  have hv:v ∈ s:=by simp [s]
  have hs:s.card=q+1:=by simp [s,hvt,hcard]
  refine ⟨s,hv,hs,?_⟩
  have hu:(G.induce (s:Set V)).IsUniversal ⟨v,hv⟩:=by
    intro u hne
    have huv:u.val≠v:=by intro he; apply hne; exact Subtype.ext he.symm
    have hu:u.val ∈ t:=by have h:=u.property; simpa [s,huv] using h
    change G.Adj v u.val
    simpa using ht hu
  have hd:=((G.induce (s:Set V)).degree_eq_card_sub_one ⟨v,hv⟩).mpr hu
  simpa [Fintype.card_coe,hs] using hd
end U3Foundation
namespace U3Foundation
noncomputable def z1089 (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (k:ℕ) (hs:s.card=k+1):
    support (induced G s k hs).2 ≃g (support G.2).induce (s:Set (Fin (G.1+1))) where
  toEquiv:=(s.equivFinOfCardEq hs).symm
  map_rel_iff':=by
    intro u v
    constructor
    · intro h
      refine ⟨?_,h.2⟩
      intro he
      apply h.1
      exact congrArg (fun a=>((s.equivFinOfCardEq hs).symm a).val) he
    · intro h
      refine ⟨?_,h.2⟩
      intro he
      apply h.1
      apply (s.equivFinOfCardEq hs).symm.injective
      exact Subtype.ext he
theorem edges_induced_code (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (k:ℕ) (hs:s.card=k+1):
    edgesD (classOf (induced G s k hs)) =
      U3DigraphSmall.edgeOn (U3DigraphSmall.z1027 (support G.2)) s:=by
  classical
  change supportEdges (induced G s k hs).2=_
  rw [U3DigraphSmall.edge_code]
  exact (z1089 G s k hs).card_edgeFinset_eq
theorem iso_induced_of_embedding_bound {G H:FinDigraph}
    (f:Fin (G.1+1)→Fin (H.1+1)) (hf:Function.Injective f)
    (he:∀ a b,G.2.Adj a b↔H.2.Adj (f a) (f b))
    (S:Finset (Fin (H.1+1))) (hS:∀ a,f a ∈ S):
    ∃ s:Finset (Fin (H.1+1)),s ⊆ S∧∃ hs:s.card=G.1+1,
      IsIsoRel G (induced H s G.1 hs):=by
  classical
  let s:=Finset.univ.image f
  have hs:s.card=G.1+1:=by
    simpa [s] using Finset.card_image_of_injective Finset.univ hf
  let f':Fin (G.1+1)→s:=fun a=>⟨f a,by simp [s]⟩
  have hfb:Function.Bijective f':=by
    refine ⟨fun a b h=>hf (congrArg Subtype.val h),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hv
    exact ⟨a,Subtype.ext ha⟩
  let e:Fin (G.1+1) ≃ Fin (G.1+1):=
    (Equiv.ofBijective f' hfb).trans (s.equivFinOfCardEq hs)
  refine ⟨s,?_,hs,e,?_⟩
  · rintro v hv
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hv
    exact hS a
  · intro a b
    change G.2.Adj a b↔H.2.Adj
      ((s.equivFinOfCardEq hs).symm (e a)).val
      ((s.equivFinOfCardEq hs).symm (e b)).val
    simpa [e,f'] using he a b
theorem z1143 (G:FinDigraph) (s t:Finset (Fin (G.1+1)))
    (l k:ℕ) (hs:s.card=l+1) (ht:t.card=k+1) (hts:t ⊆ s):
    IsSubstructure (induced G t k ht) (induced G s l hs):=by
  let es:=s.equivFinOfCardEq hs
  let et:=t.equivFinOfCardEq ht
  let f:Fin (k+1)→Fin (l+1):=fun a=>es ⟨(et.symm a).val,hts (et.symm a).property⟩
  refine ⟨f,?_,?_⟩
  · intro a b h
    have hval:(et.symm a).val=(et.symm b).val:=
      congrArg (fun z:s=>z.val) (es.injective h)
    exact et.symm.injective (Subtype.ext hval)
  · intro a b
    change G.2.Adj (et.symm a).val (et.symm b).val↔
      G.2.Adj (es.symm (f a)).val (es.symm (f b)).val
    simp [f]
theorem substructure_in_induced {G H:FinDigraph} (s:Finset (Fin (H.1+1)))
    (l:ℕ) (hs:s.card=l+1):IsSubstructure G (induced H s l hs)↔
    ∃ t:Finset (Fin (H.1+1)),t ⊆ s∧∃ ht:t.card=G.1+1,
      IsIsoRel G (induced H t G.1 ht):=by
  constructor
  · rintro ⟨f,hf,he⟩
    let e:=(s.equivFinOfCardEq hs).symm
    let g:Fin (G.1+1)→Fin (H.1+1):=fun a=>(e (f a)).val
    have hgi:Function.Injective g:=Subtype.val_injective.comp (e.injective.comp hf)
    exact iso_induced_of_embedding_bound g hgi he s (fun a=>(e (f a)).property)
  · rintro ⟨t,hts,ht,hiso⟩
    exact sub_trans (iso_sub hiso) (z1143 H s t l G.1 hs ht hts)
noncomputable def keyThree:D→ℕ:=deckKey 2 edgesD
noncomputable def keyFour:D→ℕ:=deckKey 3 keyThree
theorem keyThree_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (x:D):keyThree (φ x)=keyThree x:=by
  apply deckKey_image φ 2 edgesD
  intro y hy
  rw [hf y (by omega)]
theorem keyFour_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (x:D):keyFour (φ x)=keyFour x:=by
  apply deckKey_image φ 3 keyThree
  intro y _
  exact keyThree_image φ hf y
end U3Foundation
namespace U3Foundation
open U3DigraphSmall
theorem deck_edges_induced (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (l k:ℕ) (hs:s.card=l+1):
    deck k edgesD (classOf (induced G s l hs)) =
      (s.powersetCard (k+1)).image (edgeOn (z1027 (support G.2))):=by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨y,hyr,hy,hyz⟩:=(mem_deck k edgesD _ z).mp hz
    induction y using Quot.inductionOn with
    | h H=>
      have hn:H.1=k:=by change H.1+1=k+1 at hyr; omega
      obtain ⟨t,hts,ht,hi⟩:=(substructure_in_induced s l hs).mp ((sub_class _ _).mp hy)
      have hcard:t.card=k+1:=by omega
      have hv:edgesD (classOf H)=edgeOn (z1027 (support G.2)) t:=by
        rw [(z1020 _ _).mpr hi]
        exact edges_induced_code G t H.1 ht
      exact Finset.mem_image.mpr ⟨t,Finset.mem_powersetCard.mpr ⟨hts,hcard⟩,
        hv.symm.trans hyz⟩
  · intro hz
    obtain ⟨t,ht,htz⟩:=Finset.mem_image.mp hz
    obtain ⟨hts,hcard⟩:=Finset.mem_powersetCard.mp ht
    apply (mem_deck k edgesD _ z).mpr
    exact ⟨classOf (induced G t k hcard),rfl,
      (sub_class _ _).mpr (z1143 G s t l k hs hcard hts),
      (edges_induced_code G t k hcard).trans htz⟩
theorem keyThree_induced (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (l:ℕ) (hs:s.card=l+1):
    keyThree (classOf (induced G s l hs))=z1140 (z1027 (support G.2)) s:=by
  classical
  unfold keyThree deckKey
  rw [deck_edges_induced G s l 2 hs]
  rfl
theorem keyThree_class (G:FinDigraph):
    keyThree (classOf G)=z1140 (z1027 (support G.2)) Finset.univ:=by
  classical
  have hs:(Finset.univ:Finset (Fin (G.1+1))).card=G.1+1:=by simp
  have he:classOf (induced G Finset.univ G.1 hs)=classOf G:=
    sub_rank_eq ((sub_class _ _).mpr (induced_sub G Finset.univ G.1 hs)) rfl
  rw [← he]
  exact keyThree_induced G Finset.univ G.1 hs
theorem deckRaw_of_induced_values (G:FinDigraph) (k:ℕ) (stat:D→ℕ)
    (value:Finset (Fin (G.1+1))→ℕ)
    (hv:∀ s (hs:s.card=k+1),stat (classOf (induced G s k hs))=value s):
    deckRaw k stat G=((Finset.univ:Finset (Fin (G.1+1))).powersetCard (k+1)).image value:=by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨s,hs,hsz⟩:=Finset.mem_biUnion.mp hz
    have hcard:=(Finset.mem_powersetCard.mp hs).2
    have hz':value s=z:=by
      have hi:=hv s hcard
      simpa [hcard,hi,eq_comm] using hsz
    exact Finset.mem_image.mpr ⟨s,hs,hz'⟩
  · intro hz
    obtain ⟨s,hs,hsz⟩:=Finset.mem_image.mp hz
    have hcard:=(Finset.mem_powersetCard.mp hs).2
    apply Finset.mem_biUnion.mpr
    refine ⟨s,hs,?_⟩
    simpa [hcard,hv s hcard,hsz]
theorem keyFour_class (G:FinDigraph):keyFour (classOf G) =
    ∑ v ∈ ((Finset.univ:Finset (Fin (G.1+1))).powersetCard 4).image
      (z1140 (z1027 (support G.2))),2 ^ v:=by
  classical
  unfold keyFour deckKey
  change (∑ v ∈ deckRaw 3 keyThree G,2 ^ v)=_
  rw [deckRaw_of_induced_values G 3 keyThree (z1140 (z1027 (support G.2)))
    (fun s hs=>keyThree_induced G s 3 hs)]
end U3Foundation
namespace U3Foundation
open U3DigraphSmall
theorem max_mono {x y:D} (h:SubLE x y):maxD x≤maxD y:=by
  classical
  obtain ⟨G,H,rfl,rfl,f,hf,he⟩:=h
  let c:SimpleGraph.Copy (support G.2) (support H.2):={
    toHom:={
      toFun:=f
      map_rel':=by
        intro u v h
        exact ⟨fun h'=>h.1 (hf h'),h.2.imp (he _ _).mp (he _ _).mp⟩ }
    injective':=hf }
  exact c.maxDegree_mono
theorem max_witness (x:D) (q:ℕ):q≤maxD x↔
    ∃ y:D,rank y=q+1∧SubLE y x∧q≤maxD y:=by
  classical
  constructor
  · intro hq
    induction x using Quot.inductionOn with
    | h G=>
      obtain ⟨v,hv⟩:=(support G.2).exists_maximal_degree_vertex
      have hqv:q≤(support G.2).degree v:=by simpa only [maxD,supportMax,Quot.lift_mk,hv] using hq
      obtain ⟨s,hvs,hs,hd⟩:=degree_witness (support G.2) v q hqv
      refine ⟨classOf (induced G s q hs),rfl,(sub_class _ _).mpr (induced_sub G s q hs),?_⟩
      have hi:=z1089 G s q hs
      change q≤(support (induced G s q hs).2).maxDegree
      rw [hi.maxDegree_eq]
      rw [← hd]
      exact ((support G.2).induce (s:Set _)).degree_le_maxDegree _
  · rintro ⟨y,_,hy,hq⟩
    exact hq.trans (max_mono hy)
theorem max_four_formula (x:D) (hx:rank x=4):
    maxD x=simpleFourMax (keyThree x):=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    rcases G with ⟨n,G⟩
    have hn:n=3:=by change n+1=4 at hx; omega
    subst n
    have hm:=max_code (support G)
    have hc:=simple_four (z1027 (support G))
    have hk:=keyThree_class (⟨3,G⟩:FinDigraph)
    exact hm.symm.trans (hc.trans (congrArg simpleFourMax hk.symm))
theorem max_five_formula (x:D) (hx:rank x=5):
    (4≤maxD x)↔keyFour x ∈ z1118:=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    rcases G with ⟨n,G⟩
    have hn:n=4:=by change n+1=5 at hx; omega
    subst n
    have hm:=max_code (support G)
    have hc:=simple_five (z1027 (support G))
    have hk:keyFour (classOf (⟨4,G⟩:FinDigraph))=z1104 (z1027 (support G)):=
      keyFour_class (⟨4,G⟩:FinDigraph)
    exact (Iff.of_eq (congrArg (fun z:ℕ=>4≤z) hm.symm)).trans
      (hc.trans (Iff.of_eq (congrArg (fun z:ℕ=>z ∈ z1118) hk.symm)))
theorem max_four_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (y:D) (hy:rank y=4):maxD (φ y)=maxD y:=by
  rw [max_four_formula _ ((z1011 φ y).trans hy),max_four_formula _ hy,keyThree_image φ hf]
theorem max_five_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (y:D) (hy:rank y=5):
    (4≤maxD (φ y))↔4≤maxD y:=by
  rw [max_five_formula _ ((z1011 φ y).trans hy),max_five_formula _ hy,keyFour_image φ hf]
theorem max_threshold_image (φ:SubLE ≃r SubLE) (q:ℕ)
    (hloc:∀ y,rank y=q+1→((q≤maxD (φ y))↔q≤maxD y)) (x:D):
    (q≤maxD (φ x))↔q≤maxD x:=by
  constructor
  · intro hx
    obtain ⟨y,hyr,hy,hq⟩:=(max_witness (φ x) q).mp hx
    have hzr:rank (φ.symm y)=q+1:=(z1011 φ.symm y).trans hyr
    have hzq:q≤maxD (φ.symm y):=(hloc (φ.symm y) hzr).mp (by simpa using hq)
    have hz:SubLE (φ.symm y) x:=by simpa using φ.symm.map_rel_iff.mpr hy
    exact hzq.trans (max_mono hz)
  · intro hx
    obtain ⟨y,hyr,hy,hq⟩:=(max_witness x q).mp hx
    have hyq:q≤maxD (φ y):=(hloc y hyr).mpr hq
    exact hyq.trans (max_mono (φ.map_rel_iff.mpr hy))
theorem z1069 (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (x:D) (q:Fin 4):
    (q.val+1≤maxD (φ x))↔q.val+1≤maxD x:=by
  apply max_threshold_image φ (q.val+1)
  intro y hy
  fin_cases q <;> dsimp at hy ⊢
  · rw [hf y (by omega)]
  · rw [hf y (by omega)]
  · rw [max_four_image φ hf y (by simpa using hy)]
  · exact max_five_image φ hf y (by simpa using hy)
theorem cubic_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (x:D):maxD (φ x)≤3↔maxD x≤3:=by
  have h:=z1069 φ hf x 3
  omega
theorem cubic_max_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (x:D) (hx:maxD x≤3):maxD (φ x)=maxD x:=by
  have hb:=(cubic_image φ hf x).mpr hx
  have h1:=z1069 φ hf x 0
  have h2:=z1069 φ hf x 1
  have h3:=z1069 φ hf x 2
  omega
end U3Foundation
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209
namespace U3Foundation
noncomputable def z1090 (G:Digraph (Fin (n+1))) (v:Fin (n+1)):ℕ:=by
  classical
  exact (support G).degree v
noncomputable def z1035 (G:FinDigraph) (v:Fin (G.1+1)) (hn:1≤G.1):D:=
  classOf (induced G (Finset.univ.erase v) (G.1-1) (by simp; omega))
theorem deleted_sub (G:FinDigraph) (v:Fin (G.1+1)) (hn:1≤G.1):
    SubLE (z1035 G v hn) (classOf G):=
  (sub_class _ _).mpr (induced_sub _ _ _ _)
theorem deleted_rank (G:FinDigraph) (v:Fin (G.1+1)) (hn:1≤G.1):
    rank (z1035 G v hn) + 1=rank (classOf G):=by
  change G.1-1+1+1=G.1+1
  omega
theorem deleted_edges (G:FinDigraph) (v:Fin (G.1+1)) (hn:1≤G.1):
    edgesD (z1035 G v hn) + z1090 G.2 v=edgesD (classOf G):=by
  classical
  unfold z1035 z1090
  rw [edges_induced_code,U3DigraphSmall.edge_code]
  have hs:((Finset.univ.erase v:Finset (Fin (G.1+1))):Set (Fin (G.1+1)))={v}ᶜ:=by
    ext u
    simp
  let e:(support G.2).induce (↑(Finset.univ.erase v):Set (Fin (G.1+1))) ≃g
      (support G.2).induce ({v}ᶜ:Set (Fin (G.1+1))):={
    toEquiv:=Equiv.setCongr hs
    map_rel_iff':=by intro a b; rfl }
  calc
    _=((support G.2).induce ({v}ᶜ:Set (Fin (G.1+1)))).edgeFinset.card + (support G.2).degree v:=
      congrArg (fun z=>z + (support G.2).degree v) e.card_edgeFinset_eq
    _=(support G.2).edgeFinset.card - (support G.2).degree v + (support G.2).degree v:=by
      rw [(support G.2).card_edgeFinset_induce_compl_singleton,
        (support G.2).card_edgeFinset_deleteIncidenceSet]
    _=(support G.2).edgeFinset.card:=Nat.sub_add_cancel ((support G.2).degree_le_card_edgeFinset v)
    _=edgesD (classOf G):=rfl
theorem induced_class_congr (G:FinDigraph) (s t:Finset (Fin (G.1+1)))
    (k l:ℕ) (hs:s.card=k+1) (ht:t.card=l+1) (hst:s=t) (hkl:k=l):
    classOf (induced G s k hs)=classOf (induced G t l ht):=by
  subst t
  subst l
  rfl
theorem z1132 (G:FinDigraph) (hn:1≤G.1) (y:D)
    (hy:SubLE y (classOf G)) (hr:rank y + 1=rank (classOf G)):
    ∃ v:Fin (G.1+1),y=z1035 G v hn:=by
  classical
  induction y using Quot.inductionOn with
  | h H=>
    have hsize:H.1+1=G.1:=by change H.1+1+1=G.1+1 at hr; omega
    obtain ⟨s,hs,hi⟩:=z1134.mp ((sub_class _ _).mp hy)
    have hlt:s.card < (Finset.univ:Finset (Fin (G.1+1))).card:=by simp; omega
    obtain ⟨v,_,hvs⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
    have he:s=Finset.univ.erase v:=by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        have huv:u≠v:=by intro he; subst u; exact hvs hu
        simp [huv]
      · simp only [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin]
        omega
    refine ⟨v,?_⟩
    have hclass:=(z1020 _ _).mpr hi
    have hindex:H.1=G.1-1:=by omega
    exact hclass.trans (induced_class_congr G s (Finset.univ.erase v) H.1 (G.1-1) hs _ he hindex)
theorem card_edge_bound {x y:D} (hy:SubLE y x) (hr:rank y + 1=rank x):
    edgesD x≤edgesD y + maxD x:=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    have hn:1≤G.1:=by have hp:=rank_pos y; change rank y+1=G.1+1 at hr; omega
    obtain ⟨v,rfl⟩:=z1132 G hn y hy hr
    have he:=deleted_edges G v hn
    have hm:=(support G.2).degree_le_maxDegree v
    change z1090 G.2 v≤maxD (classOf G) at hm
    exact he.symm.trans_le (Nat.add_le_add_left hm _)
theorem exists_max_deletion (x:D) (hx:1 < rank x):
    ∃ y:D,SubLE y x∧rank y+1=rank x∧edgesD x=edgesD y + maxD x:=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    have hn:1≤G.1:=by change 1 < G.1+1 at hx; omega
    obtain ⟨v,hv⟩:=(support G.2).exists_maximal_degree_vertex
    refine ⟨z1035 G v hn,deleted_sub G v hn,deleted_rank G v hn,?_⟩
    have he:=deleted_edges G v hn
    change maxD (classOf G)=z1090 G.2 v at hv
    exact he.symm.trans (congrArg (fun z=>edgesD (z1035 G v hn) + z) hv.symm)
end U3Foundation
namespace U3Foundation
theorem edges_image_of_max (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y)
    (hm:∀ y,maxD y≤3→maxD (φ y)=maxD y) (x:D) (hx:maxD x≤3):
    edgesD (φ x)=edgesD x:=by
  generalize hr:rank x=n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih=>
    by_cases hs:rank x≤3
    · rw [hf x hs]
    have hbig:1 < rank x:=by omega
    have hmax:=hm x hx
    apply Nat.le_antisymm
    · obtain ⟨y,hy,hyr,hey⟩:=exists_max_deletion x hbig
      have hym:maxD y≤3:=(max_mono hy).trans hx
      have hylt:rank y < n:=by omega
      have hie:=ih (rank y) hylt y hym rfl
      have hr':rank (φ y)+1=rank (φ x):=by rwa [z1011 φ y,z1011 φ x]
      have hbe:=card_edge_bound (φ.map_rel_iff.mpr hy) hr'
      rw [hie,hmax] at hbe
      omega
    · have hphi:1 < rank (φ x):=by rwa [z1011 φ x]
      obtain ⟨y,hy,hyr,hey⟩:=exists_max_deletion (φ x) hphi
      let z:=φ.symm y
      have hz:SubLE z x:=by simpa [z] using φ.symm.map_rel_iff.mpr hy
      have hzr:rank z+1=rank x:=by simpa [z,z1011] using hyr
      have hzm:maxD z≤3:=(max_mono hz).trans hx
      have hzlt:rank z < n:=by omega
      have hie:=ih (rank z) hzlt z hzm rfl
      have hye:edgesD y=edgesD z:=by simpa [z] using hie
      have hbe:=card_edge_bound hz hzr
      rw [hye,hmax] at hey
      omega
end U3Foundation
end OMA.S_arxiv_1806_09209
namespace U3DigraphProfiles
abbrev Profile:=Fin 4→ℤ
def shift:Profile:=![0,1,-2,1]
def leafDelta:Fin 3→Profile:=
  ![![1,-2,0,0],![0,0,-1,0],![0,-1,1,-1]]
def z1044:Fin 3→Profile:=
  ![![2,-2,-1,0],![1,0,-2,0],![1,-1,0,-1]]
def z1030:Fin 4→Profile:=
  ![![1,0,-2,0],![0,1,-1,-1],![0,2,-3,0],![0,0,1,-2]]
theorem shift_form (c d:Profile) (hc:c 0=0) (hd:d 0=0)
    (hn:c 0 + c 1 + c 2 + c 3=d 0 + d 1 + d 2 + d 3)
    (he:c 1 + 2 * c 2 + 3 * c 3=d 1 + 2 * d 2 + 3 * d 3):
    d=c + (d 3 - c 3) • shift:=by
  funext i
  fin_cases i <;> simp [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> omega
theorem leaf_delta_rigidity (i j:Fin 3) (t:ℤ) (ht:0 < t)
    (h:leafDelta i=t • shift + leafDelta j):
    t=1∧i=1∧j=2:=by
  have h0:=congrFun h (0:Fin 4)
  have h1:=congrFun h (1:Fin 4)
  have h2:=congrFun h (2:Fin 4)
  have h3:=congrFun h (3:Fin 4)
  have htone:t=1:=by
    fin_cases i <;> fin_cases j <;>
      norm_num [leafDelta,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at * <;> omega
  have hk:∀ i j:Fin 3,leafDelta i=shift + leafDelta j→i=1∧j=2:=by
    decide
  exact ⟨htone,hk i j (by simpa [htone] using h)⟩
theorem degree_two_obstruction (i:Fin 3) (j:Fin 4):
    z1044 i≠shift + z1030 j:=by
  intro h
  have h0:=congrFun h (0:Fin 4)
  have h1:=congrFun h (1:Fin 4)
  have h2:=congrFun h (2:Fin 4)
  have h3:=congrFun h (3:Fin 4)
  fin_cases i <;> fin_cases j <;>
    norm_num [z1044,z1030,shift,Pi.add_apply] at *
structure LocalProfileSystem where
  Vertex:Type
  degree:Vertex→ℕ
  c:Profile
  cut:Vertex→Profile
  zero_iff:∀ i:Fin 4,c i=0↔∀ v,degree v≠i.val
  cut_zero:∀ v,degree v=0→cut v=c - ![1,0,0,0]
  leafKind:(v:Vertex)→degree v=1→Fin 3
  cut_leaf:∀ v (h:degree v=1),cut v=c + leafDelta (leafKind v h)
  leaf_two:∀ v (h:degree v=1),leafKind v h=1→
    ∃ w,degree w=2∧∃ i:Fin 3,cut w=c + z1044 i
  cut_two_no_leaf:(∀ v (h:degree v=1),leafKind v h=2)→
    ∀ w,degree w=2→∃ i:Fin 4,cut w=c + z1030 i
def DeckMatch (G H:LocalProfileSystem):Prop:=
  ∀ v:G.Vertex,∃ w:H.Vertex,G.degree v=H.degree w∧G.cut v=H.cut w
theorem profile_cannot_increase (G H:LocalProfileSystem)
    (hn:G.c 0 + G.c 1 + G.c 2 + G.c 3=H.c 0 + H.c 1 + H.c 2 + H.c 3)
    (he:G.c 1 + 2 * G.c 2 + 3 * G.c 3=H.c 1 + 2 * H.c 2 + 3 * H.c 3)
    (hG0:G.c 0=0) (hH0:H.c 0=0)
    (hGH:DeckMatch G H) (hHG:DeckMatch H G)
    (hlt:G.c 3 < H.c 3):False:=by
  let t:ℤ:=H.c 3 - G.c 3
  have ht:0 < t:=by dsimp [t]; omega
  have hform:H.c=G.c + t • shift:=shift_form G.c H.c hG0 hH0 hn he
  have some_leaf:∃ v:G.Vertex,G.degree v=1:=by
    by_contra hno
    have hG1:G.c 1=0:=(G.zero_iff 1).mpr (by simpa using hno)
    have hH1:H.c 1=0:=(H.zero_iff 1).mpr (by
      intro w hw
      obtain ⟨v,hv,_⟩:=hHG w
      exact hno ⟨v,hv.symm.trans hw⟩)
    have hh:=congrFun hform (1:Fin 4)
    norm_num [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hG1,hH1] at hh
    omega
  have leaf_equation (v:G.Vertex) (hv:G.degree v=1)
      (w:H.Vertex) (hw:H.degree w=1) (hc:G.cut v=H.cut w):
      leafDelta (G.leafKind v hv)=t • shift + leafDelta (H.leafKind w hw):=by
    rw [G.cut_leaf v hv,H.cut_leaf w hw,hform] at hc
    exact add_left_cancel (by simpa only [add_assoc] using hc)
  obtain ⟨v,hv⟩:=some_leaf
  obtain ⟨w,hd,hc⟩:=hGH v
  have hw:H.degree w=1:=hd.symm.trans hv
  obtain ⟨htone,hkindG,_⟩:=leaf_delta_rigidity _ _ t ht (leaf_equation v hv w hw hc)
  have allH:∀ w (hw:H.degree w=1),H.leafKind w hw=2:=by
    intro w hw
    obtain ⟨v,hd,hc⟩:=hHG w
    have hv:G.degree v=1:=hd.symm.trans hw
    exact (leaf_delta_rigidity _ _ t ht (leaf_equation v hv w hw hc.symm)).2.2
  obtain ⟨v2,hv2,i,hvi⟩:=G.leaf_two v hv hkindG
  obtain ⟨w2,hd2,hc2⟩:=hGH v2
  have hw2:H.degree w2=2:=hd2.symm.trans hv2
  obtain ⟨j,hwj⟩:=H.cut_two_no_leaf allH w2 hw2
  have hdel:z1044 i=shift + z1030 j:=by
    rw [hvi,hwj,hform,htone,one_smul] at hc2
    exact add_left_cancel (by simpa only [add_assoc] using hc2)
  exact degree_two_obstruction i j hdel
theorem profile_system_reconstruction (G H:LocalProfileSystem)
    (hn:G.c 0 + G.c 1 + G.c 2 + G.c 3=H.c 0 + H.c 1 + H.c 2 + H.c 3)
    (he:G.c 1 + 2 * G.c 2 + 3 * G.c 3=H.c 1 + 2 * H.c 2 + 3 * H.c 3)
    (hGH:DeckMatch G H) (hHG:DeckMatch H G):G.c=H.c:=by
  classical
  by_cases hzG:∃ v:G.Vertex,G.degree v=0
  · obtain ⟨v,hv⟩:=hzG
    obtain ⟨w,hd,hc⟩:=hGH v
    rw [G.cut_zero v hv,H.cut_zero w (hd.symm.trans hv)] at hc
    exact sub_left_inj.mp hc
  by_cases hzH:∃ w:H.Vertex,H.degree w=0
  · obtain ⟨w,hw⟩:=hzH
    obtain ⟨v,hd,hc⟩:=hHG w
    exact False.elim (hzG ⟨v,hd.symm.trans hw⟩)
  have hG0:G.c 0=0:=(G.zero_iff 0).mpr (by simpa using hzG)
  have hH0:H.c 0=0:=(H.zero_iff 0).mpr (by simpa using hzH)
  have h3:G.c 3=H.c 3:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact profile_cannot_increase G H hn he hG0 hH0 hGH hHG h
    · exact profile_cannot_increase H G hn.symm he.symm hH0 hG0 hHG hGH h
  have hform:=shift_form G.c H.c hG0 hH0 hn he
  simpa [h3] using hform.symm
open scoped BigOperators
structure WeightedGraph (V:Type) [Fintype V] where
  weight:V→V→ℕ
  symm:∀ u v,weight u v=weight v u
  self_zero:∀ v,weight v v=0
  bound:∀ v,∑ u,weight v u≤3
namespace WeightedGraph
variable {V:Type} [Fintype V] [DecidableEq V] (G:WeightedGraph V)
def degree (v:V):ℕ:=∑ u,G.weight v u
def counts:Profile:=fun i=>∑ v,if G.degree v=i.val then (1:ℤ) else 0
def deleted (v:V):Profile:=fun i=>
  ∑ u ∈ Finset.univ.erase v,
    if G.degree u - G.weight v u=i.val then (1:ℤ) else 0
theorem degree_le (v:V):G.degree v≤3:=G.bound v
theorem weight_le_degree (u v:V):G.weight u v≤G.degree u:=by
  exact Finset.single_le_sum (fun i _=>Nat.zero_le (G.weight u i)) (Finset.mem_univ v)
theorem z1068 (u v:V):G.weight u v≤G.degree v:=by
  rw [G.symm u v]
  exact G.weight_le_degree v u
theorem nat_sum_one (s:Finset V) (f:V→ℕ) (h:∑ u ∈ s,f u=1):
    ∃ v ∈ s,f v=1∧∀ u ∈ s,u≠v→f u=0:=by
  classical
  have ex:∃ v ∈ s,f v≠0:=by
    by_contra! hz
    have he:∑ u ∈ s,f u=0:=Finset.sum_eq_zero hz
    omega
  obtain ⟨v,hv,hn⟩:=ex
  have hvle:f v≤∑ u ∈ s,f u:=
    Finset.single_le_sum (fun i _=>Nat.zero_le (f i)) hv
  have hvone:f v=1:=by omega
  refine ⟨v,hv,hvone,?_⟩
  intro u hu hne
  have herase:∑ u ∈ s.erase v,f u=0:=by
    have he:=Finset.sum_erase_add s f hv
    omega
  have hule:f u≤∑ x ∈ s.erase v,f x:=
    Finset.single_le_sum (fun i _=>Nat.zero_le (f i)) (by simp [hu,hne])
  omega
theorem leaf_neighbor (v:V) (hv:G.degree v=1):
    ∃ u,u≠v∧G.weight v u=1∧∀ w,w≠u→G.weight v w=0:=by
  obtain ⟨u,_,hu,hh⟩:=nat_sum_one (Finset.univ:Finset V) (G.weight v) hv
  refine ⟨u,?_,hu,?_⟩
  · intro he
    subst u
    have hz:=G.self_zero v
    omega
  · intro w hw
    exact hh w (Finset.mem_univ w) hw
theorem deleted_zero (v:V) (hv:G.degree v=0):
    G.deleted v=G.counts - ![1,0,0,0]:=by
  have hz:∀ u,G.weight v u=0:=by
    intro u
    have hle:=G.weight_le_degree v u
    omega
  funext i
  have he:=Finset.sum_erase_add (Finset.univ:Finset V)
    (fun u=>if G.degree u=i.val then (1:ℤ) else 0) (Finset.mem_univ v)
  have ei:(![1,0,0,0]:Profile) i=if 0=i.val then 1 else 0:=by
    fin_cases i <;> rfl
  change (∑ u ∈ Finset.univ.erase v,
    if G.degree u - G.weight v u=i.val then (1:ℤ) else 0) =
    (∑ u,if G.degree u=i.val then (1:ℤ) else 0) - (![1,0,0,0]:Profile) i
  simp only [hz,Nat.sub_zero,ei]
  simp only [hv] at he
  linarith
def mark (d:ℕ):Profile:=fun i=>if d=i.val then 1 else 0
theorem deleted_update (v:V) (s:Finset V) (hv:v ∉ s)
    (hz:∀ u,u ∉ s→G.weight v u=0):
    G.deleted v=G.counts - mark (G.degree v) +
      ∑ u ∈ s,(mark (G.degree u - G.weight v u) - mark (G.degree u)):=by
  classical
  have hs:s ⊆ Finset.univ.erase v:=by
    intro u hu
    have hne:u≠v:=by intro he; subst u; exact hv hu
    simpa [hne]
  have hnew:G.deleted v=∑ u ∈ Finset.univ.erase v,
      mark (G.degree u - G.weight v u):=by
    ext i
    simp only [deleted,mark,Finset.sum_apply]
  have hold:(∑ u ∈ Finset.univ.erase v,mark (G.degree u)) =
      G.counts - mark (G.degree v):=by
    apply (eq_sub_iff_add_eq).mpr
    have he:=Finset.sum_erase_add (Finset.univ:Finset V)
      (fun u=>mark (G.degree u)) (Finset.mem_univ v)
    ext i
    have hi:=congrFun he i
    simpa [counts,mark,Finset.sum_apply,Pi.add_apply] using hi
  have hdiff:(∑ u ∈ Finset.univ.erase v,
      (mark (G.degree u - G.weight v u) - mark (G.degree u))) =
      ∑ u ∈ s,(mark (G.degree u - G.weight v u) - mark (G.degree u)):=by
    symm
    apply Finset.sum_subset hs
    intro u hu hnot
    simp [hz u hnot]
  rw [hnew,← hold,← hdiff,Finset.sum_sub_distrib]
  abel
noncomputable def z1083 (v:V) (hv:G.degree v=1):V:=
  Classical.choose (G.leaf_neighbor v hv)
theorem z1127 (v:V) (hv:G.degree v=1):
    G.z1083 v hv≠v∧G.weight v (G.z1083 v hv)=1∧
      ∀ w,w≠G.z1083 v hv→G.weight v w=0:=
  Classical.choose_spec (G.leaf_neighbor v hv)
noncomputable def leafKind (v:V) (hv:G.degree v=1):Fin 3:=
  ⟨G.degree (G.z1083 v hv) - 1,by
    have hd:=G.degree_le (G.z1083 v hv)
    omega⟩
theorem leafKind_degree (v:V) (hv:G.degree v=1):
    G.degree (G.z1083 v hv)=(G.leafKind v hv).val + 1:=by
  have hle:=G.z1068 v (G.z1083 v hv)
  have hw:=(G.z1127 v hv).2.1
  simp only [leafKind]
  omega
theorem deleted_leaf (v:V) (hv:G.degree v=1):
    G.deleted v=G.counts + leafDelta (G.leafKind v hv):=by
  have hp:=G.z1127 v hv
  have hdel:=G.deleted_update v {G.z1083 v hv} (by simpa using hp.1.symm)
    (by intro u hu; exact hp.2.2 u (by simpa using hu))
  simp only [Finset.sum_singleton,hp.2.1] at hdel
  have hd:=G.leafKind_degree v hv
  generalize hi:G.leafKind v hv=i at *
  rw [hv] at hdel
  fin_cases i <;>
    (norm_num at hd;
     rw [hd] at hdel;
     ext j;
     have hj:=congrFun hdel j;
     fin_cases j <;> simp [mark,leafDelta] at * <;> omega)
theorem counts_zero_iff (i:Fin 4):
    G.counts i=0↔∀ v,G.degree v≠i.val:=by
  constructor
  · intro hc v hv
    have hpos:(1:ℤ)≤G.counts i:=by
      have hle:=Finset.single_le_sum
        (f:=fun w=>if G.degree w=i.val then (1:ℤ) else 0)
        (by intro w _; split_ifs <;> omega) (Finset.mem_univ v)
      simpa [counts,hv] using hle
    omega
  · intro hall
    unfold counts
    apply Finset.sum_eq_zero
    intro v _
    simp [hall v]
theorem counts_total:
    G.counts 0 + G.counts 1 + G.counts 2 + G.counts 3=(Fintype.card V:ℤ):=by
  change (∑ v,if G.degree v=0 then (1:ℤ) else 0) +
      (∑ v,if G.degree v=1 then (1:ℤ) else 0) +
      (∑ v,if G.degree v=2 then (1:ℤ) else 0) +
      (∑ v,if G.degree v=3 then (1:ℤ) else 0)=_
  calc
    _=∑ v,((if G.degree v=0 then (1:ℤ) else 0) +
        (if G.degree v=1 then (1:ℤ) else 0) +
        (if G.degree v=2 then (1:ℤ) else 0) +
        (if G.degree v=3 then (1:ℤ) else 0)):=by simp only [Finset.sum_add_distrib]
    _=∑ _v:V,(1:ℤ):=by
      apply Finset.sum_congr rfl
      intro v _
      have hd:=G.degree_le v
      have cases:G.degree v=0∨G.degree v=1∨G.degree v=2∨G.degree v=3:=by omega
      rcases cases with h | h | h | h <;> simp [h]
    _=_:=by simp
theorem counts_mass:
    G.counts 1 + 2 * G.counts 2 + 3 * G.counts 3=∑ v,(G.degree v:ℤ):=by
  change (∑ v,if G.degree v=1 then (1:ℤ) else 0) +
      2 * (∑ v,if G.degree v=2 then (1:ℤ) else 0) +
      3 * (∑ v,if G.degree v=3 then (1:ℤ) else 0)=_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hd:=G.degree_le v
  have cases:G.degree v=0∨G.degree v=1∨G.degree v=2∨G.degree v=3:=by omega
  rcases cases with h | h | h | h <;> simp [h]
theorem second_neighbor (u v:V) (hu:G.degree u=2) (huv:G.weight u v=1):
    ∃ w,w≠v∧w≠u∧G.weight u w=1∧
      ∀ x,x≠v→x≠w→G.weight u x=0:=by
  have hr:∑ x ∈ Finset.univ.erase v,G.weight u x=1:=by
    have he:=Finset.sum_erase_add (Finset.univ:Finset V)
      (G.weight u) (Finset.mem_univ v)
    change (∑ x ∈ Finset.univ.erase v,G.weight u x) + G.weight u v=G.degree u at he
    omega
  obtain ⟨w,hwmem,hwone,hrest⟩:=nat_sum_one (Finset.univ.erase v) (G.weight u) hr
  have hwv:w≠v:=(Finset.mem_erase.mp hwmem).1
  refine ⟨w,hwv,?_,hwone,?_⟩
  · intro he
    subst w
    have hz:=G.self_zero u
    omega
  · intro x hxv hxw
    exact hrest x (by simp [hxv]) hxw
theorem deleted_degree_two_with_leaf (v:V) (hv:G.degree v=1)
    (hk:G.leafKind v hv=1):
    ∃ u,G.degree u=2∧∃ i:Fin 3,
      G.deleted u=G.counts + z1044 i:=by
  let u:=G.z1083 v hv
  have hp:=G.z1127 v hv
  have hu:G.degree u=2:=by
    have h:=G.leafKind_degree v hv
    rw [hk] at h
    exact h
  have huv:G.weight u v=1:=by rw [G.symm]; exact hp.2.1
  obtain ⟨w,hwv,hwu,huw,hrest⟩:=G.second_neighbor u v hu huv
  have hvu:v≠u:=hp.1.symm
  have hdel:=G.deleted_update u {v,w} (by simp [hvu.symm,hwu.symm]) (by
    intro x hx
    exact hrest x (by simpa using (not_or.mp (by simpa using hx)).1)
      (by simpa using (not_or.mp (by simpa using hx)).2))
  simp [Finset.sum_pair,hwv.symm,hu,huv,huw,hv] at hdel
  have hpos:0 < G.degree w:=by
    have hle:=G.z1068 u w
    omega
  have hbound:=G.degree_le w
  have hc:G.degree w=1∨G.degree w=2∨G.degree w=3:=by omega
  rcases hc with hw | hw | hw
  · refine ⟨u,hu,0,?_⟩
    rw [hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z1044] <;> ring
  · refine ⟨u,hu,1,?_⟩
    rw [hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z1044] <;> ring
  · refine ⟨u,hu,2,?_⟩
    rw [hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z1044] <;> ring
theorem no_leaf_neighbor
    (hall:∀ v (hv:G.degree v=1),G.leafKind v hv=2)
    (u v:V) (hu:G.degree u=2) (hv:G.degree v=1):G.weight u v=0:=by
  by_contra hn
  have hp:=G.z1127 v hv
  have he:u=G.z1083 v hv:=by
    by_contra hne
    have hz:=hp.2.2 u hne
    rw [G.symm v u] at hz
    exact hn hz
  have hd:=G.leafKind_degree v hv
  rw [hall v hv,← he,hu] at hd
  norm_num at hd
theorem simple_degree_two_neighbors (hs:∀ u v,G.weight u v≤1)
    (u:V) (hu:G.degree u=2):
    ∃ v w,v≠u∧w≠u∧v≠w∧G.weight u v=1∧G.weight u w=1∧
      ∀ x,x≠v→x≠w→G.weight u x=0:=by
  have ex:∃ v,G.weight u v≠0:=by
    by_contra! hn
    have hz:G.degree u=0:=by simp [degree,hn]
    omega
  obtain ⟨v,hv⟩:=ex
  have huv:G.weight u v=1:=by have h:=hs u v; omega
  have hvu:v≠u:=by
    intro he
    subst v
    have hz:=G.self_zero u
    omega
  obtain ⟨w,hwv,hwu,huw,hrest⟩:=G.second_neighbor u v hu huv
  exact ⟨v,w,hvu,hwu,hwv.symm,huv,huw,hrest⟩
theorem deleted_two_no_leaf (hs:∀ u v,G.weight u v≤1)
    (hall:∀ v (hv:G.degree v=1),G.leafKind v hv=2)
    (u:V) (hu:G.degree u=2):
    ∃ i:Fin 4,G.deleted u=G.counts + z1030 i:=by
  obtain ⟨v,w,hvu,hwu,hvw,huv,huw,hrest⟩:=G.simple_degree_two_neighbors hs u hu
  have hvpos:0 < G.degree v:=by have h:=G.z1068 u v; omega
  have hwpos:0 < G.degree w:=by have h:=G.z1068 u w; omega
  have hvne:G.degree v≠1:=by
    intro hv
    have hz:=G.no_leaf_neighbor hall u v hu hv
    omega
  have hwne:G.degree w≠1:=by
    intro hw
    have hz:=G.no_leaf_neighbor hall u w hu hw
    omega
  have hvbd:=G.degree_le v
  have hwbd:=G.degree_le w
  have hvc:G.degree v=2∨G.degree v=3:=by omega
  have hwc:G.degree w=2∨G.degree w=3:=by omega
  have hdel:=G.deleted_update u {v,w} (by simp [hvu.symm,hwu.symm]) (by
    intro x hx
    have hn:x≠v∧x≠w:=by simpa using hx
    exact hrest x hn.1 hn.2)
  simp [Finset.sum_pair,hvw,hu,huv,huw] at hdel
  rcases hvc with hv | hv <;> rcases hwc with hw | hw
  · refine ⟨2,?_⟩
    rw [hv,hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z1030] <;> ring
  · refine ⟨1,?_⟩
    rw [hv,hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z1030] <;> ring
  · refine ⟨1,?_⟩
    rw [hv,hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z1030] <;> ring
  · refine ⟨3,?_⟩
    rw [hv,hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z1030] <;> ring
noncomputable def localSystem (hs:∀ u v,G.weight u v≤1):LocalProfileSystem where
  Vertex:=V
  degree:=G.degree
  c:=G.counts
  cut:=G.deleted
  zero_iff:=G.counts_zero_iff
  cut_zero:=G.deleted_zero
  leafKind:=G.leafKind
  cut_leaf:=G.deleted_leaf
  leaf_two:=G.deleted_degree_two_with_leaf
  cut_two_no_leaf:=G.deleted_two_no_leaf hs
theorem counts_eq_of_degree_tagged_deck {W:Type} [Fintype W] [DecidableEq W]
    (H:WeightedGraph W) (hGs:∀ u v,G.weight u v≤1) (hHs:∀ u v,H.weight u v≤1)
    (hn:Fintype.card V=Fintype.card W)
    (he:(∑ v,(G.degree v:ℤ))=∑ w,(H.degree w:ℤ))
    (hGH:∀ v,∃ w,G.degree v=H.degree w∧G.deleted v=H.deleted w)
    (hHG:∀ w,∃ v,H.degree w=G.degree v∧H.deleted w=G.deleted v):
    G.counts=H.counts:=by
  apply profile_system_reconstruction (G.localSystem hGs) (H.localSystem hHs)
  · change G.counts 0 + G.counts 1 + G.counts 2 + G.counts 3 =
      H.counts 0 + H.counts 1 + H.counts 2 + H.counts 3
    rw [G.counts_total,H.counts_total,hn]
  · change G.counts 1 + 2 * G.counts 2 + 3 * G.counts 3 =
      H.counts 1 + 2 * H.counts 2 + 3 * H.counts 3
    rw [G.counts_mass,H.counts_mass,he]
  · exact hGH
  · exact hHG
end WeightedGraph
end U3DigraphProfiles
namespace U3DigraphProfiles
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V]
noncomputable def ofSimple (G:SimpleGraph V) [DecidableRel G.Adj]
    (hb:∀ v,G.degree v≤3):WeightedGraph V where
  weight u v:=if G.Adj u v then 1 else 0
  symm:=by intro u v; by_cases h:G.Adj u v <;> simp [h,G.adj_comm]
  self_zero:=by intro v; simp
  bound:=by
    intro v
    simpa [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter] using hb v
theorem ofSimple_degree (G:SimpleGraph V) [DecidableRel G.Adj]
    (hb:∀ v,G.degree v≤3) (v:V):(ofSimple G hb).degree v=G.degree v:=by
  classical
  simp [WeightedGraph.degree,ofSimple,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
theorem ofSimple_counts (G:SimpleGraph V) [DecidableRel G.Adj]
    (hb:∀ v,G.degree v≤3) (i:Fin 4):
    (ofSimple G hb).counts i=(Fintype.card {v:V // G.degree v=i.val}:ℤ):=by
  classical
  simp [WeightedGraph.counts,ofSimple_degree,Fintype.card_subtype]
def z1065 (G:SimpleGraph V) (v:V):SimpleGraph {u:V // u≠v}:=
  G.comap Subtype.val
instance (G:SimpleGraph V) [DecidableRel G.Adj] (v:V):DecidableRel (z1065 G v).Adj:=by
  dsimp [z1065]
  infer_instance
theorem degree_deleted (G:SimpleGraph V) [DecidableRel G.Adj] (v:V) (u:{u:V // u≠v}):
    (z1065 G v).degree u=G.degree u.val - if G.Adj v u.val then 1 else 0:=by
  classical
  have hrow:(z1065 G v).degree u =
      ∑ w:{w:V // w≠v},if G.Adj u.val w.val then 1 else 0:=by
    exact (congrArg Finset.card (SimpleGraph.neighborFinset_eq_filter
      (G:=z1065 G v) (v:=u))).trans
      (Finset.sum_boole (fun w:{w:V // w≠v}=>G.Adj u.val w.val) Finset.univ).symm
  have hsum:=Finset.sum_erase_add (Finset.univ:Finset V)
    (fun w=>if G.Adj u.val w then (1:ℕ) else 0) (Finset.mem_univ v)
  have hfull:(∑ w:V,if G.Adj u.val w then (1:ℕ) else 0)=G.degree u.val:=by
    simp [z1065,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hsub:(∑ w ∈ Finset.univ.erase v,if G.Adj u.val w then (1:ℕ) else 0) =
      ∑ w:{w:V // w≠v},if G.Adj u.val w.val then (1:ℕ) else 0:=
    Finset.sum_subtype (Finset.univ.erase v) (by intro w; simp)
      (fun w=>if G.Adj u.val w then (1:ℕ) else 0)
  rw [hsub,← hrow,hfull] at hsum
  have hsym:(if G.Adj u.val v then (1:ℕ) else 0)=if G.Adj v u.val then 1 else 0:=by simp only [G.adj_comm]
  omega
theorem ofSimple_deleted (G:SimpleGraph V) [DecidableRel G.Adj]
    (hb:∀ v,G.degree v≤3) (v:V) (i:Fin 4):
    (ofSimple G hb).deleted v i =
      (Fintype.card {u:{u:V // u≠v} // (z1065 G v).degree u=i.val}:ℤ):=by
  classical
  have hc:(Fintype.card {u:{u:V // u≠v} // (z1065 G v).degree u=i.val}:ℤ) =
      ∑ u:{u:V // u≠v},if (z1065 G v).degree u=i.val then (1:ℤ) else 0:=by
    simp [Fintype.card_subtype]
  rw [hc]
  unfold WeightedGraph.deleted
  rw [Finset.sum_subtype (Finset.univ.erase v) (fun u=>by simp:∀ u,u ∈ Finset.univ.erase v↔u≠v)]
  apply Finset.sum_congr rfl
  intro u _
  rw [degree_deleted G v u]
  exact congrArg₂ (fun d w:ℕ=>if d-w=i.val then (1:ℤ) else 0)
    (ofSimple_degree G hb u.val) rfl
end U3DigraphProfiles
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphProfiles
open scoped BigOperators
noncomputable def vectorD (x:D):Profile:=fun i=>(profileD i.val x:ℤ)
noncomputable def z1042 (G:FinDigraph) (hb:maxD (classOf G)≤3):
    WeightedGraph (Fin (G.1+1)):=by
  classical
  exact ofSimple (support G.2) (fun v=>((support G.2).degree_le_maxDegree v).trans hb)
theorem weightedOf_degree (G:FinDigraph) (hb:maxD (classOf G)≤3) (v:Fin (G.1+1)):
    (z1042 G hb).degree v=z1090 G.2 v:=by
  classical
  unfold z1042 z1090
  exact ofSimple_degree _ _ v
theorem weightedOf_counts (G:FinDigraph) (hb:maxD (classOf G)≤3):
    (z1042 G hb).counts=vectorD (classOf G):=by
  classical
  funext i
  exact ofSimple_counts _ _ i
theorem weightedOf_simple (G:FinDigraph) (hb:maxD (classOf G)≤3):
    ∀ u v,(z1042 G hb).weight u v≤1:=by
  classical
  intro u v
  dsimp [z1042,ofSimple]
  split_ifs <;> omega
theorem weightedOf_mass (G:FinDigraph) (hb:maxD (classOf G)≤3):
    (∑ v,((z1042 G hb).degree v:ℤ))=2 * (edgesD (classOf G):ℤ):=by
  classical
  have h:=(support G.2).sum_degrees_eq_twice_card_edges
  have hi:=congrArg (fun n:ℕ=>(n:ℤ)) h
  simpa [weightedOf_degree,z1090,edgesD,supportEdges,Nat.cast_sum] using hi
theorem cardinal_degrees_iso {V W:Type} [Fintype V] [Fintype W]
    (G:SimpleGraph V) (H:SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f:G ≃g H) (d:ℕ):Fintype.card {v:V // G.degree v=d} =
      Fintype.card {w:W // H.degree w=d}:=by
  classical
  apply Fintype.card_congr
  exact f.toEquiv.subtypeEquiv (fun v=>Iff.of_eq (congrArg (fun n:ℕ=>n=d) (f.degree_eq v).symm))
noncomputable def supportDeleteIso (G:FinDigraph) (v:Fin (G.1+1)) (hn:1≤G.1):
    support (induced G (Finset.univ.erase v) (G.1-1) (by simp; omega)).2 ≃g
      z1065 (support G.2) v:=by
  classical
  let hs:((Finset.univ.erase v:Finset (Fin (G.1+1))):Set (Fin (G.1+1)))={v}ᶜ:=by
    ext u
    simp
  refine (z1089 G (Finset.univ.erase v) (G.1-1) _).trans ?_
  exact {
    toEquiv:=Equiv.setCongr hs
    map_rel_iff':=by intro a b; rfl }
theorem weightedOf_deleted (G:FinDigraph) (hb:maxD (classOf G)≤3)
    (v:Fin (G.1+1)) (hn:1≤G.1):
    (z1042 G hb).deleted v=vectorD (z1035 G v hn):=by
  classical
  funext i
  have hcut:=ofSimple_deleted (support G.2)
    (fun w=>((support G.2).degree_le_maxDegree w).trans hb) v i
  have hiso:=cardinal_degrees_iso _ _ (supportDeleteIso G v hn) i.val
  exact hcut.trans (congrArg (fun n:ℕ=>(n:ℤ)) hiso.symm)
theorem z1048 (x:D):∃ G:FinDigraph,classOf G=x:=by
  induction x using Quot.inductionOn with
  | h G=>exact ⟨G,rfl⟩
theorem profiles_image_of_edges_max (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y)
    (hm:∀ y,maxD y≤3→maxD (φ y)=maxD y)
    (he:∀ y,maxD y≤3→edgesD (φ y)=edgesD y)
    (x:D) (hx:maxD x≤3):vectorD (φ x)=vectorD x:=by
  classical
  generalize hr:rank x=n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih=>
    by_cases hs:rank x≤3
    · rw [hf x hs]
    induction x using Quot.inductionOn with
    | h G=>
      change rank (classOf G)=n at hr
      change maxD (classOf G)≤3 at hx
      obtain ⟨H,hH⟩:=z1048 (φ (classOf G))
      have hsize:rank (classOf H)=rank (classOf G):=
        (congrArg rank hH).trans (z1011 φ _)
      have hmax:maxD (classOf H)=maxD (classOf G):=
        (congrArg maxD hH).trans (hm _ hx)
      have hedge:edgesD (classOf H)=edgesD (classOf G):=
        (congrArg edgesD hH).trans (he _ hx)
      have hHb:maxD (classOf H)≤3:=hmax.trans_le hx
      have hnG:1≤G.1:=by change ¬ G.1+1≤3 at hs; omega
      have hnH:1≤H.1:=by change H.1+1=G.1+1 at hsize; omega
      have match_card (v:Fin (G.1+1)) (w:Fin (H.1+1))
          (hmap:φ (z1035 G v hnG)=z1035 H w hnH):
          (z1042 G hx).degree v=(z1042 H hHb).degree w∧
            (z1042 G hx).deleted v=(z1042 H hHb).deleted w:=by
        let y:=z1035 G v hnG
        have hy:SubLE y (classOf G):=deleted_sub G v hnG
        have hyr:rank y+1=rank (classOf G):=deleted_rank G v hnG
        have hyb:maxD y≤3:=(max_mono hy).trans hx
        have hyl:rank y < n:=by omega
        have hip:=ih (rank y) hyl y hyb rfl
        have hie:=he y hyb
        have hge:edgesD y + z1090 G.2 v=edgesD (classOf G):=deleted_edges G v hnG
        have hhe:=deleted_edges H w hnH
        have heq:edgesD (z1035 H w hnH)=edgesD y:=by
          exact (congrArg edgesD hmap.symm).trans hie
        constructor
        · rw [weightedOf_degree,weightedOf_degree]
          omega
        · rw [weightedOf_deleted G hx v hnG,weightedOf_deleted H hHb w hnH]
          exact hip.symm.trans (congrArg vectorD hmap)
      have hGH:∀ v,∃ w,(z1042 G hx).degree v=(z1042 H hHb).degree w∧
          (z1042 G hx).deleted v=(z1042 H hHb).deleted w:=by
        intro v
        have hy:=deleted_sub G v hnG
        have hyr:=deleted_rank G v hnG
        have hsub:SubLE (φ (z1035 G v hnG)) (classOf H):=by
          exact (congrArg (fun z=>SubLE (φ (z1035 G v hnG)) z) hH).mpr (φ.map_rel_iff.mpr hy)
        have hrr:rank (φ (z1035 G v hnG))+1=rank (classOf H):=by
          rw [z1011,hsize]
          exact hyr
        obtain ⟨w,hw⟩:=z1132 H hnH _ hsub hrr
        exact ⟨w,match_card v w hw⟩
      have hHG:∀ w,∃ v,(z1042 H hHb).degree w=(z1042 G hx).degree v∧
          (z1042 H hHb).deleted w=(z1042 G hx).deleted v:=by
        intro w
        let z:=φ.symm (z1035 H w hnH)
        have hz:SubLE z (classOf G):=by
          have hh:=φ.symm.map_rel_iff.mpr (deleted_sub H w hnH)
          simpa [z,hH] using hh
        have hzr:rank z+1=rank (classOf G):=by
          have hzrank:rank z=rank (z1035 H w hnH):=z1011 φ.symm _
          exact (congrArg (fun r:ℕ=>r+1) hzrank).trans ((deleted_rank H w hnH).trans hsize)
        obtain ⟨v,hv⟩:=z1132 G hnG z hz hzr
        have hmap:φ (z1035 G v hnG)=z1035 H w hnH:=by
          exact (congrArg φ hv.symm).trans (φ.apply_symm_apply _)
        obtain ⟨hd,hc⟩:=match_card v w hmap
        exact ⟨v,hd.symm,hc.symm⟩
      have hcard:Fintype.card (Fin (G.1+1))=Fintype.card (Fin (H.1+1)):=by
        simpa only [Fintype.card_fin,z1120] using hsize.symm
      have hmass:(∑ v,((z1042 G hx).degree v:ℤ)) =
          ∑ w,((z1042 H hHb).degree w:ℤ):=by
        rw [weightedOf_mass,weightedOf_mass,hedge]
      have hcounts:=(z1042 G hx).counts_eq_of_degree_tagged_deck (z1042 H hHb)
        (weightedOf_simple G hx) (weightedOf_simple H hHb) hcard hmass hGH hHG
      exact (congrArg vectorD hH).symm.trans ((weightedOf_counts H hHb).symm.trans
        (hcounts.symm.trans (weightedOf_counts G hx)))
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem cubic_edges_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (x:D) (hx:maxD x≤3):
    edgesD (φ x)=edgesD x:=
  edges_image_of_max φ hf (cubic_max_image φ hf) x hx
theorem cubic_profile_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (x:D) (hx:maxD x≤3):
    vectorD (φ x)=vectorD x:=
  profiles_image_of_edges_max φ hf (cubic_max_image φ hf) (cubic_edges_image φ hf) x hx
theorem cubic_count_image (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y≤3→φ y=y) (x:D) (hx:maxD x≤3) (i:Fin 4):
    profileD i.val (φ x)=profileD i.val x:=
  Int.ofNat.inj (congrFun (cubic_profile_image φ hf x hx) i)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209
namespace U3Foundation
def unloopedFin:FinDigraph:=⟨0,⟨fun _ _=>False⟩⟩
abbrev unlooped:D:=classOf unloopedFin
def AllLooped (x:D):Prop:=¬ SubLE unlooped x
theorem unlooped_le_class (G:FinDigraph):
    SubLE unlooped (classOf G)↔∃ v:Fin (G.1+1),¬G.2.Adj v v:=by
  rw [sub_class]
  constructor
  · rintro ⟨f,_,he⟩
    exact ⟨f 0,fun h=>(he 0 0).mpr h⟩
  · rintro ⟨v,hv⟩
    letI:Subsingleton (Fin (unloopedFin.1+1)):=by
      change Subsingleton (Fin 1)
      infer_instance
    refine ⟨fun _=>v,fun _ _ _=>Subsingleton.elim _ _,?_⟩
    intro a b
    exact ⟨False.elim,fun h=>hv h⟩
theorem allLooped_class (G:FinDigraph):AllLooped (classOf G)↔∀ v,G.2.Adj v v:=by
  classical
  simp only [AllLooped,unlooped_le_class,not_exists,not_not]
theorem allLooped_image (φ:SubLE ≃r SubLE) (hf:φ unlooped=unlooped) (x:D):
    AllLooped (φ x)↔AllLooped x:=by
  have h:=φ.map_rel_iff (a:=unlooped) (b:=x)
  rw [hf] at h
  exact not_congr h
theorem allLooped_rank_bound {x y:D} (hx:AllLooped x) (hy:SubLE x y):rank x≤loopsD y:=by
  classical
  obtain ⟨G,H,rfl,rfl,f,hf,he⟩:=hy
  have hall:=(allLooped_class G).mp hx
  let g:Fin (G.1+1)→{v:Fin (H.1+1) // H.2.Adj v v}:=
    fun v=>⟨f v,(he v v).mp (hall v)⟩
  have hgi:Function.Injective g:=fun a b h=>hf (congrArg Subtype.val h)
  simpa [loopsD,loopCount] using Fintype.card_le_of_injective g hgi
theorem loop_witness (x:D) (hx:0 < loopsD x):
    ∃ y:D,AllLooped y∧SubLE y x∧rank y=loopsD x:=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    change 0 < loopsD (classOf G) at hx
    let s:Finset (Fin (G.1+1)):=Finset.univ.filter (fun v=>G.2.Adj v v)
    have hs:s.card=loopsD (classOf G):=by simp [s,loopsD,loopCount,Fintype.card_subtype]
    have hcard:s.card=loopsD (classOf G)-1+1:=by omega
    let H:=induced G s (loopsD (classOf G)-1) hcard
    refine ⟨classOf H,(allLooped_class H).mpr ?_,
      (sub_class _ _).mpr (induced_sub G s _ hcard),?_⟩
    · intro v
      exact (Finset.mem_filter.mp ((s.equivFinOfCardEq hcard).symm v).property).2
    · change loopsD (classOf G)-1+1=loopsD (classOf G)
      omega
theorem loops_le_image (φ:SubLE ≃r SubLE) (hf:φ unlooped=unlooped) (x:D):
    loopsD x≤loopsD (φ x):=by
  by_cases hx:0 < loopsD x
  · obtain ⟨y,hyl,hy,hyr⟩:=loop_witness x hx
    have hyl':=(allLooped_image φ hf y).mpr hyl
    have hb:=allLooped_rank_bound hyl' (φ.map_rel_iff.mpr hy)
    rwa [z1011 φ y,hyr] at hb
  · omega
theorem loops_image (φ:SubLE ≃r SubLE) (hf:φ unlooped=unlooped) (x:D):
    loopsD (φ x)=loopsD x:=by
  have h₁:=loops_le_image φ hf x
  have hfs:φ.symm unlooped=unlooped:=by
    apply φ.injective
    simpa [hf]
  have h₂:=loops_le_image φ.symm hfs (φ x)
  have h₂':loopsD (φ x)≤loopsD x:=by simpa using h₂
  exact Nat.le_antisymm h₂' h₁
end U3Foundation
end OMA.S_arxiv_1806_09209
namespace U3DigraphCone
variable {V W:Type} [Fintype V] [Fintype W]
noncomputable def arcCount (G:Digraph V):ℕ:=by
  classical
  exact Fintype.card {p:V × V // G.Adj p.1 p.2}
def cone (G:Digraph V):Digraph (Option V) where
  Adj a b:=match a,b with
    | some u,some v=>G.Adj u v
    | _,_=>True
theorem count_le (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (hp:∀ u v,G.Adj u v→H.Adj (e u) (e v)):arcCount G≤arcCount H:=by
  classical
  let f:{p:V × V // G.Adj p.1 p.2}→{p:W × W // H.Adj p.1 p.2}:=
    fun p=>⟨(e p.val.1,e p.val.2),hp _ _ p.property⟩
  apply Fintype.card_le_of_injective f
  intro a b he
  apply Subtype.ext
  apply Prod.ext
  · apply e.injective
    exact congrArg (fun p=>p.val.1) he
  · apply e.injective
    exact congrArg (fun p=>p.val.2) he
theorem count_eq_reflects (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (hp:∀ u v,G.Adj u v→H.Adj (e u) (e v)) (hc:arcCount G=arcCount H):
    ∀ u v,G.Adj u v↔H.Adj (e u) (e v):=by
  classical
  let f:{p:V × V // G.Adj p.1 p.2}→{p:W × W // H.Adj p.1 p.2}:=
    fun p=>⟨(e p.val.1,e p.val.2),hp _ _ p.property⟩
  have hfi:Function.Injective f:=by
    intro a b he
    apply Subtype.ext
    apply Prod.ext
    · apply e.injective
      exact congrArg (fun p=>p.val.1) he
    · apply e.injective
      exact congrArg (fun p=>p.val.2) he
  have hsur:=((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,hc⟩).surjective
  intro u v
  refine ⟨hp u v,?_⟩
  intro h
  obtain ⟨a,ha⟩:=hsur ⟨(e u,e v),h⟩
  have hau:a.val.1=u:=e.injective (congrArg (fun p=>p.val.1) ha)
  have hav:a.val.2=v:=e.injective (congrArg (fun p=>p.val.2) ha)
  simpa [hau,hav] using a.property
theorem count_iso (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (hp:∀ u v,G.Adj u v↔H.Adj (e u) (e v)):arcCount G=arcCount H:=by
  apply Nat.le_antisymm (count_le G H e (fun u v=>(hp u v).mp))
  apply count_le H G e.symm
  intro u v h
  simpa using (hp (e.symm u) (e.symm v)).mpr (by simpa using h)
theorem count_bound (G:Digraph V):arcCount G≤Fintype.card V ^ 2:=by
  classical
  have h:=Fintype.card_subtype_le (fun p:V × V=>G.Adj p.1 p.2)
  simpa [arcCount,pow_two] using h
theorem getD_injective_without_some (v:V) (a b:Option V)
    (ha:a≠some v) (hb:b≠some v) (h:a.getD v=b.getD v):a=b:=by
  cases a <;> cases b <;> simp_all
theorem cone_hom [Nonempty V] (G:Digraph V) (H:Digraph W)
    (hn:Fintype.card W=Fintype.card V) (f:W→Option V)
    (hf:Function.Injective f)
    (he:∀ u v,H.Adj u v↔(cone G).Adj (f u) (f v)):
    ∃ e:V ≃ W,∀ u v,G.Adj u v→H.Adj (e u) (e v):=by
  classical
  have hex:∃ x:Option V,∀ w,f w≠x:=by
    by_contra! hnots
    have hs:Function.Surjective f:=hnots
    have hcard:=Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_option,hn] at hcard
    omega
  obtain ⟨x,hx⟩:=hex
  let v₀:V:=x.getD (Classical.arbitrary V)
  let g:W→V:=fun w=>(f w).getD v₀
  have hgi:Function.Injective g:=by
    intro a b hab
    apply hf
    cases x with
    | none=>
      have ha:=hx a
      have hb:=hx b
      cases hfa:f a <;> cases hfb:f b <;> simp_all [g]
    | some v=>
      apply getD_injective_without_some v (f a) (f b) (hx a) (hx b)
      simpa [g,v₀] using hab
  have hgb:Function.Bijective g:=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hn⟩
  let e:W ≃ V:=Equiv.ofBijective g hgb
  have hp:∀ u v,G.Adj (e u) (e v)→H.Adj u v:=by
    intro u v h
    apply (he u v).mpr
    cases hfu:f u <;> cases hfv:f v <;> simpa [cone,e,g,hfu,hfv] using h
  refine ⟨e.symm,?_⟩
  intro u v h
  apply hp
  simpa using h
theorem cone_deletion_dominates [Nonempty V] (G:Digraph V) (H:Digraph W)
    (hn:Fintype.card W=Fintype.card V) (f:W→Option V)
    (hf:Function.Injective f)
    (he:∀ u v,H.Adj u v↔(cone G).Adj (f u) (f v)):
    arcCount G≤arcCount H∧(arcCount G=arcCount H→
      ∃ e:V ≃ W,∀ u v,G.Adj u v↔H.Adj (e u) (e v)):=by
  obtain ⟨e,hp⟩:=cone_hom G H hn f hf he
  exact ⟨count_le G H e hp,fun hc=>⟨e,count_eq_reflects G H e hp hc⟩⟩
theorem bounded_monotone_orbit {A:Type} (f:A→A) (hi:Function.Injective f)
    (rank mass bound:A→ℕ) (hr:∀ x,rank (f x)=rank x)
    (hb:∀ x,mass x≤bound x)
    (hbound:∀ x y,rank x=rank y→bound x=bound y)
    (hm:∀ x,mass x≤mass (f x))
    (he:∀ x,mass x=mass (f x)→f x=x):∀ x,f x=x:=by
  intro x
  by_contra hx
  have hn:∀ n,f (f^[n] x)≠f^[n] x:=by
    intro n
    induction n with
    | zero=>simpa using hx
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      exact fun h=>ih (hi h)
  have hrr:∀ n,rank (f^[n] x)=rank x:=by
    intro n
    induction n with
    | zero=>rfl
    | succ n ih=>simpa only [Function.iterate_succ_apply',hr] using ih
  have hmass:∀ n,mass x + n≤mass (f^[n] x):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      have hle:=hm (f^[n] x)
      have hne:mass (f^[n] x)≠mass (f (f^[n] x)):=fun h=>hn n (he _ h)
      rw [Function.iterate_succ_apply']
      omega
  have hlo:=hmass (bound x + 1)
  have hhi:=hb (f^[bound x + 1] x)
  rw [hbound _ _ (hrr _)] at hhi
  omega
end U3DigraphCone
namespace OMA.S_arxiv_1806_09209
namespace U3Foundation
noncomputable def mass:D→ℕ:=Quot.lift
  (fun G:FinDigraph=>U3DigraphCone.arcCount G.2) (by
    intro G H h
    obtain ⟨e,he⟩:=h
    exact U3DigraphCone.count_iso G.2 H.2 e he)
@[simp] theorem mass_class (G:FinDigraph):mass (classOf G)=U3DigraphCone.arcCount G.2:=rfl
theorem mass_bound (x:D):mass x≤rank x ^ 2:=by
  induction x using Quot.inductionOn with
  | h G=>simpa using U3DigraphCone.count_bound G.2
def coneFin (G:FinDigraph):FinDigraph:=
  ⟨G.1+1,⟨fun a b=>(U3DigraphCone.cone G.2).Adj
    (finSuccEquiv' (0:Fin (G.1+2)) a) (finSuccEquiv' (0:Fin (G.1+2)) b)⟩⟩
theorem cone_iso {G H:FinDigraph} (h:IsIsoRel G H):IsIsoRel (coneFin G) (coneFin H):=by
  obtain ⟨e,he⟩:=h
  let eG:=finSuccEquiv' (0:Fin (G.1+2))
  let eH:=finSuccEquiv' (0:Fin (H.1+2))
  let eO:=Equiv.optionCongr e
  refine ⟨eG.trans (eO.trans eH.symm),?_⟩
  intro a b
  change (U3DigraphCone.cone G.2).Adj (eG a) (eG b)↔
    (U3DigraphCone.cone H.2).Adj (eH (eH.symm (eO (eG a))))
      (eH (eH.symm (eO (eG b))))
  simp only [Equiv.apply_symm_apply]
  generalize eG a=u,eG b=v
  cases u <;> cases v <;> simp [U3DigraphCone.cone,eO,he]
def coneClass:D→D:=Quot.map coneFin (fun _ _ h=>cone_iso h)
@[simp] theorem coneClass_class (G:FinDigraph):coneClass (classOf G)=classOf (coneFin G):=rfl
theorem sub_cone_class (G:FinDigraph):SubLE (classOf G) (coneClass (classOf G)):=by
  let e:=finSuccEquiv' (0:Fin (G.1+2))
  apply (sub_class G (coneFin G)).mpr
  refine ⟨fun v=>e.symm (some v),?_,?_⟩
  · exact e.symm.injective.comp (Option.some_injective _)
  · intro a b
    change G.2.Adj a b↔(U3DigraphCone.cone G.2).Adj
      (e (e.symm (some a))) (e (e.symm (some b)))
    simp [U3DigraphCone.cone]
theorem sub_cone (x:D):SubLE x (coneClass x):=by
  induction x using Quot.inductionOn with
  | h G=>exact sub_cone_class G
theorem cone_dominates {x y:D} (h:SubLE y (coneClass x)) (hn:rank y=rank x):
    mass x≤mass y∧(mass x=mass y→x=y):=by
  induction x using Quot.inductionOn with
  | h G=>
    induction y using Quot.inductionOn with
    | h H=>
      obtain ⟨f,hf,he⟩:=(sub_class H (coneFin G)).mp h
      let e:=finSuccEquiv' (0:Fin (G.1+2))
      have hcard:Fintype.card (Fin (H.1+1))=Fintype.card (Fin (G.1+1)):=by
        simpa using hn
      have hh:=U3DigraphCone.cone_deletion_dominates G.2 H.2 hcard (e ∘ f)
        (e.injective.comp hf) he
      exact ⟨hh.1,fun hm=>(z1020 G H).mpr (hh.2 hm)⟩
theorem fixes_cones_rigid (φ:SubLE ≃r SubLE)
    (hc:∀ x,φ (coneClass x)=coneClass x):∀ x,φ x=x:=by
  have hd (x:D):mass x≤mass (φ x)∧(mass x=mass (φ x)→x=φ x):=by
    apply cone_dominates
    · have h:=φ.map_rel_iff.mpr (sub_cone x)
      rwa [hc x] at h
    · exact z1011 φ x
  exact U3DigraphCone.bounded_monotone_orbit φ φ.injective rank mass
    (fun x=>rank x ^ 2) (z1011 φ) mass_bound (fun _ _ h=>by rw [h])
    (fun x=>(hd x).1) (fun x h=>((hd x).2 h).symm)
end U3Foundation
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem isolated_in_induced (G:FinDigraph) (s:Finset (Fin (G.1+1))) (k:ℕ)
    (hs:s.card=k+1) (hc:profileD 0 (classOf (induced G s k hs))=1):
    ∃ u:s,((support G.2).induce (s:Set (Fin (G.1+1)))).IsIsolated u:=by
  classical
  let H:=induced G s k hs
  have hp:0 < Fintype.card {v:Fin (H.1+1) // (support H.2).degree v=0}:=by
    change 0 < profileD 0 (classOf H)
    rw [hc]
    decide
  obtain ⟨v,hv⟩:=Classical.choice (Fintype.card_pos_iff.mp hp)
  let e:=z1089 G s k hs
  refine ⟨e v,?_⟩
  apply SimpleGraph.IsIsolated.of_degree_eq_zero
  exact (e.degree_eq v).trans hv
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphCone
variable {U V W:Type}
def disjoint (G:Digraph V) (H:Digraph W):Digraph (V ⊕ W) where
  Adj a b:=match a,b with
    | Sum.inl u,Sum.inl v=>G.Adj u v
    | Sum.inr u,Sum.inr v=>H.Adj u v
    | _,_=>False
end U3DigraphCone
namespace OMA.S_arxiv_1806_09209.U3Foundation
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphCone
variable {V W:Type} [Fintype V] [Fintype W] [DecidableEq W]
end U3DigraphCone
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem profile_zero_no_isolate (G:FinDigraph) (h:profileD 0 (classOf G)=0):
    ∀ v,¬(support G.2).IsIsolated v:=by
  classical
  intro v hv
  have hp:0 < Fintype.card {v:Fin (G.1+1) // (support G.2).degree v=0}:=
    Fintype.card_pos_iff.mpr ⟨⟨v,hv.degree_eq_zero⟩⟩
  change 0 < profileD 0 (classOf G) at hp
  omega
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem symm_fix_small (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x≤3→φ x=x):∀ x,rank x≤3→φ.symm x=x:=by
  intro x hx
  apply φ.injective
  simp only [RelIso.apply_symm_apply,hf x hx]
theorem small_tuple_transport (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x≤3→φ x=x) (G H:FinDigraph)
    (hφ:φ (classOf G)=classOf H) {n:ℕ} (hn:n≤3) (hnp:0 < n)
    (f:Fin n→Fin (G.1+1)):
    ∃ g:Fin n→Fin (H.1+1),
      (∀ i j,g i=g j↔f i=f j)∧
      (∀ i j,H.2.Adj (g i) (g j)↔G.2.Adj (f i) (f j)):=by
  classical
  let s:=Finset.univ.image f
  have hspos:0 < s.card:=by
    apply Finset.card_pos.mpr
    exact ⟨f ⟨0,hnp⟩,Finset.mem_image.mpr ⟨⟨0,hnp⟩,Finset.mem_univ _,rfl⟩⟩
  have hsle:s.card≤n:=by
    exact (Finset.card_image_le).trans (by simp)
  let k:=s.card-1
  have hs:s.card=k+1:=by dsimp [k]; omega
  let K:=induced G s k hs
  have hkr:rank (classOf K)≤3:=by
    change k+1≤3
    omega
  have hsub:SubLE (classOf K) (classOf G):=(sub_class _ _).mpr (induced_sub G s k hs)
  have hsub':=φ.map_rel_iff.mpr hsub
  rw [hf _ hkr,hφ] at hsub'
  obtain ⟨a,hai,ha⟩:=(sub_class K H).mp hsub'
  let e:=s.equivFinOfCardEq hs
  let f':Fin n→s:=fun i=>⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  refine ⟨fun i=>a (e (f' i)),?_,?_⟩
  · intro i j
    constructor
    · intro h
      exact congrArg Subtype.val (e.injective (hai h))
    · intro h
      exact congrArg (fun z:s=>a (e z)) (Subtype.ext h)
  · intro i j
    have hh:=(ha (e (f' i)) (e (f' j))).symm
    simpa [K,induced,e,f'] using hh
def z1071 {V:Type} (G:Digraph V) (n:ℕ)
    (P:(Fin n→Fin n→Prop)→(Fin n→Fin n→Prop)→Prop):Prop:=
  ∀ f:Fin n→V,P (fun i j=>f i=f j) (fun i j=>G.Adj (f i) (f j))
theorem allPattern_image (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x≤3→φ x=x) (G H:FinDigraph)
    (hφ:φ (classOf G)=classOf H) {n:ℕ} (hn:n≤3) (hnp:0 < n)
    (P:(Fin n→Fin n→Prop)→(Fin n→Fin n→Prop)→Prop):
    z1071 H.2 n P↔z1071 G.2 n P:=by
  have forward (ψ:SubLE ≃r SubLE) (hψ:∀ x,rank x≤3→ψ x=x)
      (A B:FinDigraph) (hab:ψ (classOf A)=classOf B)
      (h:z1071 B.2 n P):z1071 A.2 n P:=by
    intro f
    obtain ⟨g,he,ha⟩:=small_tuple_transport ψ hψ A B hab hn hnp f
    have he':(fun i j=>g i=g j)=(fun i j=>f i=f j):=by
      funext i j
      exact propext (he i j)
    have ha':(fun i j=>B.2.Adj (g i) (g j))=(fun i j=>A.2.Adj (f i) (f j)):=by
      funext i j
      exact propext (ha i j)
    simpa only [he',ha'] using h g
  exact ⟨forward φ hf G H hφ,forward φ.symm (symm_fix_small φ hf) H G (by simp [← hφ])⟩
def Tournament {V:Type} (G:Digraph V):Prop:=
  ∀ u v,u≠v→(G.Adj u v↔¬G.Adj v u)
def z1045 {V:Type} (G:Digraph V):Prop:=
  ∀ u v w,u≠v→v≠w→u≠w→G.Adj u v→G.Adj v w→G.Adj u w
theorem tournament_pattern {V:Type} (G:Digraph V):Tournament G↔
    z1071 G 2 (fun E R=>¬E 0 1→(R 0 1↔¬R 1 0)):=by
  constructor
  · intro h f; exact h _ _
  · intro h u v; exact h ![u,v]
theorem transitive_pattern {V:Type} (G:Digraph V):z1045 G↔
    z1071 G 3 (fun E R=>¬E 0 1→¬E 1 2→¬E 0 2→R 0 1→R 1 2→R 0 2):=by
  constructor
  · intro h f; exact h _ _ _
  · intro h u v w; exact h ![u,v,w]
theorem tournament_image (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x≤3→φ x=x) (G H:FinDigraph)
    (hφ:φ (classOf G)=classOf H):Tournament H.2↔Tournament G.2:=by
  rw [tournament_pattern,tournament_pattern]
  exact allPattern_image φ hf G H hφ (by decide) (by decide) _
theorem transitive_image (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x≤3→φ x=x) (G H:FinDigraph)
    (hφ:φ (classOf G)=classOf H):z1045 H.2↔z1045 G.2:=by
  rw [transitive_pattern,transitive_pattern]
  exact allPattern_image φ hf G H hφ (by decide) (by decide) _
def forward {V:Type} (G:Digraph V) (u v:V):Prop:=u≠v∧G.Adj u v
theorem tournament_strict_order {V:Type} (G:Digraph V)
    (ht:Tournament G) (htr:z1045 G):IsStrictTotalOrder V (forward G) where
  irrefl:=by intro a h; exact h.1 rfl
  trans:=by
    intro a b c hab hbc
    have hac:a≠c:=by
      intro he
      subst c
      exact (ht a b hab.1).mp hab.2 hbc.2
    exact ⟨hac,htr a b c hab.1 hbc.1 hac hab.2 hbc.2⟩
  trichotomous:=by
    intro a b hab hba
    by_contra he
    apply hab
    refine ⟨he,(ht a b he).mpr ?_⟩
    intro h
    exact hba ⟨fun h=>he h.symm,h⟩
theorem tournament_linearization (G:FinDigraph)
    (ht:Tournament G.2) (htr:z1045 G.2):
    ∃ e:Fin (G.1+1) ≃ Fin (G.1+1),
      ∀ u v,u≠v→(G.2.Adj (e u) (e v)↔u.val < v.val):=by
  classical
  rcases G with ⟨n,G⟩
  change ∃ e:Fin (n+1) ≃ Fin (n+1),∀ u v,u≠v→(G.Adj (e u) (e v)↔u.val < v.val)
  let L:Digraph (ULift (Fin (n+1))):=⟨fun u v=>G.Adj u.down v.down⟩
  have nd {u v:ULift (Fin (n+1))} (h:u≠v):u.down≠v.down:=by
    intro he
    apply h
    simpa using congrArg (ULift.up.{0,0}) he
  have htL:Tournament L:=by
    intro u v huv
    exact ht u.down v.down (nd huv)
  have htrL:z1045 L:=by
    intro u v w huv hvw huw
    exact htr u.down v.down w.down (nd huv) (nd hvw) (nd huw)
  letI:=tournament_strict_order L htL htrL
  letI:LinearOrder (ULift (Fin (n+1))):=linearOrderOfSTO (forward L)
  let e:=Fintype.orderIsoFinOfCardEq (ULift (Fin (n+1))) (by simp:Fintype.card (ULift (Fin (n+1)))=n+1)
  let f:Fin (n+1) ≃ Fin (n+1):=e.toEquiv.trans Equiv.ulift
  refine ⟨f,?_⟩
  intro u v hne
  have hh:=e.map_rel_iff (a:=u) (b:=v)
  change (e u=e v∨forward L (e u) (e v))↔u.val≤v.val at hh
  change G.Adj (e u).down (e v).down↔u.val < v.val
  constructor
  · intro h
    have hle:=hh.mp (Or.inr ⟨e.toEquiv.injective.ne hne,h⟩)
    have hnv:u.val≠v.val:=fun h=>hne (Fin.ext h)
    omega
  · intro h
    rcases hh.mpr (Nat.le_of_lt h) with he | he
    · exact (hne (e.toEquiv.injective he)).elim
    · exact he.2
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem allPattern_equiv {V W:Type} (G:Digraph V) (H:Digraph W)
    (e:V ≃ W) (he:∀ u v,G.Adj u v↔H.Adj (e u) (e v))
    (n:ℕ) (P:(Fin n→Fin n→Prop)→(Fin n→Fin n→Prop)→Prop):
    z1071 G n P↔z1071 H n P:=by
  have pull {A B:Type} (K:Digraph A) (L:Digraph B) (f:A ≃ B)
      (hmap:∀ u v,K.Adj u v↔L.Adj (f u) (f v))
      (h:z1071 L n P):z1071 K n P:=by
    intro a
    have hE:(fun i j=>f (a i)=f (a j))=(fun i j=>a i=a j):=by
      funext i j
      exact propext f.injective.eq_iff
    have hR:(fun i j=>L.Adj (f (a i)) (f (a j)))=(fun i j=>K.Adj (a i) (a j)):=by
      funext i j
      exact propext (hmap _ _).symm
    simpa only [Function.comp_apply,hE,hR] using h (f ∘ a)
  refine ⟨?_,pull G H e he⟩
  apply pull H G e.symm
  intro u v
  simpa using (he (e.symm u) (e.symm v)).symm
def patternD (n:ℕ)
    (P:(Fin n→Fin n→Prop)→(Fin n→Fin n→Prop)→Prop):D→Prop:=
  Quot.lift (fun G:FinDigraph=>z1071 G.2 n P) (by
    rintro G H ⟨e,he⟩
    exact propext (allPattern_equiv G.2 H.2 e he n P))
theorem z1112 (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x≤3→φ x=x) (n:ℕ) (hn:n≤3) (hnp:0 < n)
    (P:(Fin n→Fin n→Prop)→(Fin n→Fin n→Prop)→Prop) (x:D):
    patternD n P (φ x)↔patternD n P x:=by
  induction x using Quot.inductionOn with
  | h G=>
    induction hx:φ (classOf G) using Quot.inductionOn with
    | h H=>
      change z1071 H.2 n P↔z1071 G.2 n P
      exact allPattern_image φ hf G H hx hn hnp P
def NoRecip {V:Type} (G:Digraph V):Prop:=
  ∀ u v,u≠v→¬(G.Adj u v∧G.Adj v u)
def noRecipD:D→Prop:=patternD 2 (fun E R=>¬E 0 1→¬(R 0 1∧R 1 0))
theorem noRecip_class (G:FinDigraph):noRecipD (classOf G)↔NoRecip G.2:=by
  constructor
  · intro h u v
    exact h ![u,v]
  · intro h f
    exact h _ _
def completeD:D→Prop:=patternD 2 (fun E R=>¬E 0 1→R 0 1∨R 1 0)
def z1098 {V:Type} (G:Digraph V):Prop:=
  ∀ u v,u≠v→G.Adj u v∨G.Adj v u
theorem complete_class (G:FinDigraph):completeD (classOf G)↔z1098 G.2:=by
  constructor
  · intro h u v
    exact h ![u,v]
  · intro h f
    exact h _ _
def clusterD:D→Prop:=patternD 3 (fun E R=>
  ¬E 0 1→¬E 1 2→¬E 0 2→(R 0 1∨R 1 0)→(R 1 2∨R 2 1)→R 0 2∨R 2 0)
def z1034 {V:Type} (G:Digraph V):Prop:=
  ∀ u v w,u≠v→v≠w→u≠w→
    (G.Adj u v∨G.Adj v u)→(G.Adj v w∨G.Adj w v)→G.Adj u w∨G.Adj w u
theorem cluster_class (G:FinDigraph):clusterD (classOf G)↔z1034 G.2:=by
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h _ _ _
theorem noRecip_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x) (x:D):
    noRecipD (φ x)↔noRecipD x:=z1112 φ hf 2 (by decide) (by decide) _ x
theorem complete_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x) (x:D):
    completeD (φ x)↔completeD x:=z1112 φ hf 2 (by decide) (by decide) _ x
theorem cluster_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x) (x:D):
    clusterD (φ x)↔clusterD x:=z1112 φ hf 3 (by decide) (by decide) _ x
def z1031 (x:D) (n:ℕ):Prop:=
  ∀ y,SubLE y x→completeD y→rank y≤n
theorem z1131 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (x:D) (n:ℕ):z1031 (φ x) n↔z1031 x n:=by
  constructor
  · intro h y hy hc
    have hb:=h (φ y) (φ.map_rel_iff.mpr hy) ((complete_image φ hf y).mpr hc)
    rwa [z1011 φ y] at hb
  · intro h y hy hc
    have hy':SubLE (φ.symm y) x:=by simpa using φ.symm.map_rel_iff.mpr hy
    have hc':completeD (φ.symm y):=(complete_image φ.symm (symm_fix_small φ hf) y).mpr hc
    have hb:=h (φ.symm y) hy' hc'
    rwa [z1011 φ.symm y] at hb
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
def ExtBy (P:D→Prop) (marker ambient:D):Prop:=
  ∀ y,rank y=rank marker+1→SubLE marker y→SubLE y ambient→P y
def FamilyBy (P:D→Prop) (marker ambient:D) (k:ℕ):Prop:=
  rank ambient=rank marker+k∧SubLE marker ambient∧ExtBy P marker ambient
def ResistsBy (P:D→Prop) (marker x:D):Prop:=
  ∀ k,k < rank x→∀ ambient,FamilyBy P marker ambient k→¬SubLE x ambient
theorem extBy_image (φ:SubLE ≃r SubLE) (P:D→Prop)
    (hP:∀ x,P (φ x)↔P x) (marker ambient:D):
    ExtBy P (φ marker) (φ ambient)↔ExtBy P marker ambient:=by
  constructor
  · intro h y hyr hym hya
    apply (hP y).mp
    apply h (φ y)
    · rw [z1011 φ y,z1011 φ marker]; exact hyr
    · exact φ.map_rel_iff.mpr hym
    · exact φ.map_rel_iff.mpr hya
  · intro h y hyr hym hya
    have hyr':rank (φ.symm y)=rank marker+1:=by simpa only [z1011] using hyr
    have hym':SubLE marker (φ.symm y):=by simpa using φ.symm.map_rel_iff.mpr hym
    have hya':SubLE (φ.symm y) ambient:=by simpa using φ.symm.map_rel_iff.mpr hya
    have hh:=(hP (φ.symm y)).mpr (h _ hyr' hym' hya')
    simpa using hh
theorem familyBy_image (φ:SubLE ≃r SubLE) (P:D→Prop)
    (hP:∀ x,P (φ x)↔P x) (marker ambient:D) (k:ℕ):
    FamilyBy P (φ marker) (φ ambient) k↔FamilyBy P marker ambient k:=by
  unfold FamilyBy
  rw [z1011 φ ambient,z1011 φ marker,φ.map_rel_iff,extBy_image φ P hP]
theorem resistsBy_image (φ:SubLE ≃r SubLE) (P:D→Prop)
    (hP:∀ x,P (φ x)↔P x) (marker x:D):
    ResistsBy P (φ marker) (φ x)↔ResistsBy P marker x:=by
  constructor
  · intro h k hk ambient hfam hs
    apply h k (by rwa [z1011 φ x]) (φ ambient)
      ((familyBy_image φ P hP marker ambient k).mpr hfam)
    exact φ.map_rel_iff.mpr hs
  · intro h k hk ambient hfam hs
    have hfam':FamilyBy P marker (φ.symm ambient) k:=by
      have hh:=(familyBy_image φ P hP marker (φ.symm ambient) k).mp
      apply hh
      simpa using hfam
    have hs':SubLE x (φ.symm ambient):=by simpa using φ.symm.map_rel_iff.mpr hs
    exact h k (by rwa [z1011 φ x] at hk) (φ.symm ambient) hfam' hs'
theorem extBy_downward {P:D→Prop} {marker ambient z:D}
    (h:ExtBy P marker ambient) (hz:SubLE z ambient):ExtBy P marker z:=by
  intro y hyr hym hyz
  exact h y hyr hym (relation_trans hyz hz)
theorem resistsBy_rank_lower {P:D→Prop} {marker x ambient:D}
    (hr:ResistsBy P marker x) (hext:ExtBy P marker ambient)
    (hm:SubLE marker ambient) (hx:SubLE x ambient):rank marker+rank x≤rank ambient:=by
  by_contra h
  have hb:=sub_rank hm
  let k:=rank ambient-rank marker
  have hk:k < rank x:=by dsimp [k]; omega
  have hf:FamilyBy P marker ambient k:=⟨by dsimp [k]; omega,hm,hext⟩
  exact hr k hk ambient hf hx
theorem no_cross_of_extBy (P:D→Prop) (hP:∀ y,P y→profileD 0 y=1) (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (m:ℕ) (hs:s.card=m+1)
    (hm:∀ u ∈ s,∃ w ∈ s,u≠w∧(G.2.Adj u w∨G.2.Adj w u))
    (hf:ExtBy P (classOf (induced G s m hs)) (classOf G)):
    ∀ v,v ∉ s→∀ u ∈ s,¬G.2.Adj v u∧¬G.2.Adj u v:=by
  classical
  intro v hvs u hus
  let t:=insert v s
  have ht:t.card=(m+1)+1:=by simp [t,hvs,hs]
  have hy:=hf (classOf (induced G t (m+1) ht)) rfl
    ((sub_class _ _).mpr (z1143 G t s (m+1) m ht hs (by simp [t])))
    ((sub_class _ _).mpr (induced_sub G t (m+1) ht))
  obtain ⟨a,ha⟩:=isolated_in_induced G t (m+1) ht (hP _ hy)
  have hav:a.val=v:=by
    by_contra hav
    have has:a.val ∈ s:=(Finset.mem_insert.mp a.property).resolve_left hav
    obtain ⟨w,hws,haw,he⟩:=hm a.val has
    have hw:w ∈ t:=Finset.mem_insert_of_mem hws
    exact (ha ⟨w,hw⟩) ⟨haw,he⟩
  have hvu:v≠u:=by intro he; subst u; exact hvs hus
  have hu:u ∈ t:=Finset.mem_insert_of_mem hus
  have hna:a.val≠u:=by simpa only [hav] using hvu
  constructor
  · intro h
    have hdir:G.2.Adj a.val u∨G.2.Adj u a.val:=by simpa only [hav] using (Or.inl h:G.2.Adj v u∨G.2.Adj u v)
    exact (ha ⟨u,hu⟩) ⟨hna,hdir⟩
  · intro h
    have hdir:G.2.Adj a.val u∨G.2.Adj u a.val:=by simpa only [hav] using (Or.inr h:G.2.Adj v u∨G.2.Adj u v)
    exact (ha ⟨u,hu⟩) ⟨hna,hdir⟩
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphCone
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [DecidableEq W]
theorem cone_card_bound_noRecip (G:Digraph V) (H:Digraph W) (s:Finset W)
    (hn:∀ u ∈ s,∀ v ∈ s,u≠v→¬(H.Adj u v∧H.Adj v u))
    (hc:∀ v,v ∉ s→∀ w ∈ s,¬H.Adj v w)
    (f:Option V→W) (hf:Function.Injective f)
    (he:∀ a b,(cone G).Adj a b↔H.Adj (f a) (f b)):
    Fintype.card (Option V)≤Fintype.card W-s.card:=by
  classical
  have hnone:f none ∉ s:=by
    intro hh
    let v:V:=Classical.choice ‹Nonempty V›
    have ha:H.Adj (f none) (f (some v)):=(he _ _).mp trivial
    have hb:H.Adj (f (some v)) (f none):=(he _ _).mp trivial
    by_cases hv:f (some v) ∈ s
    · exact hn _ hh _ hv (hf.ne (by simp)) ⟨ha,hb⟩
    · exact hc _ hv _ hh hb
  have hout:∀ a,f a ∉ s:=by
    intro a ha
    have hrel:(cone G).Adj none a:=by cases a <;> trivial
    exact hc _ hnone _ ha ((he none a).mp hrel)
  let g:Option V→{w:W // w ∉ s}:=fun a=>⟨f a,hout a⟩
  have hgi:Function.Injective g:=fun a b h=>hf (congrArg Subtype.val h)
  have hb:=Fintype.card_le_of_injective g hgi
  simpa only [Fintype.card_subtype_compl,Fintype.card_coe] using hb
end U3DigraphCone
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem noRecip_on_subset (G:FinDigraph) (s:Finset (Fin (G.1+1))) (m:ℕ)
    (hs:s.card=m+1) (hn:noRecipD (classOf (induced G s m hs))):
    ∀ u ∈ s,∀ v ∈ s,u≠v→¬(G.2.Adj u v∧G.2.Adj v u):=by
  classical
  have hh:=(noRecip_class (induced G s m hs)).mp hn
  let e:=s.equivFinOfCardEq hs
  intro u hu v hv huv
  have hne:e ⟨u,hu⟩≠e ⟨v,hv⟩:=by
    intro h
    exact huv (congrArg Subtype.val (e.injective h))
  have hf:=hh (e ⟨u,hu⟩) (e ⟨v,hv⟩) hne
  simpa [induced,e] using hf
theorem noIsolates_on_subset (G:FinDigraph) (s:Finset (Fin (G.1+1))) (m:ℕ)
    (hs:s.card=m+1) (hn:profileD 0 (classOf (induced G s m hs))=0):
    ∀ u ∈ s,∃ w ∈ s,u≠w∧(G.2.Adj u w∨G.2.Adj w u):=by
  classical
  let H:=induced G s m hs
  intro u hu
  let e:=z1089 G s m hs
  let a:s:=⟨u,hu⟩
  have hna:¬ ((support G.2).induce (s:Set (Fin (G.1+1)))).IsIsolated a:=by
    intro h
    have hzero:=(e.symm.degree_eq a).trans h.degree_eq_zero
    have hiso:(support H.2).IsIsolated (e.symm a):=
      SimpleGraph.IsIsolated.of_degree_eq_zero (support H.2) (e.symm a) hzero
    exact profile_zero_no_isolate H hn _ hiso
  obtain ⟨b,hb⟩:∃ b:s,((support G.2).induce (s:Set (Fin (G.1+1)))).Adj a b:=by
    by_contra! h
    exact hna h
  exact ⟨b.val,b.property,hb.1,hb.2⟩
theorem cone_resistsBy (P:D→Prop) (hP:∀ y,P y→profileD 0 y=1)
    (marker x:D) (hn:noRecipD marker) (hni:profileD 0 marker=0):
    ResistsBy P marker (coneClass x):=by
  classical
  intro k hk ambient hfamily hcone
  obtain ⟨hrank,hsub,hext⟩:=hfamily
  obtain ⟨R,H,hR,hH,fR,hfR,heR⟩:=hsub
  obtain ⟨s,hs,hiso⟩:=z1136 fR hfR heR
  have hcopy:classOf (induced H s R.1 hs)=marker:=
    ((z1020 _ _).mpr hiso).symm.trans hR
  have hn':noRecipD (classOf (induced H s R.1 hs)):=(congrArg noRecipD hcopy).mpr hn
  have hni':profileD 0 (classOf (induced H s R.1 hs))=0:=by rwa [hcopy]
  have hext':ExtBy P (classOf (induced H s R.1 hs)) (classOf H):=
    (congrArg₂ (ExtBy P) hcopy hH).mpr hext
  have hnonisol:=noIsolates_on_subset H s R.1 hs hni'
  have hcross:=no_cross_of_extBy P hP H s R.1 hs hnonisol hext'
  obtain ⟨G,hG⟩:=z1048 x
  have hcsub:IsSubstructure (coneFin G) H:=by
    apply (sub_class _ _).mp
    exact (congrArg₂ SubLE (congrArg coneClass hG) hH).mpr hcone
  obtain ⟨f,hf,he⟩:=hcsub
  let e:=finSuccEquiv' (0:Fin (G.1+2))
  let g:Option (Fin (G.1+1))→Fin (H.1+1):=f ∘ e.symm
  have hgi:Function.Injective g:=hf.comp e.symm.injective
  have hge:∀ a b,(U3DigraphCone.cone G.2).Adj a b↔H.2.Adj (g a) (g b):=by
    intro a b
    have hh:=he (e.symm a) (e.symm b)
    change (U3DigraphCone.cone G.2).Adj (e (e.symm a)) (e (e.symm b))↔H.2.Adj (g a) (g b) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  have hb:=U3DigraphCone.cone_card_bound_noRecip G.2 H.2 s
    (noRecip_on_subset H s R.1 hs hn') (fun v hv u hu=>(hcross v hv u hu).1) g hgi hge
  have hb':G.1+2≤H.1+1-s.card:=by simpa only [Fintype.card_option,Fintype.card_fin] using hb
  have hms:s.card=rank marker:=hs.trans (congrArg rank hR)
  have has:H.1+1=rank ambient:=congrArg rank hH
  have hxs:G.1+2=rank (coneClass x):=congrArg rank (congrArg coneClass hG)
  omega
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphSmall
def mask4 (m:ℕ):PairIx 4→Fin 2:=
  fun p=>⟨m / 2^(pairEquiv4 p).val % 2,Nat.mod_lt _ (by decide)⟩
def mask5 (m:ℕ):PairIx 5→Fin 2:=
  fun p=>⟨m / 2^(pairEquiv5 p).val % 2,Nat.mod_lt _ (by decide)⟩
def z1033 {n:ℕ} (f:PairIx n→Fin 2):ℕ:=
  ∑ u:Fin n,8^(degreeOn f Finset.univ u)
def WeightIso {n:ℕ} (f g:PairIx n→Fin 2):Prop:=
  ∃ e:Equiv.Perm (Fin n),∀ u v,weight f u v=weight g (e u) (e v)
def weightIsoTest {n:ℕ} (f g:PairIx n→Fin 2):Bool:=
  (permsOfList (List.finRange n)).any (fun e=>(List.finRange n).all (fun u=>
    (List.finRange n).all (fun v=>decide (weight f u v=weight g (e u) (e v)))))
theorem z1056 {n:ℕ} (f g:PairIx n→Fin 2) (h:weightIsoTest f g=true):
    WeightIso f g:=by
  obtain ⟨e,_,he⟩:=List.any_eq_true.mp h
  refine ⟨e,?_⟩
  intro u v
  have hu:=List.all_eq_true.mp he u (by simp)
  exact of_decide_eq_true (List.all_eq_true.mp hu v (by simp))
def shapeImp {n:ℕ} (f g:PairIx n→Fin 2) (c:ℕ):Bool:=
  if z1033 f=c then weightIsoTest f g else true
def shapeFour (v:Fin 6→Fin 2):Bool:=
  let f:=v ∘ pairEquiv4
  shapeImp f (mask4 11) 536 && (shapeImp f (mask4 31) 1152 &&
    (shapeImp f (mask4 45) 256 && shapeImp f (mask4 37) 144))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_four_checked:z1001 2 6 shapeFour=true:=by decide +kernel
theorem shape_four (f:PairIx 4→Fin 2):
    (z1033 f=536→WeightIso f (mask4 11))∧
    (z1033 f=1152→WeightIso f (mask4 31))∧
    (z1033 f=256→WeightIso f (mask4 45))∧
    (z1033 f=144→WeightIso f (mask4 37)):=by
  have hh:=z1150 2 6 shapeFour shape_four_checked (f ∘ pairEquiv4.symm)
  have he:shapeImp f (mask4 11) 536=true∧(shapeImp f (mask4 31) 1152=true∧
      (shapeImp f (mask4 45) 256=true∧shapeImp f (mask4 37) 144=true)):=by
    simpa only [shapeFour,Function.comp_def,Equiv.symm_apply_apply,Bool.and_eq_true] using hh
  refine ⟨?_,?_,?_,?_⟩
  · intro h; apply z1056; simpa only [shapeImp,h,ite_true] using he.1
  · intro h; apply z1056; simpa only [shapeImp,h,ite_true] using he.2.1
  · intro h; apply z1056; simpa only [shapeImp,h,ite_true] using he.2.2.1
  · intro h; apply z1056; simpa only [shapeImp,h,ite_true] using he.2.2.2
def shapeFive (v:Fin 10→Fin 2):Bool:=
  let f:=v ∘ pairEquiv5
  shapeImp f (mask5 143) 1104 && shapeImp f (mask5 591) 4352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk0:z1001 2 3 (fun v=>shapeFive (z1000 0 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk1:z1001 2 3 (fun v=>shapeFive (z1000 1 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk2:z1001 2 3 (fun v=>shapeFive (z1000 2 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk3:z1001 2 3 (fun v=>shapeFive (z1000 3 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk4:z1001 2 3 (fun v=>shapeFive (z1000 4 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk5:z1001 2 3 (fun v=>shapeFive (z1000 5 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk6:z1001 2 3 (fun v=>shapeFive (z1000 6 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk7:z1001 2 3 (fun v=>shapeFive (z1000 7 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk8:z1001 2 3 (fun v=>shapeFive (z1000 8 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk9:z1001 2 3 (fun v=>shapeFive (z1000 9 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk10:z1001 2 3 (fun v=>shapeFive (z1000 10 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk11:z1001 2 3 (fun v=>shapeFive (z1000 11 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk12:z1001 2 3 (fun v=>shapeFive (z1000 12 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk13:z1001 2 3 (fun v=>shapeFive (z1000 13 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk14:z1001 2 3 (fun v=>shapeFive (z1000 14 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk15:z1001 2 3 (fun v=>shapeFive (z1000 15 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk16:z1001 2 3 (fun v=>shapeFive (z1000 16 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk17:z1001 2 3 (fun v=>shapeFive (z1000 17 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk18:z1001 2 3 (fun v=>shapeFive (z1000 18 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk19:z1001 2 3 (fun v=>shapeFive (z1000 19 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk20:z1001 2 3 (fun v=>shapeFive (z1000 20 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk21:z1001 2 3 (fun v=>shapeFive (z1000 21 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk22:z1001 2 3 (fun v=>shapeFive (z1000 22 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk23:z1001 2 3 (fun v=>shapeFive (z1000 23 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk24:z1001 2 3 (fun v=>shapeFive (z1000 24 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk25:z1001 2 3 (fun v=>shapeFive (z1000 25 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk26:z1001 2 3 (fun v=>shapeFive (z1000 26 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk27:z1001 2 3 (fun v=>shapeFive (z1000 27 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk28:z1001 2 3 (fun v=>shapeFive (z1000 28 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk29:z1001 2 3 (fun v=>shapeFive (z1000 29 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk30:z1001 2 3 (fun v=>shapeFive (z1000 30 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk31:z1001 2 3 (fun v=>shapeFive (z1000 31 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk32:z1001 2 3 (fun v=>shapeFive (z1000 32 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk33:z1001 2 3 (fun v=>shapeFive (z1000 33 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk34:z1001 2 3 (fun v=>shapeFive (z1000 34 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk35:z1001 2 3 (fun v=>shapeFive (z1000 35 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk36:z1001 2 3 (fun v=>shapeFive (z1000 36 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk37:z1001 2 3 (fun v=>shapeFive (z1000 37 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk38:z1001 2 3 (fun v=>shapeFive (z1000 38 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk39:z1001 2 3 (fun v=>shapeFive (z1000 39 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk40:z1001 2 3 (fun v=>shapeFive (z1000 40 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk41:z1001 2 3 (fun v=>shapeFive (z1000 41 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk42:z1001 2 3 (fun v=>shapeFive (z1000 42 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk43:z1001 2 3 (fun v=>shapeFive (z1000 43 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk44:z1001 2 3 (fun v=>shapeFive (z1000 44 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk45:z1001 2 3 (fun v=>shapeFive (z1000 45 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk46:z1001 2 3 (fun v=>shapeFive (z1000 46 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk47:z1001 2 3 (fun v=>shapeFive (z1000 47 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk48:z1001 2 3 (fun v=>shapeFive (z1000 48 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk49:z1001 2 3 (fun v=>shapeFive (z1000 49 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk50:z1001 2 3 (fun v=>shapeFive (z1000 50 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk51:z1001 2 3 (fun v=>shapeFive (z1000 51 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk52:z1001 2 3 (fun v=>shapeFive (z1000 52 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk53:z1001 2 3 (fun v=>shapeFive (z1000 53 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk54:z1001 2 3 (fun v=>shapeFive (z1000 54 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk55:z1001 2 3 (fun v=>shapeFive (z1000 55 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk56:z1001 2 3 (fun v=>shapeFive (z1000 56 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk57:z1001 2 3 (fun v=>shapeFive (z1000 57 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk58:z1001 2 3 (fun v=>shapeFive (z1000 58 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk59:z1001 2 3 (fun v=>shapeFive (z1000 59 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk60:z1001 2 3 (fun v=>shapeFive (z1000 60 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk61:z1001 2 3 (fun v=>shapeFive (z1000 61 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk62:z1001 2 3 (fun v=>shapeFive (z1000 62 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk63:z1001 2 3 (fun v=>shapeFive (z1000 63 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk64:z1001 2 3 (fun v=>shapeFive (z1000 64 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk65:z1001 2 3 (fun v=>shapeFive (z1000 65 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk66:z1001 2 3 (fun v=>shapeFive (z1000 66 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk67:z1001 2 3 (fun v=>shapeFive (z1000 67 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk68:z1001 2 3 (fun v=>shapeFive (z1000 68 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk69:z1001 2 3 (fun v=>shapeFive (z1000 69 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk70:z1001 2 3 (fun v=>shapeFive (z1000 70 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk71:z1001 2 3 (fun v=>shapeFive (z1000 71 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk72:z1001 2 3 (fun v=>shapeFive (z1000 72 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk73:z1001 2 3 (fun v=>shapeFive (z1000 73 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk74:z1001 2 3 (fun v=>shapeFive (z1000 74 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk75:z1001 2 3 (fun v=>shapeFive (z1000 75 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk76:z1001 2 3 (fun v=>shapeFive (z1000 76 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk77:z1001 2 3 (fun v=>shapeFive (z1000 77 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk78:z1001 2 3 (fun v=>shapeFive (z1000 78 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk79:z1001 2 3 (fun v=>shapeFive (z1000 79 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk80:z1001 2 3 (fun v=>shapeFive (z1000 80 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk81:z1001 2 3 (fun v=>shapeFive (z1000 81 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk82:z1001 2 3 (fun v=>shapeFive (z1000 82 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk83:z1001 2 3 (fun v=>shapeFive (z1000 83 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk84:z1001 2 3 (fun v=>shapeFive (z1000 84 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk85:z1001 2 3 (fun v=>shapeFive (z1000 85 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk86:z1001 2 3 (fun v=>shapeFive (z1000 86 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk87:z1001 2 3 (fun v=>shapeFive (z1000 87 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk88:z1001 2 3 (fun v=>shapeFive (z1000 88 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk89:z1001 2 3 (fun v=>shapeFive (z1000 89 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk90:z1001 2 3 (fun v=>shapeFive (z1000 90 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk91:z1001 2 3 (fun v=>shapeFive (z1000 91 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk92:z1001 2 3 (fun v=>shapeFive (z1000 92 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk93:z1001 2 3 (fun v=>shapeFive (z1000 93 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk94:z1001 2 3 (fun v=>shapeFive (z1000 94 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk95:z1001 2 3 (fun v=>shapeFive (z1000 95 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk96:z1001 2 3 (fun v=>shapeFive (z1000 96 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk97:z1001 2 3 (fun v=>shapeFive (z1000 97 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk98:z1001 2 3 (fun v=>shapeFive (z1000 98 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk99:z1001 2 3 (fun v=>shapeFive (z1000 99 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk100:z1001 2 3 (fun v=>shapeFive (z1000 100 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk101:z1001 2 3 (fun v=>shapeFive (z1000 101 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk102:z1001 2 3 (fun v=>shapeFive (z1000 102 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk103:z1001 2 3 (fun v=>shapeFive (z1000 103 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk104:z1001 2 3 (fun v=>shapeFive (z1000 104 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk105:z1001 2 3 (fun v=>shapeFive (z1000 105 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk106:z1001 2 3 (fun v=>shapeFive (z1000 106 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk107:z1001 2 3 (fun v=>shapeFive (z1000 107 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk108:z1001 2 3 (fun v=>shapeFive (z1000 108 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk109:z1001 2 3 (fun v=>shapeFive (z1000 109 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk110:z1001 2 3 (fun v=>shapeFive (z1000 110 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk111:z1001 2 3 (fun v=>shapeFive (z1000 111 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk112:z1001 2 3 (fun v=>shapeFive (z1000 112 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk113:z1001 2 3 (fun v=>shapeFive (z1000 113 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk114:z1001 2 3 (fun v=>shapeFive (z1000 114 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk115:z1001 2 3 (fun v=>shapeFive (z1000 115 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk116:z1001 2 3 (fun v=>shapeFive (z1000 116 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk117:z1001 2 3 (fun v=>shapeFive (z1000 117 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk118:z1001 2 3 (fun v=>shapeFive (z1000 118 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk119:z1001 2 3 (fun v=>shapeFive (z1000 119 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk120:z1001 2 3 (fun v=>shapeFive (z1000 120 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk121:z1001 2 3 (fun v=>shapeFive (z1000 121 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk122:z1001 2 3 (fun v=>shapeFive (z1000 122 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk123:z1001 2 3 (fun v=>shapeFive (z1000 123 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk124:z1001 2 3 (fun v=>shapeFive (z1000 124 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk125:z1001 2 3 (fun v=>shapeFive (z1000 125 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk126:z1001 2 3 (fun v=>shapeFive (z1000 126 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def shape_five_chunk127:z1001 2 3 (fun v=>shapeFive (z1000 127 v))=true:=by decide +kernel
def shape_five_chunks (p:Fin 128):z1001 2 3 (fun v=>shapeFive (z1000 p.val v))=true:=by
  fin_cases p
  · exact shape_five_chunk0
  · exact shape_five_chunk1
  · exact shape_five_chunk2
  · exact shape_five_chunk3
  · exact shape_five_chunk4
  · exact shape_five_chunk5
  · exact shape_five_chunk6
  · exact shape_five_chunk7
  · exact shape_five_chunk8
  · exact shape_five_chunk9
  · exact shape_five_chunk10
  · exact shape_five_chunk11
  · exact shape_five_chunk12
  · exact shape_five_chunk13
  · exact shape_five_chunk14
  · exact shape_five_chunk15
  · exact shape_five_chunk16
  · exact shape_five_chunk17
  · exact shape_five_chunk18
  · exact shape_five_chunk19
  · exact shape_five_chunk20
  · exact shape_five_chunk21
  · exact shape_five_chunk22
  · exact shape_five_chunk23
  · exact shape_five_chunk24
  · exact shape_five_chunk25
  · exact shape_five_chunk26
  · exact shape_five_chunk27
  · exact shape_five_chunk28
  · exact shape_five_chunk29
  · exact shape_five_chunk30
  · exact shape_five_chunk31
  · exact shape_five_chunk32
  · exact shape_five_chunk33
  · exact shape_five_chunk34
  · exact shape_five_chunk35
  · exact shape_five_chunk36
  · exact shape_five_chunk37
  · exact shape_five_chunk38
  · exact shape_five_chunk39
  · exact shape_five_chunk40
  · exact shape_five_chunk41
  · exact shape_five_chunk42
  · exact shape_five_chunk43
  · exact shape_five_chunk44
  · exact shape_five_chunk45
  · exact shape_five_chunk46
  · exact shape_five_chunk47
  · exact shape_five_chunk48
  · exact shape_five_chunk49
  · exact shape_five_chunk50
  · exact shape_five_chunk51
  · exact shape_five_chunk52
  · exact shape_five_chunk53
  · exact shape_five_chunk54
  · exact shape_five_chunk55
  · exact shape_five_chunk56
  · exact shape_five_chunk57
  · exact shape_five_chunk58
  · exact shape_five_chunk59
  · exact shape_five_chunk60
  · exact shape_five_chunk61
  · exact shape_five_chunk62
  · exact shape_five_chunk63
  · exact shape_five_chunk64
  · exact shape_five_chunk65
  · exact shape_five_chunk66
  · exact shape_five_chunk67
  · exact shape_five_chunk68
  · exact shape_five_chunk69
  · exact shape_five_chunk70
  · exact shape_five_chunk71
  · exact shape_five_chunk72
  · exact shape_five_chunk73
  · exact shape_five_chunk74
  · exact shape_five_chunk75
  · exact shape_five_chunk76
  · exact shape_five_chunk77
  · exact shape_five_chunk78
  · exact shape_five_chunk79
  · exact shape_five_chunk80
  · exact shape_five_chunk81
  · exact shape_five_chunk82
  · exact shape_five_chunk83
  · exact shape_five_chunk84
  · exact shape_five_chunk85
  · exact shape_five_chunk86
  · exact shape_five_chunk87
  · exact shape_five_chunk88
  · exact shape_five_chunk89
  · exact shape_five_chunk90
  · exact shape_five_chunk91
  · exact shape_five_chunk92
  · exact shape_five_chunk93
  · exact shape_five_chunk94
  · exact shape_five_chunk95
  · exact shape_five_chunk96
  · exact shape_five_chunk97
  · exact shape_five_chunk98
  · exact shape_five_chunk99
  · exact shape_five_chunk100
  · exact shape_five_chunk101
  · exact shape_five_chunk102
  · exact shape_five_chunk103
  · exact shape_five_chunk104
  · exact shape_five_chunk105
  · exact shape_five_chunk106
  · exact shape_five_chunk107
  · exact shape_five_chunk108
  · exact shape_five_chunk109
  · exact shape_five_chunk110
  · exact shape_five_chunk111
  · exact shape_five_chunk112
  · exact shape_five_chunk113
  · exact shape_five_chunk114
  · exact shape_five_chunk115
  · exact shape_five_chunk116
  · exact shape_five_chunk117
  · exact shape_five_chunk118
  · exact shape_five_chunk119
  · exact shape_five_chunk120
  · exact shape_five_chunk121
  · exact shape_five_chunk122
  · exact shape_five_chunk123
  · exact shape_five_chunk124
  · exact shape_five_chunk125
  · exact shape_five_chunk126
  · exact shape_five_chunk127
theorem shape_five_vector (v:Fin 10→Fin 2):shapeFive v=true:=by
  let pre:Fin 7→Fin 2:=fun i=>v ⟨i.val,by omega⟩
  let post:Fin 3→Fin 2:=fun i=>v ⟨i.val + 7,by omega⟩
  let p:=z1025 2 7 pre
  have hp:p < 128:=z1139 2 7 (by decide) pre
  have he:z1000 p post=v:=by
    funext i
    unfold z1000
    split_ifs with hi
    · apply Fin.ext
      exact z1054 2 7 (by decide) pre ⟨i.val,hi⟩
    · dsimp [post]
      apply congrArg v
      exact Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_gt hi))
  have h:=z1150 2 3 (fun w=>shapeFive (z1000 p w))
    (shape_five_chunks ⟨p,hp⟩) post
  rwa [he] at h
theorem shape_five (f:PairIx 5→Fin 2):
    (z1033 f=1104→WeightIso f (mask5 143))∧
    (z1033 f=4352→WeightIso f (mask5 591)):=by
  have hh:=shape_five_vector (f ∘ pairEquiv5.symm)
  have he:shapeImp f (mask5 143) 1104=true∧shapeImp f (mask5 591) 4352=true:=by
    simpa only [shapeFive,Function.comp_def,Equiv.symm_apply_apply,Bool.and_eq_true] using hh
  constructor
  · intro h; apply z1056; simpa only [shapeImp,h,ite_true] using he.1
  · intro h; apply z1056; simpa only [shapeImp,h,ite_true] using he.2
end U3DigraphSmall
namespace U3DigraphSmall
theorem weight_symmetric {n k:ℕ} (f:PairIx n→Fin k) (u v:Fin n):
    weight f u v=weight f v u:=by
  rcases lt_trichotomy u v with h | h | h
  · simp [weight,h,not_lt_of_gt h]
  · subst v; rfl
  · simp [weight,h,not_lt_of_gt h]
def z1007 {n:ℕ} (f:PairIx n→Fin 2):SimpleGraph (Fin n) where
  Adj u v:=weight f u v=1
  symm:=⟨fun u v h=>by rwa [weight_symmetric f v u]⟩
  loopless:=⟨by intro v; simp [weight]⟩
instance weightGraphDecidable {n:ℕ} (f:PairIx n→Fin 2):DecidableRel (z1007 f).Adj:=by
  intro u v
  change Decidable (weight f u v=1)
  infer_instance
theorem z1039 {n:ℕ} (G:SimpleGraph (Fin n)) (f:PairIx n→Fin 2)
    (h:WeightIso (z1027 G) f):Nonempty (G ≃g z1007 f):=by
  classical
  obtain ⟨e,he⟩:=h
  refine ⟨{toEquiv:=e,map_rel_iff':=?_}⟩
  intro u v
  change weight f (e u) (e v)=1↔G.Adj u v
  rw [← he,pairWeights_decode]
  by_cases h:G.Adj u v <;> simp [h]
theorem profile_code {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]:
    z1033 (z1027 G)=∑ u:Fin n,8^(G.degree u):=by
  classical
  simp only [z1033,degree_code]
theorem graph_shape_four (G:SimpleGraph (Fin 4)) [DecidableRel G.Adj]:
    ((∑ u:Fin 4,8^(G.degree u))=536→Nonempty (G ≃g z1007 (mask4 11)))∧
    ((∑ u:Fin 4,8^(G.degree u))=1152→Nonempty (G ≃g z1007 (mask4 31)))∧
    ((∑ u:Fin 4,8^(G.degree u))=256→Nonempty (G ≃g z1007 (mask4 45)))∧
    ((∑ u:Fin 4,8^(G.degree u))=144→Nonempty (G ≃g z1007 (mask4 37))):=by
  classical
  have hh:=shape_four (z1027 G)
  rw [profile_code G] at hh
  exact ⟨fun h=>z1039 G _ (hh.1 h),fun h=>z1039 G _ (hh.2.1 h),
    fun h=>z1039 G _ (hh.2.2.1 h),fun h=>z1039 G _ (hh.2.2.2 h)⟩
theorem graph_shape_five (G:SimpleGraph (Fin 5)) [DecidableRel G.Adj]:
    ((∑ u:Fin 5,8^(G.degree u))=1104→Nonempty (G ≃g z1007 (mask5 143)))∧
    ((∑ u:Fin 5,8^(G.degree u))=4352→Nonempty (G ≃g z1007 (mask5 591))):=by
  classical
  have hh:=shape_five (z1027 G)
  rw [profile_code G] at hh
  exact ⟨fun h=>z1039 G _ (hh.1 h),fun h=>z1039 G _ (hh.2 h)⟩
end U3DigraphSmall
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem row_profile_histogram {V:Type} [Fintype V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (hb:∀ v,G.degree v≤3):
    (∑ v:V,8^(G.degree v))=
      ∑ d:Fin 4,Fintype.card {v:V // G.degree v=d.val}*8^d.val:=by
  classical
  let tag:V→Fin 4:=fun v=>⟨G.degree v,by have:=hb v; omega⟩
  have hh:=Fintype.sum_fiberwise' tag (fun d:Fin 4=>(8:ℕ)^d.val)
  have hc:∀ d:Fin 4,Fintype.card {v:V // tag v=d}=Fintype.card {v:V // G.degree v=d.val}:=by
    intro d
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun v=>Fin.ext_iff)
  calc
    (∑ v:V,8^(G.degree v))=
        ∑ d:Fin 4,Fintype.card {v:V // tag v=d}*8^d.val:=by
      simpa only [tag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using hh.symm
    _=∑ d:Fin 4,Fintype.card {v:V // G.degree v=d.val}*8^d.val:=by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hc d]
noncomputable def rowCodeD (x:D):ℕ:=∑ d:Fin 4,profileD d.val x*8^d.val
noncomputable def rowRaw (G:FinDigraph):ℕ:=by
  classical
  exact ∑ v:Fin (G.1+1),8^((support G.2).degree v)
theorem z1109 (G:FinDigraph) (hb:maxD (classOf G)≤3):
    rowCodeD (classOf G)=rowRaw G:=by
  classical
  exact (row_profile_histogram (support G.2)
    (fun v=>((support G.2).degree_le_maxDegree v).trans hb)).symm
theorem rowCodeD_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (x:D) (hx:maxD x≤3):rowCodeD (φ x)=rowCodeD x:=by
  apply Finset.sum_congr rfl
  intro d hd
  rw [cubic_count_image φ hf x hx d]
def z1080 (m c:ℕ) (x:D):Prop:=rank x=m∧maxD x≤3∧rowCodeD x=c
theorem cubicShape_map (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (m c:ℕ) (x:D) (h:z1080 m c x):z1080 m c (φ x):=by
  refine ⟨?_,(cubic_image φ hf x).mpr h.2.1,?_⟩
  · rw [z1011]; exact h.1
  · rw [rowCodeD_image φ hf x h.2.1]; exact h.2.2
theorem cubicShape_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (m c:ℕ) (x:D):z1080 m c (φ x)↔z1080 m c x:=by
  constructor
  · intro h
    simpa only [RelIso.symm_apply_apply] using cubicShape_map φ.symm (symm_fix_small φ hf) m c (φ x) h
  · exact cubicShape_map φ hf m c x
def HasCubicShape (m c:ℕ) (x:D):Prop:=∃ y,SubLE y x∧z1080 m c y
theorem hasCubicShape_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (m c:ℕ) (x:D):HasCubicShape m c (φ x)↔HasCubicShape m c x:=by
  constructor
  · rintro ⟨y,hy,hs⟩
    refine ⟨φ.symm y,?_,?_⟩
    · simpa using φ.symm.map_rel_iff.mpr hy
    · exact (cubicShape_image φ hf m c (φ.symm y)).mp (by simpa using hs)
  · rintro ⟨y,hy,hs⟩
    exact ⟨φ y,φ.map_rel_iff.mpr hy,cubicShape_map φ hf m c y hs⟩
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliqueAttachment
variable {V:Type} (G:SimpleGraph V)
def diamond:SimpleGraph (Fin 4) where
  Adj i j:=i≠j∧¬((i=2∧j=3)∨(i=3∧j=2))
  symm:=⟨by
    intro i j h
    refine ⟨h.1.symm,?_⟩
    intro hh
    rcases hh with ⟨hj,hi⟩ | ⟨hj,hi⟩
    · exact h.2 (Or.inr ⟨hi,hj⟩)
    · exact h.2 (Or.inl ⟨hi,hj⟩)⟩
  loopless:=⟨by intro i h; exact h.1 rfl⟩
def NoDiamond:Prop:=¬∃ f:Fin 4→V,Function.Injective f∧
  ∀ i j,diamond.Adj i j↔G.Adj (f i) (f j)
theorem tuple4_injective (a b c d:V) (hab:a≠b) (hac:a≠c) (had:a≠d)
    (hbc:b≠c) (hbd:b≠d) (hcd:c≠d):Function.Injective ![a,b,c,d]:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
theorem clique_attachment_at_most_one {m:ℕ} (f:Fin m→V) (hf:Function.Injective f)
    (hcl:∀ a b,a≠b→G.Adj (f a) (f b))
    (z:V) (hz:∀ a,z≠f a) (hmiss:∃ c,¬G.Adj z (f c)) (hD:NoDiamond G):
    ∀ a b,G.Adj z (f a)→G.Adj z (f b)→a=b:=by
  intro a b ha hb
  by_contra hab
  obtain ⟨c,hc⟩:=hmiss
  have hac:a≠c:=by intro h; subst c; exact hc ha
  have hbc:b≠c:=by intro h; subst c; exact hc hb
  apply hD
  let t:Fin 4→V:=![f a,f b,z,f c]
  refine ⟨t,tuple4_injective _ _ _ _ (hf.ne hab) (hz a).symm (hf.ne hac)
    (hz b).symm (hf.ne hbc) (hz c),?_⟩
  have h01:=hcl a b hab
  have h03:=hcl a c hac
  have h13:=hcl b c hbc
  have ha':=ha.symm
  have hb':=hb.symm
  have h01':=h01.symm
  have h03':=h03.symm
  have h13':=h13.symm
  have hc':¬G.Adj (f c) z:=fun h=>hc h.symm
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [t,diamond,ha,hb,hc,ha',hb',h01,h03,h13,h01',h03',h13',hc']
end U3CliqueAttachment
namespace U3CliqueAttachment
instance diamondDecidable:DecidableRel diamond.Adj:=by
  intro i j
  change Decidable (i≠j∧¬((i=2∧j=3)∨(i=3∧j=2)))
  infer_instance
def diamond_max:diamond.maxDegree=3:=by decide +kernel
def diamond_row:(∑ i:Fin 4,8^(diamond.degree i))=1152:=by decide +kernel
end U3CliqueAttachment
namespace U3DigraphSmall
theorem diamond_template:z1007 (mask4 31)=U3CliqueAttachment.diamond:=by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel
end U3DigraphSmall
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment
theorem rowRaw_iso (G:FinDigraph) {W:Type} [Fintype W] (F:SimpleGraph W)
    [DecidableRel F.Adj] (e:support G.2 ≃g F):rowRaw G=∑ w:W,8^(F.degree w):=by
  classical
  apply Fintype.sum_equiv e.toEquiv
  intro v
  exact congrArg (fun k:ℕ=>8^k) (e.degree_eq v).symm
theorem cubicShape_diamond_iso (G:FinDigraph) (h:z1080 4 1152 (classOf G)):
    Nonempty (support G.2 ≃g diamond):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n=3:=by have hh:=h.1; change n+1=4 at hh; omega
  subst n
  have hc:rowRaw (⟨3,G⟩:FinDigraph)=1152:=
    (z1109 _ h.2.1).symm.trans h.2.2
  change (∑ v:Fin 4,8^((support G).degree v))=1152 at hc
  have hi:=(graph_shape_four (support G)).2.1 hc
  simpa only [diamond_template] using hi
theorem cubicShape_of_diamond_iso (G:FinDigraph) (e:support G.2 ≃g diamond):
    z1080 4 1152 (classOf G):=by
  classical
  have hc:=Fintype.card_congr e.toEquiv
  have hr:rank (classOf G)=4:=by simpa only [Fintype.card_fin,z1120] using hc
  have hm:maxD (classOf G)=3:=e.maxDegree_eq.trans diamond_max
  refine ⟨hr,by omega,?_⟩
  rw [z1109 G (by omega),rowRaw_iso G diamond e,diamond_row]
theorem z1125 (G:FinDigraph):
    NoDiamond (support G.2)↔¬HasCubicShape 4 1152 (classOf G):=by
  classical
  constructor
  · intro hND hHas
    obtain ⟨y,hy,hs⟩:=hHas
    obtain ⟨H,hH⟩:=z1048 y
    have hsH:z1080 4 1152 (classOf H):=by rwa [hH]
    obtain ⟨e⟩:=cubicShape_diamond_iso H hsH
    have hyH:SubLE (classOf H) (classOf G):=by rwa [hH]
    obtain ⟨f,hfi,he⟩:=(sub_class H G).mp hyH
    have hsupp:∀ a b,(support H.2).Adj a b↔(support G.2).Adj (f a) (f b):=by
      intro a b
      change (a≠b∧_)↔(f a≠f b∧_)
      rw [hfi.ne_iff,← he,← he]
    apply hND
    refine ⟨fun i=>f (e.symm i),hfi.comp e.symm.injective,?_⟩
    intro i j
    exact (e.symm.map_adj_iff (v:=i) (w:=j)).symm.trans (hsupp _ _)
  · intro hNo hD
    obtain ⟨f,hfi,he⟩:=hD
    let H:FinDigraph:=⟨3,⟨fun i j=>G.2.Adj (f i) (f j)⟩⟩
    have hsub:SubLE (classOf H) (classOf G):=
      (sub_class H G).mpr ⟨f,hfi,fun _ _=>Iff.rfl⟩
    have hiso:support H.2 ≃g diamond:={
      toEquiv:=Equiv.refl _
      map_rel_iff':=by
        intro i j
        change diamond.Adj i j↔(i≠j∧(G.2.Adj (f i) (f j)∨G.2.Adj (f j) (f i)))
        have hh:=he i j
        change diamond.Adj i j↔(f i≠f j∧_) at hh
        rwa [hfi.ne_iff] at hh }
    exact hNo ⟨classOf H,hsub,cubicShape_of_diamond_iso H hiso⟩
theorem noDiamond_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (G H:FinDigraph) (hH:classOf H=φ (classOf G)):
    NoDiamond (support H.2)↔NoDiamond (support G.2):=by
  rw [z1125,z1125,hH,hasCubicShape_image φ hf 4 1152]
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
def chainFin (n:ℕ) (p:Fin (n+1)→Prop):FinDigraph:=
  ⟨n,⟨fun u v=>u.val < v.val∨u=v∧p u⟩⟩
abbrev oneChain (n:ℕ) (i:Fin (n+1)):FinDigraph:=chainFin n (fun u=>u=i)
@[simp] theorem chain_loop (n:ℕ) (p:Fin (n+1)→Prop) (u:Fin (n+1)):
    (chainFin n p).2.Adj u u↔p u:=by simp [chainFin]
theorem chain_tournament (n:ℕ) (p:Fin (n+1)→Prop):Tournament (chainFin n p).2:=by
  intro u v hne
  change (u.val < v.val∨u=v∧p u)↔¬(v.val < u.val∨v=u∧p v)
  constructor
  · rintro (h | ⟨h,_⟩)
    · rintro (h' | ⟨h',_⟩) <;> omega
    · exact (hne h).elim
  · intro h
    exact Or.inl (by have:=u.isLt; have:=v.isLt; omega)
theorem chain_transitive (n:ℕ) (p:Fin (n+1)→Prop):
    z1045 (chainFin n p).2:=by
  intro u v w huv hvw huw h₁ h₂
  have h₁':u.val < v.val:=h₁.resolve_right (fun h=>huv h.1)
  have h₂':v.val < w.val:=h₂.resolve_right (fun h=>hvw h.1)
  exact Or.inl (lt_trans h₁' h₂')
@[simp] theorem oneChain_loops (n:ℕ) (i:Fin (n+1)):loopsD (classOf (oneChain n i))=1:=by
  classical
  let e:{v:Fin ((oneChain n i).1+1) // (oneChain n i).2.Adj v v} ≃ Fin 1:={
    toFun:=fun _=>0
    invFun:=fun _=>⟨i,Or.inr ⟨rfl,rfl⟩⟩
    left_inv:=by
      intro v
      apply Subtype.ext
      have hh:=v.property
      change v.val.val < v.val.val∨v.val=v.val∧v.val=i at hh
      exact ((hh.resolve_left (Nat.lt_irrefl _)).2).symm
    right_inv:=by intro v; exact Subsingleton.elim _ _ }
  simpa only [loopsD,loopCount,Fintype.card_fin] using Fintype.card_congr e
theorem one_loop_ordered (G:FinDigraph) (ht:Tournament G.2)
    (htr:z1045 G.2) (hl:loopsD (classOf G)=1):
    ∃ i:Fin (G.1+1),IsIsoRel (oneChain G.1 i) G:=by
  classical
  rcases G with ⟨n,G⟩
  change ∃ i:Fin (n+1),IsIsoRel (oneChain n i) ⟨n,G⟩
  obtain ⟨e,he⟩:=tournament_linearization ⟨n,G⟩ ht htr
  change Fin (n+1) ≃ Fin (n+1) at e
  change ∀ u v:Fin (n+1),u≠v→(G.Adj (e u) (e v)↔u.val < v.val) at he
  have hc:Fintype.card {v:Fin (n+1) // G.Adj v v}=1:=hl
  obtain ⟨v,hv⟩:=Fintype.card_eq_one_iff.mp hc
  let i:Fin (n+1):=e.symm v.val
  have hp:∀ u,G.Adj (e u) (e u)↔u=i:=by
    intro u
    constructor
    · intro h
      have hval:=congrArg Subtype.val (hv ⟨e u,h⟩)
      exact e.injective (hval.trans (e.apply_symm_apply v.val).symm)
    · rintro rfl
      simpa [i] using v.property
  refine ⟨i,?_⟩
  change ∃ e:Fin (n+1) ≃ Fin (n+1),∀ u w:Fin (n+1),
    (u.val < w.val∨u=w∧u=i)↔G.Adj (e u) (e w)
  refine ⟨e,?_⟩
  intro u w
  by_cases huw:u=w
  · subst w
    change (u.val < u.val∨u=u∧u=i)↔G.Adj (e u) (e u)
    simpa using (hp u).symm
  · change (u.val < w.val∨u=w∧u=i)↔G.Adj (e u) (e w)
    simpa only [huw,false_and,or_false] using (he u w huw).symm
theorem z1051 {m n:ℕ} {p:Fin (m+1)→Prop} {q:Fin (n+1)→Prop}
    (f:Fin (m+1)→Fin (n+1)) (hfi:Function.Injective f)
    (hf:∀ u v,(chainFin m p).2.Adj u v↔(chainFin n q).2.Adj (f u) (f v)):
    StrictMono f:=by
  intro u v huv
  change u.val < v.val at huv
  change (f u).val < (f v).val
  have h:(chainFin n q).2.Adj (f u) (f v):=(hf u v).mp (Or.inl huv)
  exact h.resolve_right (fun h=>(ne_of_lt huv) (congrArg Fin.val (hfi h.1)))
theorem z1061 {m n:ℕ} (f:Fin m→Fin n) (hf:StrictMono f) (i:Fin m):
    i.val≤(f i).val:=by
  classical
  have hs:(Finset.Iio i).image f ⊆ Finset.Iio (f i):=by
    intro v hv
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_Iio.mpr (hf (Finset.mem_Iio.mp hu))
  have hh:=Finset.card_le_card hs
  simpa only [Finset.card_image_of_injective _ hf.injective,Fin.card_Iio] using hh
theorem z1086 {m n:ℕ} (f:Fin (m+1)→Fin (n+1))
    (hf:StrictMono f) (i:Fin (m+1)):m-i.val≤n-(f i).val:=by
  let g:Fin (m+1)→Fin (n+1):=fun u=>Fin.rev (f (Fin.rev u))
  have hg:StrictMono g:=by
    intro u v huv
    have hh:Fin.rev v < Fin.rev u:=by simpa using huv
    have hh':=hf hh
    change Fin.rev (f (Fin.rev u)) < Fin.rev (f (Fin.rev v))
    simpa using hh'
  have hh:=z1061 g hg (Fin.rev i)
  simpa [g,Fin.val_rev] using hh
theorem oneChain_sub_iff {m n:ℕ} (i:Fin (m+1)) (j:Fin (n+1)):
    IsSubstructure (oneChain m i) (oneChain n j)↔
      i.val≤j.val∧m-i.val≤n-j.val:=by
  change (∃ f:Fin (m+1)→Fin (n+1),Function.Injective f∧
    ∀ u v,(u.val < v.val∨u=v∧u=i)↔((f u).val < (f v).val∨f u=f v∧f u=j))↔_
  constructor
  · rintro ⟨f,hfi,hf⟩
    have hmono:=z1051 (m:=m) (n:=n)
      (p:=fun u=>u=i) (q:=fun u=>u=j) f hfi hf
    have hloop:f i=j:=by
      have hh:=(hf i i).mp (Or.inr ⟨rfl,rfl⟩)
      simpa using hh
    exact ⟨by simpa [hloop] using z1061 f hmono i,
      by simpa [hloop] using z1086 f hmono i⟩
  · rintro ⟨hij,hends⟩
    let f:Fin (m+1)→Fin (n+1):=fun u=>⟨u.val+(j.val-i.val),by
      have hu:=u.isLt; have hi:=i.isLt; have hj:=j.isLt
      omega⟩
    have hfi:Function.Injective f:=by
      intro u v h
      apply Fin.ext
      have:=congrArg Fin.val h
      dsimp [f] at this
      omega
    refine ⟨f,hfi,?_⟩
    intro u v
    change (u.val < v.val∨u=v∧u=i)↔
      ((f u).val < (f v).val∨f u=f v∧f u=j)
    have hlt:(f u).val < (f v).val↔u.val < v.val:=by change u.val+_ < v.val+_↔u.val<v.val; omega
    have heq:f u=f v↔u=v:=hfi.eq_iff
    have hlo:f u=j↔u=i:=by
      constructor
      · intro h; apply Fin.ext
        have:=congrArg Fin.val h
        dsimp [f] at this
        omega
      · intro hu; apply Fin.ext
        have hval:=congrArg Fin.val hu
        change u.val+(j.val-i.val)=j.val
        omega
    rw [hlt,heq,hlo]
theorem z1146 {n:ℕ} (i j:Fin (n+1)):
    IsIsoRel (oneChain n i) (oneChain n j)↔i=j:=by
  constructor
  · intro h
    obtain ⟨hij,hr⟩:=(oneChain_sub_iff i j).mp (iso_sub h)
    apply Fin.ext
    have hi:=i.isLt; have hj:=j.isLt
    omega
  · rintro rfl
    exact iso_refl _
theorem adjacent_deck_injective {n:ℕ} (hn:2≤n) (i j:Fin (n+1))
    (h:∀ k:Fin n,(i.val=k.val∨i.val=k.val+1)↔(j.val=k.val∨j.val=k.val+1)):i=j:=by
  have no_lt (a b:Fin (n+1))
      (hab:∀ k:Fin n,(a.val=k.val∨a.val=k.val+1)↔(b.val=k.val∨b.val=k.val+1))
      (hlt:a.val < b.val):False:=by
    have han:a.val < n:=by have:=b.isLt; omega
    have hb:=(hab ⟨a.val,han⟩).mp (Or.inl rfl)
    change b.val=a.val∨b.val=a.val+1 at hb
    have hba:b.val=a.val+1:=by omega
    by_cases hap:0 < a.val
    · have hk:a.val-1 < n:=by omega
      have hh:b.val=a.val-1∨b.val=a.val-1+1:=
        (hab ⟨a.val-1,hk⟩).mp (Or.inr (by change a.val=a.val-1+1; omega))
      omega
    · have hh:a.val=1∨a.val=2:=
        (hab ⟨1,by omega⟩).mpr (Or.inl (by change b.val=1; omega))
      omega
  apply Fin.ext
  have h₁:¬ (i.val < j.val):=no_lt i j h
  have h₂:¬ (j.val < i.val):=no_lt j i (fun k=>(h k).symm)
  omega
theorem z1019 (x:D):∃ G:FinDigraph,classOf G=x:=by
  induction x using Quot.inductionOn with
  | h G=>exact ⟨G,rfl⟩
theorem oneChain_image (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x≤3→φ x=x):
    ∀ n (i:Fin (n+1)),φ (classOf (oneChain n i))=classOf (oneChain n i):=by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih=>
    intro i
    by_cases hsmall:N+1≤3
    · exact hf _ hsmall
    cases N with
    | zero=>omega
    | succ n=>
      obtain ⟨⟨m,H⟩,hH⟩:=z1019 (φ (classOf (oneChain (n+1) i)))
      have hm:m=n+1:=by
        have hh:=(congrArg rank hH).trans (z1011 φ _)
        change m+1=n+1+1 at hh
        omega
      subst m
      have ht:=(tournament_image φ hf (oneChain (n+1) i) ⟨n+1,H⟩ hH.symm).mpr
        (chain_tournament _ _)
      have htr:=(transitive_image φ hf (oneChain (n+1) i) ⟨n+1,H⟩ hH.symm).mpr
        (chain_transitive _ _)
      have hl:loopsD (classOf ⟨n+1,H⟩)=1:=by
        rw [hH,loops_image φ (hf unlooped (by change 1≤3; decide)),oneChain_loops]
      obtain ⟨j,hj⟩:=one_loop_ordered ⟨n+1,H⟩ ht htr hl
      change Fin (n+1+1) at j
      have heq:φ (classOf (oneChain (n+1) i))=classOf (oneChain (n+1) j):=
        hH.symm.trans ((z1020 _ _).mpr hj).symm
      have hij:i=j:=by
        apply adjacent_deck_injective (by omega)
        intro k
        have hh:=φ.map_rel_iff (a:=classOf (oneChain n k)) (b:=classOf (oneChain (n+1) i))
        rw [ih n (by omega) k,heq,sub_class,sub_class,oneChain_sub_iff,oneChain_sub_iff] at hh
        have hk:=k.isLt; have hi:=i.isLt; have hj:=j.isLt
        constructor
        · intro hi'
          have hki:k.val≤i.val∧n-k.val≤n+1-i.val:=by omega
          have hkj:=hh.mpr hki
          omega
        · intro hj'
          have hkj:k.val≤j.val∧n-k.val≤n+1-j.val:=by omega
          have hki:=hh.mp hkj
          omega
      subst j
      exact heq
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section Packaging
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
noncomputable def z1010 (V:Type) [Fintype V] [Nonempty V]:
    V ≃ Fin (Fintype.card V-1+1):=
  Fintype.equivFinOfCardEq (by have:=Fintype.card_pos (α:=V); omega)
noncomputable def packaged (G:Digraph V):FinDigraph:=
  ⟨Fintype.card V-1,⟨fun a b=>G.Adj ((z1010 V).symm a) ((z1010 V).symm b)⟩⟩
noncomputable def classOn (G:Digraph V):D:=classOf (packaged G)
@[simp] theorem z1028 (G:Digraph V):rank (classOn G)=Fintype.card V:=by
  change Fintype.card V-1+1=Fintype.card V
  have:=Fintype.card_pos (α:=V)
  omega
theorem z1046 (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v↔H.Adj (e u) (e v)):classOn G=classOn H:=by
  apply (z1020 _ _).mpr
  let f:=(z1010 V).symm.trans (e.trans (z1010 W))
  refine ⟨f,?_⟩
  intro a b
  change G.Adj ((z1010 V).symm a) ((z1010 V).symm b)↔
    H.Adj ((z1010 W).symm (f a)) ((z1010 W).symm (f b))
  simpa [f,Function.comp_def] using he ((z1010 V).symm a) ((z1010 V).symm b)
theorem z1021 (G:Digraph V) (H:Digraph W) (f:V→W)
    (hf:Function.Injective f) (he:∀ u v,G.Adj u v↔H.Adj (f u) (f v)):
    SubLE (classOn G) (classOn H):=by
  apply (sub_class _ _).mpr
  let g:=(z1010 W) ∘ f ∘ (z1010 V).symm
  refine ⟨g,(z1010 W).injective.comp (hf.comp (z1010 V).symm.injective),?_⟩
  intro a b
  change G.Adj ((z1010 V).symm a) ((z1010 V).symm b)↔
    H.Adj ((z1010 W).symm (g a)) ((z1010 W).symm (g b))
  simpa [g,Function.comp_def] using he ((z1010 V).symm a) ((z1010 V).symm b)
theorem z1017 (G:Digraph V) (H:Digraph W):
    SubLE (classOn G) (classOn H)↔
      ∃ f:V→W,Function.Injective f∧∀ u v,G.Adj u v↔H.Adj (f u) (f v):=by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩:=(sub_class _ _).mp h
    let g:=(z1010 W).symm ∘ f ∘ (z1010 V)
    refine ⟨g,(z1010 W).symm.injective.comp (hf.comp (z1010 V).injective),?_⟩
    intro u v
    have hh:=he (z1010 V u) (z1010 V v)
    change G.Adj u v↔H.Adj ((z1010 W).symm (f (z1010 V u))) ((z1010 W).symm (f (z1010 V v)))
    change G.Adj ((z1010 V).symm (z1010 V u)) ((z1010 V).symm (z1010 V v))↔H.Adj ((z1010 W).symm (f (z1010 V u))) ((z1010 W).symm (f (z1010 V v))) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · rintro ⟨f,hf,he⟩
    exact z1021 G H f hf he
theorem z1092 (G:Digraph V) (n:ℕ)
    (P:(Fin n→Fin n→Prop)→(Fin n→Fin n→Prop)→Prop):
    patternD n P (classOn G)↔z1071 G n P:=
  allPattern_equiv (packaged G).2 G (z1010 V).symm (fun _ _=>Iff.rfl) n P
theorem z1142 (G:Digraph V):loopsD (classOn G)=loopCount G:=
  loopCount_iso (packaged G).2 G (z1010 V).symm (fun _ _=>Iff.rfl)
theorem profile_classOn (G:Digraph V) (d:ℕ):profileD d (classOn G)=supportProfile G d:=
  supportProfile_iso (packaged G).2 G (z1010 V).symm (fun _ _=>Iff.rfl) d
end Packaging
theorem z1016 (G:FinDigraph):classOn G.2=classOf G:=by
  apply (z1020 _ _).mpr
  exact ⟨(z1010 (Fin (G.1+1))).symm,fun _ _=>Iff.rfl⟩
theorem cliqueBound_subset (G:FinDigraph) {N:ℕ} (hB:z1031 (classOf G) N)
    (s:Finset (Fin (G.1+1)))
    (hc:∀ u ∈ s,∀ v ∈ s,u≠v→G.2.Adj u v∨G.2.Adj v u):s.card≤N:=by
  classical
  by_cases hz:s.card=0
  · omega
  have hspos:0 < s.card:=by omega
  letI:Nonempty s:=Fintype.card_pos_iff.mp (by simpa using hspos)
  let K:Digraph s:=⟨fun u v=>G.2.Adj u.val v.val⟩
  have hsub:SubLE (classOn K) (classOf G):=by
    rw [← z1016 G]
    exact z1021 K G.2 Subtype.val Subtype.val_injective (fun _ _=>Iff.rfl)
  have hcomp:completeD (classOn K):=by
    change patternD 2 (fun E R=>¬E 0 1→R 0 1∨R 1 0) (classOn K)
    apply (z1092 K 2 (fun E R=>¬E 0 1→R 0 1∨R 1 0)).mpr
    intro f hne
    exact hc (f 0).val (f 0).property (f 1).val (f 1).property
      (fun h=>hne (Subtype.ext h))
  have hh:=hB _ hsub hcomp
  simpa only [z1028,Fintype.card_coe] using hh
theorem z1138 (G:FinDigraph) {N:ℕ}
    (hcl:z1034 G.2) (hB:z1031 (classOf G) N)
    (s:Finset (Fin (G.1+1))) (hs:s.card=N)
    (hc:∀ u ∈ s,∀ v ∈ s,u≠v→G.2.Adj u v∨G.2.Adj v u):
    ∀ v,v ∉ s→∀ u ∈ s,¬G.2.Adj v u∧¬G.2.Adj u v:=by
  classical
  intro v hvs u hus
  have hnvu:v≠u:=fun h=>hvs (h ▸ hus)
  have no_edge:¬(G.2.Adj v u∨G.2.Adj u v):=by
    intro he
    have hall:∀ w ∈ s,G.2.Adj v w∨G.2.Adj w v:=by
      intro w hws
      by_cases huw:u=w
      · simpa [huw] using he
      · exact hcl v u w hnvu huw (fun h=>hvs (h ▸ hws)) he (hc u hus w hws huw)
    have hcomp:∀ a ∈ insert v s,∀ b ∈ insert v s,a≠b→G.2.Adj a b∨G.2.Adj b a:=by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hav | has
      · subst a
        have hbs:=(Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
        exact hall b hbs
      · rcases Finset.mem_insert.mp hb with hbv | hbs
        · subst b
          exact (hall a has).symm
        · exact hc a has b hbs hab
    have hh:=cliqueBound_subset G hB (insert v s) hcomp
    rw [Finset.card_insert_of_notMem hvs,hs] at hh
    omega
  exact ⟨fun h=>no_edge (Or.inl h),fun h=>no_edge (Or.inr h)⟩
theorem z1119 (G:FinDigraph) {N:ℕ}
    (hcl:z1034 G.2) (hB:z1031 (classOf G) N)
    (s t:Finset (Fin (G.1+1))) (hs:s.card=N) (ht:t.card=N)
    (hsc:∀ u ∈ s,∀ v ∈ s,u≠v→G.2.Adj u v∨G.2.Adj v u)
    (htc:∀ u ∈ t,∀ v ∈ t,u≠v→G.2.Adj u v∨G.2.Adj v u):
    Disjoint s t∨s=t:=by
  classical
  by_cases hd:Disjoint s t
  · exact Or.inl hd
  obtain ⟨u,hus,hut⟩:=Finset.not_disjoint_iff.mp hd
  have hsub:t ⊆ s:=by
    intro v hvt
    by_contra hvs
    have hneq:v≠u:=fun h=>hvs (h ▸ hus)
    have hno:=z1138 G hcl hB s hs hsc v hvs u hus
    exact (htc v hvt u hut hneq).elim hno.1 hno.2
  have heq:t=s:=Finset.eq_of_subset_of_card_le hsub (by omega)
  exact Or.inr heq.symm
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem factor_embedding (A B C:FinDigraph)
    (f:Fin (A.1+1)→Fin (C.1+1)) (g:Fin (B.1+1)→Fin (C.1+1))
    (hf:Function.Injective f) (hg:Function.Injective g)
    (he:∀ a b,A.2.Adj a b↔C.2.Adj (f a) (f b))
    (he':∀ a b,B.2.Adj a b↔C.2.Adj (g a) (g b))
    (hinc:∀ a,∃ b,g b=f a):IsSubstructure A B:=by
  classical
  choose k hk using hinc
  refine ⟨k,?_,?_⟩
  · intro a b hab
    apply hf
    exact (hk a).symm.trans ((congrArg g hab).trans (hk b))
  · intro a b
    rw [he,he',hk,hk]
section Markers
variable {I:Type} [Fintype I] [Nonempty I]
def z1006 (N:ℕ) (color:I→Fin (N+1)):Digraph (I × Fin (N+1)) where
  Adj a b:=a.1=b.1∧(a.2.val < b.2.val∨a.2=b.2∧a.2=color a.1)
theorem marker_embeddings (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:FinDigraph) (hcl:z1034 G.2) (hB:z1031 (classOf G) (N+1))
    (hemb:∀ i:I,∃ f:Fin (N+1)→Fin (G.1+1),Function.Injective f∧
      ∀ a b,(a.val < b.val∨a=b∧a=color i)↔G.2.Adj (f a) (f b)):
    ∃ g:I × Fin (N+1)→Fin (G.1+1),Function.Injective g∧
      (∀ a b,(z1006 N color).Adj a b↔G.2.Adj (g a) (g b))∧
      (∀ v,(∀ a,v≠g a)→∀ a,¬G.2.Adj v (g a)∧¬G.2.Adj (g a) v):=by
  classical
  choose f hfi he using hemb
  let s:I→Finset (Fin (G.1+1)):=fun i=>Finset.univ.image (f i)
  have hmem (i:I) (a:Fin (N+1)):f i a ∈ s i:=
    Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hs (i:I):(s i).card=N+1:=by
    simpa [s] using Finset.card_image_of_injective Finset.univ (hfi i)
  have hcomp (i:I):∀ u ∈ s i,∀ v ∈ s i,u≠v→G.2.Adj u v∨G.2.Adj v u:=by
    intro u hu v hv huv
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hv
    have hab:a.val≠b.val:=by intro h; exact huv (congrArg (f i) (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hab with hab | hba
    · exact Or.inl ((he i a b).mp (Or.inl hab))
    · exact Or.inr ((he i b a).mp (Or.inl hba))
  have hsat (i:I):=z1138 G hcl hB (s i) (hs i) (hcomp i)
  have hdisj:∀ i j,i≠j→Disjoint (s i) (s j):=by
    intro i j hij
    rcases z1119 G hcl hB (s i) (s j)
        (hs i) (hs j) (hcomp i) (hcomp j) with hd | hsame
    · exact hd
    · have hinc:∀ a:Fin (N+1),∃ b:Fin (N+1),f j b=f i a:=by
        intro a
        have hh:f i a ∈ s j:=by rw [← hsame]; exact hmem i a
        obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hh
        exact ⟨b,hb⟩
      have hsub:=factor_embedding (oneChain N (color i)) (oneChain N (color j)) G
        (f i) (f j) (hfi i) (hfi j) (he i) (he j) hinc
      have hc:color i=color j:=(z1146 _ _).mp (sub_equal_size hsub rfl)
      exact (hij (hcolor hc)).elim
  have hcross:∀ i j,i≠j→∀ a b,¬G.2.Adj (f i a) (f j b):=by
    intro i j hij a b
    have hout:f i a ∉ s j:=by
      intro h
      exact Finset.disjoint_left.mp (hdisj i j hij) (hmem i a) h
    exact (hsat j _ hout _ (hmem j b)).1
  let g:I × Fin (N+1)→Fin (G.1+1):=fun v=>f v.1 v.2
  have hgi:Function.Injective g:=by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change f i a=f j b at h
    by_cases hij:i=j
    · subst j
      exact Prod.ext rfl (hfi i h)
    · have hh:f i a ∈ s j:=by rw [h]; exact hmem j b
      exact (Finset.disjoint_left.mp (hdisj i j hij) (hmem i a) hh).elim
  have hg:∀ a b,(z1006 N color).Adj a b↔G.2.Adj (g a) (g b):=by
    rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases hij:i=j
    · subst j
      change (i=i∧(a.val < b.val∨a=b∧a=color i))↔G.2.Adj (f i a) (f i b)
      simpa only [true_and] using he i a b
    · change (i=j∧_)↔G.2.Adj (f i a) (f j b)
      simp only [hij,false_and,false_iff]
      exact hcross i j hij a b
  refine ⟨g,hgi,hg,?_⟩
  intro v hv ⟨i,a⟩
  apply hsat i v
  · intro h
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp h
    exact hv (i,b) hb.symm
  · exact hmem i a
theorem marker_unique (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:FinDigraph) (hcl:z1034 G.2) (hB:z1031 (classOf G) (N+1))
    (hcard:G.1+1=Fintype.card I*(N+1))
    (hemb:∀ i:I,∃ f:Fin (N+1)→Fin (G.1+1),Function.Injective f∧
      ∀ a b,(a.val < b.val∨a=b∧a=color i)↔G.2.Adj (f a) (f b)):
    classOn (z1006 N color)=classOf G:=by
  classical
  obtain ⟨g,hgi,hg,_⟩:=marker_embeddings N color hcolor G hcl hB hemb
  have hgc:Fintype.card (I × Fin (N+1))=Fintype.card (Fin (G.1+1)):=by
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact hcard.symm
  let e:=Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hgc⟩)
  exact (z1046 (z1006 N color) G.2 e hg).trans (z1016 G)
end Markers
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section ClassOnPredicates
variable {V:Type} [Fintype V] [Nonempty V]
theorem z1130 (G:Digraph V):clusterD (classOn G)↔z1034 G:=by
  unfold clusterD
  rw [z1092]
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h _ _ _
theorem z1124 (G:Digraph V):noRecipD (classOn G)↔NoRecip G:=by
  unfold noRecipD
  rw [z1092]
  constructor
  · intro h u v
    exact h ![u,v]
  · intro h f
    exact h _ _
end ClassOnPredicates
section MarkerSource
variable {I:Type} [Fintype I] [Nonempty I]
theorem marker_cluster (N:ℕ) (color:I→Fin (N+1)):
    z1034 (z1006 N color):=by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ hab hbc hac h₁ h₂
  have hij:i=j:=h₁.elim (fun h=>h.1) (fun h=>h.1.symm)
  have hjk:j=k:=h₂.elim (fun h=>h.1) (fun h=>h.1.symm)
  subst j
  subst k
  have hval:a.val≠c.val:=by
    intro h
    exact hac (Prod.ext rfl (Fin.ext h))
  rcases Nat.lt_or_gt_of_ne hval with h | h
  · exact Or.inl ⟨rfl,Or.inl h⟩
  · exact Or.inr ⟨rfl,Or.inl h⟩
theorem marker_noRecip (N:ℕ) (color:I→Fin (N+1)):
    NoRecip (z1006 N color):=by
  rintro ⟨i,a⟩ ⟨j,b⟩ hab ⟨h₁,h₂⟩
  have hij:i=j:=h₁.1
  subst j
  have hne:a≠b:=fun h=>hab (Prod.ext rfl h)
  have hlt:a.val < b.val:=h₁.2.resolve_right (fun h=>hne h.1)
  have hgt:b.val < a.val:=h₂.2.resolve_right (fun h=>hne h.1.symm)
  omega
theorem marker_sub (N:ℕ) (color:I→Fin (N+1)) (i:I):
    SubLE (classOf (oneChain N (color i))) (classOn (z1006 N color)):=by
  rw [← z1016 (oneChain N (color i))]
  apply z1021 (oneChain N (color i)).2 (z1006 N color) (fun v=>(i,v))
  · intro a b h
    exact congrArg Prod.snd h
  · intro a b
    change (a.val < b.val∨a=b∧a=color i)↔(i=i∧(a.val < b.val∨a=b∧a=color i))
    exact ⟨fun h=>⟨rfl,h⟩,fun h=>h.2⟩
theorem marker_cliqueBound (N:ℕ) (color:I→Fin (N+1)):
    z1031 (classOn (z1006 N color)) (N+1):=by
  classical
  intro x hx hc
  obtain ⟨H,hH⟩:=z1019 x
  have hs:SubLE (classOn H.2) (classOn (z1006 N color)):=by
    rw [z1016,hH]
    exact hx
  obtain ⟨f,hf,he⟩:=(z1017 H.2 (z1006 N color)).mp hs
  have hcomplete:z1098 H.2:=(complete_class H).mp (by rwa [hH])
  let v0:Fin (H.1+1):=0
  have hconst:∀ u,(f u).1=(f v0).1:=by
    intro u
    by_cases hu:u=v0
    · rw [hu]
    · rcases hcomplete u v0 hu with h | h
      · exact ((he u v0).mp h).1
      · exact ((he v0 u).mp h).1.symm
  let g:Fin (H.1+1)→Fin (N+1):=fun u=>(f u).2
  have hgi:Function.Injective g:=by
    intro u v h
    apply hf
    exact Prod.ext ((hconst u).trans (hconst v).symm) h
  have hh:=Fintype.card_le_of_injective g hgi
  have hh':H.1+1≤N+1:=by simpa only [Fintype.card_fin] using hh
  have hh'':rank (classOf H)≤N+1:=hh'
  simpa only [hH] using hh''
theorem marker_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color):
    φ (classOn (z1006 N color))=classOn (z1006 N color):=by
  classical
  let M:=classOn (z1006 N color)
  obtain ⟨G,hG⟩:=z1019 (φ M)
  have hcl:z1034 G.2:=(cluster_class G).mp (by
    rw [hG]
    exact (cluster_image φ hf M).mpr ((z1130 _).mpr (marker_cluster N color)))
  have hB:z1031 (classOf G) (N+1):=by
    rw [hG]
    exact (z1131 φ hf M (N+1)).mpr (marker_cliqueBound N color)
  have hcard:G.1+1=Fintype.card I*(N+1):=by
    have hh:=(congrArg rank hG).trans (z1011 φ M)
    simpa only [M,z1120,z1028,Fintype.card_prod,Fintype.card_fin] using hh
  have hemb:∀ i:I,∃ f:Fin (N+1)→Fin (G.1+1),Function.Injective f∧
      ∀ a b,(a.val < b.val∨a=b∧a=color i)↔G.2.Adj (f a) (f b):=by
    intro i
    have hs:=φ.map_rel_iff.mpr (marker_sub N color i)
    rw [oneChain_image φ hf N (color i),← hG] at hs
    have hh:=(sub_class _ _).mp hs
    change (∃ f:Fin (N+1)→Fin (G.1+1),Function.Injective f∧
      ∀ a b,(a.val < b.val∨a=b∧a=color i)↔G.2.Adj (f a) (f b)) at hh
    exact hh
  have heq:=marker_unique N color hcolor G hcl hB hcard hemb
  exact hG.symm.trans heq.symm
end MarkerSource
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section OneExtra
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
def z1009 (G:Digraph V) (b:Prop):Digraph (Option V) where
  Adj u v:=match u,v with
    | none,none=>b
    | some u,some v=>G.Adj u v
    | _,_=>False
theorem z1076 (G:Digraph V) (H:Digraph W)
    (f:V→W) (hf:Function.Injective f)
    (he:∀ u v,G.Adj u v↔H.Adj (f u) (f v))
    (hc:Fintype.card W=Fintype.card V+1)
    (hx:∀ w,(∀ v,w≠f v)→∀ v,¬H.Adj w (f v)∧¬H.Adj (f v) w):
    ∃ b:Prop,classOn (z1009 G b)=classOn H:=by
  classical
  letI:Nonempty W:=Nonempty.map f inferInstance
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf hc
  have hz:∀ v,z≠f v:=by
    intro v h
    apply hz0
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,h.symm⟩
  let g:Option V→W:=fun a=>a.elim z f
  have hgi:Function.Injective g:=by
    intro a b h
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some b=>exact (hz b h).elim
    | some a=>
      cases b with
      | none=>exact (hz a h.symm).elim
      | some b=>exact congrArg some (hf h)
  have hgc:Fintype.card (Option V)=Fintype.card W:=by simpa using hc.symm
  let e:=Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hgc⟩)
  refine ⟨H.Adj z z,z1046 _ _ e ?_⟩
  intro a b
  cases a with
  | none=>
    cases b with
    | none=>rfl
    | some b=>exact ⟨False.elim,fun h=>(hx z hz b).1 h⟩
  | some a=>
    cases b with
    | none=>exact ⟨False.elim,fun h=>(hx z hz a).2 h⟩
    | some b=>exact he a b
theorem z1078 (G:Digraph V) (b:Prop) [Decidable b]:
    loopCount (z1009 G b)=loopCount G+(if b then 1 else 0):=by
  classical
  unfold loopCount
  rw [Fintype.card_subtype,Fintype.card_subtype]
  by_cases hb:b
  · have he:(Finset.univ.filter (fun v:Option V=>(z1009 G b).Adj v v))=
        Finset.insertNone (Finset.univ.filter (fun v:V=>G.Adj v v)):=by
      ext v
      cases v <;> simp [z1009,hb]
    rw [he,Finset.card_insertNone]
    simp [hb]
  · have he:(Finset.univ.filter (fun v:Option V=>(z1009 G b).Adj v v))=
        (Finset.univ.filter (fun v:V=>G.Adj v v)).map Function.Embedding.some:=by
      ext v
      cases v <;> simp [z1009,hb]
    rw [he,Finset.card_map]
    simp [hb]
end OneExtra
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section AddIsolatedPredicates
variable {V:Type} [Fintype V] [Nonempty V]
theorem addIsolated_cluster (G:Digraph V) (b:Prop) (hcl:z1034 G):
    z1034 (z1009 G b):=by
  rintro (_|u) (_|v) (_|w) huv hvw huw h₁ h₂ <;> simp_all [z1009]
  exact hcl u v w huv hvw huw h₁ h₂
theorem addIsolated_sub (G:Digraph V) (b:Prop):
    SubLE (classOn G) (classOn (z1009 G b)):=
  z1021 G (z1009 G b) some (Option.some_injective V) (fun _ _=>Iff.rfl)
theorem addIsolated_cliqueBound (G:Digraph V) (b:Prop) (N:ℕ) (hN:1≤N)
    (hB:z1031 (classOn G) N):z1031 (classOn (z1009 G b)) N:=by
  classical
  intro x hx hc
  by_cases hr:rank x≤N
  · exact hr
  obtain ⟨H,hH⟩:=z1019 x
  have hsize:2≤H.1+1:=by have hh:=congrArg rank hH; simp only [z1120] at hh; omega
  have hs:SubLE (classOn H.2) (classOn (z1009 G b)):=by rwa [z1016,hH]
  obtain ⟨f,hf,he⟩:=(z1017 H.2 (z1009 G b)).mp hs
  have hcomplete:z1098 H.2:=(complete_class H).mp (by rwa [hH])
  have hsome:∀ u,∃ v:V,f u=some v:=by
    intro u
    cases hfu:f u with
    | some v=>exact ⟨v,rfl⟩
    | none=>
      let v:Fin (H.1+1):=if u.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have huv:u≠v:=by
        intro hh
        have hv:=congrArg Fin.val hh
        have hv0:v.val=(if u.val=0 then (1:ℕ) else 0):=by
          by_cases hu:u.val=0 <;> simp [v,hu]
        rw [hv0] at hv
        split_ifs at hv <;> omega
      have hfv:f v≠none:=fun h=>huv (hf (hfu.trans h.symm))
      rcases hcomplete u v huv with hh | hh
      · have hh':=(he u v).mp hh
        cases hfv':f v with
        | none=>exact (hfv hfv').elim
        | some w=>simpa only [hfu,hfv',z1009] using hh'
      · have hh':=(he v u).mp hh
        cases hfv':f v with
        | none=>exact (hfv hfv').elim
        | some w=>simpa only [hfu,hfv',z1009] using hh'
  choose g hg using hsome
  have hgi:Function.Injective g:=by
    intro u v h
    apply hf
    rw [hg u,hg v,h]
  have hge:∀ u v,H.2.Adj u v↔G.Adj (g u) (g v):=by
    intro u v
    have hh:=he u v
    simpa only [hg u,hg v,z1009] using hh
  have hsub:SubLE x (classOn G):=by
    rw [← hH,← z1016 H]
    exact z1021 H.2 G g hgi hge
  exact hB x hsub hc
end AddIsolatedPredicates
section MarkerExtra
variable {I:Type} [Fintype I] [Nonempty I]
theorem marker_extra_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color) (b:Prop):
    φ (classOn (z1009 (z1006 N color) b))=
      classOn (z1009 (z1006 N color) b):=by
  classical
  let M:=z1006 N color
  let S:=classOn (z1009 M b)
  obtain ⟨G,hG⟩:=z1019 (φ S)
  have hcl:z1034 G.2:=(cluster_class G).mp (by
    rw [hG]
    exact (cluster_image φ hf S).mpr ((z1130 _).mpr
      (addIsolated_cluster M b (marker_cluster N color))))
  have hB:z1031 (classOf G) (N+1):=by
    rw [hG]
    exact (z1131 φ hf S (N+1)).mpr
      (addIsolated_cliqueBound M b (N+1) (by omega) (marker_cliqueBound N color))
  have hcard:G.1+1=Fintype.card (I × Fin (N+1))+1:=by
    have hh:=(congrArg rank hG).trans (z1011 φ S)
    simpa only [S,z1120,z1028,Fintype.card_option] using hh
  have hemb:∀ i:I,∃ f:Fin (N+1)→Fin (G.1+1),Function.Injective f∧
      ∀ a c,(a.val < c.val∨a=c∧a=color i)↔G.2.Adj (f a) (f c):=by
    intro i
    have hs:=φ.map_rel_iff.mpr (relation_trans (marker_sub N color i) (addIsolated_sub M b))
    rw [oneChain_image φ hf N (color i),← hG] at hs
    exact (sub_class _ _).mp hs
  obtain ⟨f,hfi,he,hx⟩:=marker_embeddings N color hcolor G hcl hB hemb
  obtain ⟨c,hc⟩:=z1076 M G.2 f hfi he (by simpa using hcard) hx
  have hl:loopCount (z1009 M c)=loopCount (z1009 M b):=by
    have hh:=congrArg loopsD (hc.trans (z1016 G))
    rw [z1142,hG,loops_image φ (hf unlooped (by decide)),z1142] at hh
    exact hh
  rw [z1078,z1078] at hl
  have hcb:(if c then 1 else 0:ℕ)=(if b then 1 else 0):=Nat.add_left_cancel hl
  have hp:c=b:=by
    apply propext
    by_cases hb:b <;> by_cases hc:c <;> simp_all only [hb,hc,ite_true,ite_false,zero_ne_one,one_ne_zero,iff_self]
  rw [hp] at hc
  exact hG.symm.trans (hc.trans (z1016 G)).symm
end MarkerExtra
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section MarkedGraph
variable {I:Type} [Fintype I] [Nonempty I]
def z1014 (N:ℕ) (color:I→Fin (N+1)) (G:Digraph I):
    Digraph ((I × Fin (N+2)) ⊕ I) where
  Adj u v:=match u,v with
    | Sum.inl (i,a),Sum.inl (j,b)=>
      i=j∧(a.val < b.val∨a=b∧a=(color i).succ)
    | Sum.inl (i,a),Sum.inr j=>i=j∧a.val=0
    | Sum.inr _,Sum.inl _=>False
    | Sum.inr i,Sum.inr j=>G.Adj i j
theorem marked_rank (N:ℕ) (color:I→Fin (N+1)) (G:Digraph I):
    rank (classOn (z1014 N color G))=Fintype.card I*(N+3):=by
  rw [z1028,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring
def z1103 (N:ℕ):(I × Fin (N+1)) ⊕ I→(I × Fin (N+2)) ⊕ I
  | Sum.inl (i,a)=>Sum.inl (i,a.succ)
  | Sum.inr i=>Sum.inr i
theorem puncturedEmbedding_injective (N:ℕ):Function.Injective (z1103 (I:=I) N):=by
  intro u v h
  cases u with
  | inl u=>
    rcases u with ⟨i,a⟩
    cases v with
    | inl v=>
      rcases v with ⟨j,b⟩
      have hh:=Sum.inl.inj h
      have hij:i=j:=congrArg Prod.fst hh
      have hab:a=b:=Fin.succ_inj.mp (congrArg Prod.snd hh)
      exact congrArg Sum.inl (Prod.ext hij hab)
    | inr v=>cases h
  | inr u=>
    cases v with
    | inl v=>cases h
    | inr v=>exact congrArg Sum.inr (Sum.inr.inj h)
theorem puncturedEmbedding_strong (N:ℕ) (color:I→Fin (N+1)) (G:Digraph I):
    ∀ u v,(U3DigraphCone.disjoint (z1006 N color) G).Adj u v↔
      (z1014 N color G).Adj (z1103 N u) (z1103 N v):=by
  intro u v
  cases u with
  | inl u=>
    rcases u with ⟨i,a⟩
    cases v with
    | inl v=>
      rcases v with ⟨j,b⟩
      change (i=j∧(a.val < b.val∨a=b∧a=color i))↔
        (i=j∧(a.succ.val < b.succ.val∨a.succ=b.succ∧a.succ=(color i).succ))
      simp only [Fin.val_succ,Fin.succ_inj,Nat.add_lt_add_iff_right]
    | inr v=>
      change False↔(i=v∧a.val+1=0)
      simp
  | inr u=>
    cases v with
    | inl v=>rfl
    | inr v=>rfl
theorem punctured_source_sub_marked (N:ℕ) (color:I→Fin (N+1)) (G:Digraph I):
    SubLE (classOn (U3DigraphCone.disjoint (z1006 N color) G))
      (classOn (z1014 N color G)):=
  z1021 _ _ (z1103 N) (puncturedEmbedding_injective N) (puncturedEmbedding_strong N color G)
end MarkedGraph
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section LeafGraphs
def leafGraph (N:ℕ) (color:Fin (N+1)) (b:Prop):Digraph (Option (Fin (N+1))) where
  Adj u v:=match u,v with
    | none,none=>b
    | some u,some v=>u.val < v.val∨u=v∧u=color
    | some u,none=>u.val=0
    | none,some _=>False
def NoDirPath {V:Type} (G:Digraph V):Prop:=∀ u v w,
  u≠v→v≠w→u≠w→G.Adj u v→G.Adj v w→
  ¬G.Adj v u→¬G.Adj w v→¬G.Adj u w→¬G.Adj w u→False
def NoInFork {V:Type} (G:Digraph V):Prop:=∀ u v w,
  u≠v→v≠w→u≠w→G.Adj u v→G.Adj w v→
  ¬G.Adj v u→¬G.Adj v w→¬G.Adj u w→¬G.Adj w u→False
theorem leaf_noDirPath (N:ℕ) (color:Fin (N+1)) (b:Prop):NoDirPath (leafGraph N color b):=by
  intro u v w huv hvw huw huvD hvwD hvu hwv huwD hwu
  cases u with
  | none=>
    cases v with
    | none=>exact huv rfl
    | some v=>exact huvD
  | some u=>
    cases v with
    | none=>
      cases w with
      | none=>exact hvw rfl
      | some w=>exact hvwD
    | some v=>
      have huv':u≠v:=fun h=>huv (congrArg some h)
      have huLt:u.val < v.val:=huvD.resolve_right (fun h=>huv' h.1)
      cases w with
      | none=>
        have hz:v.val=0:=hvwD
        omega
      | some w=>
        have hvw':v≠w:=fun h=>hvw (congrArg some h)
        have hvLt:v.val < w.val:=hvwD.resolve_right (fun h=>hvw' h.1)
        exact huwD (Or.inl (huLt.trans hvLt))
theorem leaf_noInFork (N:ℕ) (color:Fin (N+1)) (b:Prop):NoInFork (leafGraph N color b):=by
  intro u v w huv hvw huw huvD hwvD hvu hvwD huwD hwu
  cases v with
  | none=>
    cases u with
    | none=>exact huv rfl
    | some u=>
      cases w with
      | none=>exact hvw rfl
      | some w=>
        have hu0:u.val=0:=huvD
        have hw0:w.val=0:=hwvD
        exact huw (congrArg some (Fin.ext (hu0.trans hw0.symm)))
  | some v=>
    cases u with
    | none=>exact huvD
    | some u=>
      cases w with
      | none=>exact hwvD
      | some w=>
        have hne:u.val≠w.val:=fun h=>huw (congrArg some (Fin.ext h))
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact huwD (Or.inl h)
        · exact hwu (Or.inl h)
theorem leaf_noRecip (N:ℕ) (color:Fin (N+1)) (b:Prop):NoRecip (leafGraph N color b):=by
  intro u v huv ⟨huvD,hvuD⟩
  cases u with
  | none=>
    cases v with
    | none=>exact huv rfl
    | some v=>exact huvD
  | some u=>
    cases v with
    | none=>exact hvuD
    | some v=>
      have hne:u≠v:=fun h=>huv (congrArg some h)
      have huLt:u.val < v.val:=huvD.resolve_right (fun h=>hne h.1)
      have hvLt:v.val < u.val:=hvuD.resolve_right (fun h=>hne h.1.symm)
      omega
theorem leaf_loops (N:ℕ) (color:Fin (N+1)) (b:Prop) [Decidable b]:
    loopCount (leafGraph N color b)=1+(if b then 1 else 0):=by
  classical
  have hh:loopCount (leafGraph N color b)=loopCount (z1009 (oneChain N color).2 b):=by
    unfold loopCount
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun v=>by cases v <;> rfl)
  rw [hh,z1078]
  have hm:loopCount (oneChain N color).2=1:=oneChain_loops N color
  rw [hm]
end LeafGraphs
section MarkedLeaves
variable {I:Type} [Fintype I] [Nonempty I]
theorem marked_leaf_sub (N:ℕ) (color:I→Fin (N+1)) (G:Digraph I) (i:I):
    SubLE (classOn (leafGraph (N+1) (color i).succ (G.Adj i i)))
      (classOn (z1014 N color G)):=by
  let f:Option (Fin (N+2))→(I × Fin (N+2)) ⊕ I:=
    fun v=>match v with | none=>Sum.inr i | some a=>Sum.inl (i,a)
  apply z1021 _ _ f
  · intro u v h
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some v=>cases h
    | some u=>
      cases v with
      | none=>cases h
      | some v=>exact congrArg some (congrArg Prod.snd (Sum.inl.inj h))
  · intro u v
    cases u <;> cases v <;> simp only [f,leafGraph,z1014,true_and]
end MarkedLeaves
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
def dirPathPattern (E R:Fin 3→Fin 3→Prop):Prop:=
  ¬E 0 1→¬E 1 2→¬E 0 2→R 0 1→R 1 2→¬R 1 0→¬R 2 1→¬R 0 2→¬R 2 0→False
def z1106 (E R:Fin 3→Fin 3→Prop):Prop:=
  ¬E 0 1→¬E 1 2→¬E 0 2→R 0 1→R 2 1→¬R 1 0→¬R 1 2→¬R 0 2→¬R 2 0→False
theorem noDirPath_class (G:FinDigraph):patternD 3 dirPathPattern (classOf G)↔NoDirPath G.2:=by
  change z1071 G.2 3 dirPathPattern↔NoDirPath G.2
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h (f 0) (f 1) (f 2)
theorem noInFork_class (G:FinDigraph):patternD 3 z1106 (classOf G)↔NoInFork G.2:=by
  change z1071 G.2 3 z1106↔NoInFork G.2
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h (f 0) (f 1) (f 2)
section OrientLeaf
variable {V:Type} (G:Digraph V)
theorem unique_leaf_orientation (N:ℕ) (hN:1≤N) (color:Fin (N+1))
    (f:Fin (N+1)→V) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val∨a=b∧a=color)↔G.Adj (f a) (f b))
    (z:V) (hz:∀ a,z≠f a) (r:Fin (N+1))
    (hs:∀ a,(support G).Adj z (f a)↔a=r)
    (hnr:NoRecip G) (hp:NoDirPath G) (hF:NoInFork G):
    r.val=0∧G.Adj (f r) z∧¬G.Adj z (f r):=by
  have harc:∀ a b,a≠b→(G.Adj (f a) (f b)↔a.val < b.val):=by
    intro a b hab
    rw [← he]
    simp only [hab,false_and,or_false]
  have hnone:∀ a,a≠r→¬G.Adj z (f a)∧¬G.Adj (f a) z:=by
    intro a har
    have hno:¬(support G).Adj z (f a):=fun h=>har ((hs a).mp h)
    exact ⟨fun h=>hno ⟨hz a,Or.inl h⟩,fun h=>hno ⟨hz a,Or.inr h⟩⟩
  have hin:¬G.Adj z (f r):=by
    intro hin
    have hout:¬G.Adj (f r) z:=fun h=>hnr z (f r) (hz r) ⟨hin,h⟩
    let a:Fin (N+1):=if r.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have har:a≠r:=by
      intro h
      have hv:a.val=(if r.val=0 then (1:ℕ) else 0):=by
        by_cases hr:r.val=0 <;> simp [a,hr]
      have hh:=congrArg Fin.val h
      rw [hv] at hh
      split_ifs at hh <;> omega
    have hno:=hnone a har
    have hne:a.val≠r.val:=fun h=>har (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have ha:=(harc a r har).mpr h
      have hb:¬G.Adj (f r) (f a):=fun hh=>(not_lt_of_gt h) ((harc r a har.symm).mp hh)
      exact hF z (f r) (f a) (hz r) (hf.ne har.symm) (hz a) hin ha hout hb hno.1 hno.2
    · have ha:=(harc r a har.symm).mpr h
      have hb:¬G.Adj (f a) (f r):=fun hh=>(not_lt_of_gt h) ((harc a r har).mp hh)
      exact hp z (f r) (f a) (hz r) (hf.ne har.symm) (hz a) hin ha hout hb hno.1 hno.2
  have hout:G.Adj (f r) z:=((hs r).mpr rfl).2.resolve_left hin
  have hr0:r.val=0:=by
    by_contra hzero
    let a:Fin (N+1):=⟨0,Nat.succ_pos N⟩
    have har:a≠r:=by intro h; exact hzero (congrArg Fin.val h).symm
    have hlt:a.val < r.val:=by change 0 < r.val; omega
    have ha:=(harc a r har).mpr hlt
    have hb:¬G.Adj (f r) (f a):=fun h=>(not_lt_of_gt hlt) ((harc r a har.symm).mp h)
    have hno:=hnone a har
    exact hp (f a) (f r) z (hf.ne har) (hz r).symm (hz a).symm ha hout hb hin hno.2 hno.1
  exact ⟨hr0,hout,hin⟩
end OrientLeaf
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliqueAttachment
def diamond_two_neighbors:∀ i:Fin 4,∃ j k:Fin 4,j≠k∧diamond.Adj i j∧diamond.Adj i k:=by
  intro i
  fin_cases i
  · exact ⟨1,2,by decide,by simp [diamond],by simp [diamond]⟩
  · exact ⟨0,2,by decide,by simp [diamond],by simp [diamond]⟩
  · exact ⟨0,1,by decide,by simp [diamond],by simp [diamond]⟩
  · exact ⟨0,1,by decide,by simp [diamond],by simp [diamond]⟩
end U3CliqueAttachment
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliqueAttachment
theorem leaf_noDiamond (N:ℕ) (color:Fin (N+1)) (b:Prop):
    NoDiamond (support (leafGraph N color b)):=by
  classical
  rintro ⟨f,hf,he⟩
  let z:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  have hn:∀ v,(support (leafGraph N color b)).Adj none v→v=some z:=by
    intro v hv
    cases v with
    | none=>exact (hv.1 rfl).elim
    | some v=>
      have hz:v.val=0:=hv.2.resolve_left (fun h=>h)
      exact congrArg some (Fin.ext hz)
  by_cases hnone:∃ i,f i=none
  · obtain ⟨i,hi⟩:=hnone
    obtain ⟨j,k,hjk,hij,hik⟩:=diamond_two_neighbors i
    have hj:f j=some z:=hn _ (by rw [← hi]; exact (he i j).mp hij)
    have hk:f k=some z:=hn _ (by rw [← hi]; exact (he i k).mp hik)
    exact hjk (hf (hj.trans hk.symm))
  · have hsome:∀ i,∃ a,f i=some a:=by
      intro i
      cases hi:f i with
      | none=>exact (hnone ⟨i,hi⟩).elim
      | some a=>exact ⟨a,rfl⟩
    choose g hg using hsome
    have hne:g 2≠g 3:=by
      intro h
      have heq:(2:Fin 4)=3:=hf (by rw [hg 2,hg 3,h])
      exact (by decide:(2:Fin 4)≠3) heq
    have hval:(g 2).val≠(g 3).val:=fun h=>hne (Fin.ext h)
    have hs:(support (leafGraph N color b)).Adj (f 2) (f 3):=by
      rw [hg 2,hg 3]
      refine ⟨fun h=>hne (Option.some.inj h),?_⟩
      rcases Nat.lt_or_gt_of_ne hval with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    have hmiss:¬diamond.Adj 2 3:=by simp [diamond]
    exact hmiss ((he 2 3).mpr hs)
theorem leaf_not_cluster (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (b:Prop):
    ¬z1034 (leafGraph N color b):=by
  intro hc
  let a:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  let c:Fin (N+1):=⟨1,by omega⟩
  have hca:c≠a:=by intro h; have hh:=congrArg Fin.val h; change 1=0 at hh; omega
  have he:(leafGraph N color b).Adj (some a) (some c):=Or.inl (by change 0<1; decide)
  have hf:(leafGraph N color b).Adj (some a) none:=rfl
  have hn:=hc (some c) (some a) none (fun h=>hca (Option.some.inj h))
    (by intro h; cases h) (by intro h; cases h) (Or.inr he) (Or.inl hf)
  rcases hn with hn | hn
  · change 1=0 at hn
    omega
  · exact hn
theorem leaf_not_complete (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (b:Prop):
    ¬z1098 (leafGraph N color b):=by
  intro hc
  let c:Fin (N+1):=⟨1,by omega⟩
  have hn:=hc none (some c) (by intro h; cases h)
  rcases hn with hn | hn
  · exact hn
  · change 1=0 at hn
    omega
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliqueAttachment
theorem cliqueBound_nonNeighbor (G:FinDigraph) (N:ℕ)
    (hB:z1031 (classOf G) (N+1)) (f:Fin (N+1)→Fin (G.1+1))
    (hf:Function.Injective f) (hc:∀ a b,a≠b→(support G.2).Adj (f a) (f b))
    (z:Fin (G.1+1)) (hz:∀ a,z≠f a):∃ a,¬(support G.2).Adj z (f a):=by
  classical
  by_contra! hfull
  let s:=Finset.univ.image f
  have hs:s.card=N+1:=by simpa [s] using Finset.card_image_of_injective Finset.univ hf
  have hzs:z ∉ s:=by
    intro h
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h
    exact hz a ha.symm
  have hcl:∀ u ∈ insert z s,∀ v ∈ insert z s,u≠v→G.2.Adj u v∨G.2.Adj v u:=by
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with huz | hus
    · subst u
      have hvs:=(Finset.mem_insert.mp hv).resolve_left huv.symm
      obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hvs
      exact (hfull a).2
    · rcases Finset.mem_insert.mp hv with hvz | hvs
      · subst v
        obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hus
        exact (hfull a).2.symm
      · obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hus
        obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hvs
        have hab:a≠b:=fun h=>huv (congrArg f h)
        exact (hc a b hab).2
  have hh:=cliqueBound_subset G hB (insert z s) hcl
  rw [Finset.card_insert_of_notMem hzs,hs] at hh
  omega
theorem z1091 (G:FinDigraph) (N:ℕ)
    (hB:z1031 (classOf G) (N+1)) (hD:NoDiamond (support G.2))
    (f:Fin (N+1)→Fin (G.1+1)) (hf:Function.Injective f)
    (hc:∀ a b,a≠b→(support G.2).Adj (f a) (f b))
    (z:Fin (G.1+1)) (hz:∀ a,z≠f a):
    ∀ a b,(support G.2).Adj z (f a)→(support G.2).Adj z (f b)→a=b:=
  clique_attachment_at_most_one (support G.2) f hf hc z hz (cliqueBound_nonNeighbor G N hB f hf hc z hz) hD
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliqueAttachment
theorem oneChain_cluster (N:ℕ) (color:Fin (N+1)):z1034 (oneChain N color).2:=by
  intro u v w huv hvw huw huvD hvwD
  have hne:u.val≠w.val:=fun h=>huw (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
theorem leaf_characterization (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (G:FinDigraph)
    (hsize:G.1+1=N+2) (hB:z1031 (classOf G) (N+1))
    (hD:NoDiamond (support G.2)) (hcl:¬z1034 G.2)
    (hnr:NoRecip G.2) (hp:NoDirPath G.2) (hF:NoInFork G.2)
    (f:Fin (N+1)→Fin (G.1+1)) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val∨a=b∧a=color)↔G.2.Adj (f a) (f b)):
    ∃ b:Prop,classOf G=classOn (leafGraph N color b):=by
  classical
  have hcard:Fintype.card (Fin (G.1+1))=Fintype.card (Fin (N+1))+1:=by
    calc
      Fintype.card (Fin (G.1+1))=G.1+1:=Fintype.card_fin _
      _=N+2:=hsize
      _=Fintype.card (Fin (N+1))+1:=by rw [Fintype.card_fin]
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf hcard
  have hz:∀ a,z≠f a:=by
    intro a h
    exact hz0 (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h.symm⟩)
  have hcomplete:∀ a b,a≠b→(support G.2).Adj (f a) (f b):=by
    intro a b hab
    refine ⟨hf.ne hab,?_⟩
    have hne:a.val≠b.val:=fun h=>hab (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((he a b).mp (Or.inl h))
    · exact Or.inr ((he b a).mp (Or.inl h))
  have hsome:∃ r,(support G.2).Adj z (f r):=by
    by_contra! hnone
    have hno:∀ a,¬G.2.Adj z (f a)∧¬G.2.Adj (f a) z:=fun a=>
      ⟨fun h=>hnone a ⟨hz a,Or.inl h⟩,fun h=>hnone a ⟨hz a,Or.inr h⟩⟩
    have hx:∀ w,(∀ a,w≠f a)→∀ a,¬G.2.Adj w (f a)∧¬G.2.Adj (f a) w:=by
      intro w hw a
      have hw0:w ∉ Finset.univ.image f:=by
        intro h
        obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
        exact hw i hi.symm
      have hwz:=hzu w hw0
      simpa only [hwz] using hno a
    obtain ⟨b,hb⟩:=z1076 (oneChain N color).2 G.2 f hf he hcard hx
    have hc:=(z1130 _).mpr
      (addIsolated_cluster (oneChain N color).2 b (oneChain_cluster N color))
    have hc':clusterD (classOn G.2):=(congrArg clusterD hb).mp hc
    exact hcl ((z1130 G.2).mp hc')
  obtain ⟨r,hr⟩:=hsome
  have huniq:=z1091 G N hB hD f hf hcomplete z hz
  have hs:∀ a,(support G.2).Adj z (f a)↔a=r:=by
    intro a
    constructor
    · intro ha
      exact huniq a r ha hr
    · intro h
      rwa [h]
  obtain ⟨hr0,hout,hin⟩:=unique_leaf_orientation G.2 N hN color f hf he z hz r hs hnr hp hF
  have hinall:∀ a,¬G.2.Adj z (f a):=by
    intro a h
    by_cases ha:a=r
    · exact hin (by rwa [ha] at h)
    · exact ha ((hs a).mp ⟨hz a,Or.inl h⟩)
  let g:Option (Fin (N+1))→Fin (G.1+1):=fun a=>a.elim z f
  have hgi:Function.Injective g:=by
    intro a b h
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some b=>exact (hz b h).elim
    | some a=>
      cases b with
      | none=>exact (hz a h.symm).elim
      | some b=>exact congrArg some (hf h)
  have hgc:Fintype.card (Option (Fin (N+1)))=Fintype.card (Fin (G.1+1)):=by
    simpa only [Fintype.card_option] using hcard.symm
  let e:=Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hgc⟩)
  let b:=G.2.Adj z z
  have hge:∀ u v,(leafGraph N color b).Adj u v↔G.2.Adj (e u) (e v):=by
    intro u v
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some a=>exact ⟨False.elim,fun h=>hinall a h⟩
    | some a=>
      cases v with
      | none=>
        change a.val=0↔G.2.Adj (f a) z
        constructor
        · intro ha
          have har:a=r:=Fin.ext (ha.trans hr0.symm)
          rwa [har]
        · intro ha
          have har:a=r:=(hs a).mp ⟨hz a,Or.inr ha⟩
          rwa [har]
      | some a'=>exact he a a'
  have hh:=z1046 (leafGraph N color b) G.2 e hge
  exact ⟨b,(z1016 G).symm.trans hh.symm⟩
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliqueAttachment
theorem noDiamond_iso {V W:Type} (G:SimpleGraph V) (H:SimpleGraph W) (e:G ≃g H):
    NoDiamond G↔NoDiamond H:=by
  constructor
  · intro hG hH
    obtain ⟨f,hfi,he⟩:=hH
    apply hG
    refine ⟨e.symm ∘ f,e.symm.injective.comp hfi,?_⟩
    intro i j
    exact (he i j).trans (e.symm.map_adj_iff).symm
  · intro hH hG
    obtain ⟨f,hfi,he⟩:=hG
    apply hH
    refine ⟨e ∘ f,e.injective.comp hfi,?_⟩
    intro i j
    exact (he i j).trans (e.map_adj_iff).symm
end U3CliqueAttachment
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliqueAttachment
section ClassOnSmallPatterns
variable {V:Type} [Fintype V] [Nonempty V]
theorem complete_classOn (G:Digraph V):completeD (classOn G)↔z1098 G:=by
  unfold completeD
  rw [z1092]
  constructor
  · intro h u v
    exact h ![u,v]
  · intro h f
    exact h _ _
theorem noDirPath_classOn (G:Digraph V):patternD 3 dirPathPattern (classOn G)↔NoDirPath G:=by
  rw [z1092]
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h (f 0) (f 1) (f 2)
theorem noInFork_classOn (G:Digraph V):patternD 3 z1106 (classOn G)↔NoInFork G:=by
  rw [z1092]
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h (f 0) (f 1) (f 2)
end ClassOnSmallPatterns
theorem leaf_rank (N:ℕ) (color:Fin (N+1)) (b:Prop):
    rank (classOn (leafGraph N color b))=N+2:=by
  rw [z1028,Fintype.card_option,Fintype.card_fin]
theorem leaf_marker_sub (N:ℕ) (color:Fin (N+1)) (b:Prop):
    SubLE (classOf (oneChain N color)) (classOn (leafGraph N color b)):=by
  rw [← z1016 (oneChain N color)]
  exact z1021 (oneChain N color).2 _ some (Option.some_injective _) (fun _ _=>Iff.rfl)
theorem leaf_cliqueBound (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (b:Prop):
    z1031 (classOn (leafGraph N color b)) (N+1):=by
  intro x hx hc
  have hb:rank x≤N+2:=(sub_rank hx).trans_eq (leaf_rank N color b)
  by_contra h
  have hr:rank x=rank (classOn (leafGraph N color b)):=by rw [leaf_rank]; omega
  have hxs:=sub_rank_eq hx hr
  have hsource:completeD (classOn (leafGraph N color b)):=by rw [← hxs]; exact hc
  exact leaf_not_complete N hN color b ((complete_classOn _).mp hsource)
theorem leaf_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (b:Prop):
    φ (classOn (leafGraph N color b))=classOn (leafGraph N color b):=by
  classical
  let L:=leafGraph N color b
  let S:=classOn L
  let R:=packaged L
  obtain ⟨G,hG⟩:=z1048 (φ S)
  have hsize:G.1+1=N+2:=
    (congrArg rank hG).trans ((z1011 φ S).trans (leaf_rank N color b))
  have hB:z1031 (classOf G) (N+1):=
    (congrArg (fun x=>z1031 x (N+1)) hG).mpr
      ((z1131 φ hf S (N+1)).mpr (leaf_cliqueBound N hN color b))
  have e:support R.2 ≃g support L:=supportIso R.2 L (z1010 (Option (Fin (N+1)))).symm (fun _ _=>Iff.rfl)
  have hDR:NoDiamond (support R.2):=(noDiamond_iso _ _ e).mpr (leaf_noDiamond N color b)
  have hD:NoDiamond (support G.2):=(noDiamond_image φ hf R G hG).mpr hDR
  have hcl:¬z1034 G.2:=by
    intro hc
    have hh:=(cluster_class G).mpr hc
    have hh':=(congrArg clusterD hG).mp hh
    have hs:=(cluster_image φ hf S).mp hh'
    exact leaf_not_cluster N hN color b ((z1130 L).mp hs)
  have hnr:NoRecip G.2:=(noRecip_class G).mp
    ((congrArg noRecipD hG).mpr ((noRecip_image φ hf S).mpr
      ((z1124 L).mpr (leaf_noRecip N color b))))
  have hp:NoDirPath G.2:=(noDirPath_class G).mp
    ((congrArg (patternD 3 dirPathPattern) hG).mpr
      ((z1112 φ hf 3 (by decide) (by decide) dirPathPattern S).mpr
        ((noDirPath_classOn L).mpr (leaf_noDirPath N color b))))
  have hF:NoInFork G.2:=(noInFork_class G).mp
    ((congrArg (patternD 3 z1106) hG).mpr
      ((z1112 φ hf 3 (by decide) (by decide) z1106 S).mpr
        ((noInFork_classOn L).mpr (leaf_noInFork N color b))))
  have hs:=φ.map_rel_iff.mpr (leaf_marker_sub N color b)
  rw [oneChain_image φ hf N color,← hG] at hs
  obtain ⟨f,hfi,hfe⟩:=(sub_class (oneChain N color) G).mp hs
  obtain ⟨c,hc⟩:=leaf_characterization N hN color G hsize hB hD hcl hnr hp hF f hfi hfe
  have heq:φ S=classOn (leafGraph N color c):=hG.symm.trans hc
  have hl0:loopsD (φ S)=1+(if b then 1 else 0):=
    (loops_image φ (hf unlooped (by decide)) S).trans ((z1142 L).trans (leaf_loops N color b))
  have hl1:loopsD (classOn (leafGraph N color c))=1+(if c then 1 else 0):=
    (z1142 _).trans (leaf_loops N color c)
  have hbit:=Nat.add_left_cancel (hl0.symm.trans ((congrArg loopsD heq).trans hl1))
  have hcb:c=b:=by
    apply propext
    by_cases hb:b <;> by_cases hc:c <;>
      simp_all only [hb,hc,ite_true,ite_false,zero_ne_one,one_ne_zero,iff_self]
  simpa only [hcb] using heq
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section OutPendant
variable {V:Type}
def z1026 (G:Digraph V) (root:V) (b:Prop):Digraph (Option V) where
  Adj u v:=match u,v with
    | none,none=>b
    | some u,some v=>G.Adj u v
    | some u,none=>u=root
    | none,some _=>False
theorem outPendant_noRecip (G:Digraph V) (root:V) (b:Prop) (hn:NoRecip G):
    NoRecip (z1026 G root b):=by
  intro u v huv ⟨huvD,hvuD⟩
  cases u with
  | none=>
    cases v with
    | none=>exact huv rfl
    | some v=>exact huvD
  | some u=>
    cases v with
    | none=>exact hvuD
    | some v=>exact hn u v (fun h=>huv (congrArg some h)) ⟨huvD,hvuD⟩
theorem outPendant_noInFork (G:Digraph V) (root:V) (b:Prop) (hn:NoInFork G):
    NoInFork (z1026 G root b):=by
  intro u v w huv hvw huw huvD hwvD hvu hvwD huwD hwu
  cases v with
  | none=>
    cases u with
    | none=>exact huv rfl
    | some u=>
      cases w with
      | none=>exact hvw rfl
      | some w=>
        have hu:u=root:=huvD
        have hw:w=root:=hwvD
        exact huw (congrArg some (hu.trans hw.symm))
  | some v=>
    cases u with
    | none=>exact huvD
    | some u=>
      cases w with
      | none=>exact hwvD
      | some w=>
        exact hn u v w (fun h=>huv (congrArg some h))
          (fun h=>hvw (congrArg some h)) (fun h=>huw (congrArg some h)) huvD hwvD hvu hvwD huwD hwu
end OutPendant
section FinitePendant
variable {V:Type} [Fintype V] [Nonempty V]
theorem outPendant_sub (G:Digraph V) (root:V) (b:Prop):
    SubLE (classOn G) (classOn (z1026 G root b)):=
  z1021 G _ some (Option.some_injective V) (fun _ _=>Iff.rfl)
theorem outPendant_loops (G:Digraph V) (root:V) (b:Prop) [Decidable b]:
    loopCount (z1026 G root b)=loopCount G+(if b then 1 else 0):=by
  classical
  have hh:loopCount (z1026 G root b)=loopCount (z1009 G b):=by
    unfold loopCount
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun v=>by cases v <;> rfl)
  exact hh.trans (z1078 G b)
end FinitePendant
def maleGraph (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    Digraph (Option (Option (Fin (N+1)))):=z1026 (leafGraph N color b) none c
theorem male_noRecip (N:ℕ) (color:Fin (N+1)) (b c:Prop):NoRecip (maleGraph N color b c):=
  outPendant_noRecip _ _ _ (leaf_noRecip N color b)
theorem male_noInFork (N:ℕ) (color:Fin (N+1)) (b c:Prop):NoInFork (maleGraph N color b c):=
  outPendant_noInFork _ _ _ (leaf_noInFork N color b)
theorem male_leaf_sub (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    SubLE (classOn (leafGraph N color b)) (classOn (maleGraph N color b c)):=
  outPendant_sub _ _ _
theorem male_loops (N:ℕ) (color:Fin (N+1)) (b c:Prop) [Decidable b] [Decidable c]:
    loopCount (maleGraph N color b c)=1+(if b then 1 else 0)+(if c then 1 else 0):=by
  rw [maleGraph,outPendant_loops,leaf_loops]
section MarkedMale
variable {I:Type} [Fintype I] [Nonempty I]
end MarkedMale
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliqueAttachment
def z1018 {V W:Type} (G:SimpleGraph V) (F:SimpleGraph W):Prop:=
  ¬∃ f:W→V,Function.Injective f∧∀ i j,F.Adj i j↔G.Adj (f i) (f j)
end U3CliqueAttachment
namespace U3DigraphSmall
def claw_max:(z1007 (mask4 11)).maxDegree≤3:=by decide +kernel
def claw_row:(∑ i:Fin 4,8^((z1007 (mask4 11)).degree i))=536:=by decide +kernel
def square_max:(z1007 (mask4 45)).maxDegree≤3:=by decide +kernel
def square_row:(∑ i:Fin 4,8^((z1007 (mask4 45)).degree i))=256:=by decide +kernel
def bull_max:(z1007 (mask5 143)).maxDegree≤3:=by decide +kernel
def bull_row:(∑ i:Fin 5,8^((z1007 (mask5 143)).degree i))=1104:=by decide +kernel
end U3DigraphSmall
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment
theorem cubicShape_of_template_iso (n c:ℕ) (F:SimpleGraph (Fin (n+1))) [DecidableRel F.Adj]
    (hbound:F.maxDegree≤3) (hrow:(∑ i:Fin (n+1),8^(F.degree i))=c)
    (G:FinDigraph) (e:support G.2 ≃g F):z1080 (n+1) c (classOf G):=by
  classical
  have hc:=Fintype.card_congr e.toEquiv
  have hr:rank (classOf G)=n+1:=by simpa only [Fintype.card_fin,z1120] using hc
  have hm:maxD (classOf G)≤3:=e.maxDegree_eq.trans_le hbound
  refine ⟨hr,hm,?_⟩
  rw [z1109 G hm,rowRaw_iso G F e,hrow]
theorem z1113 (n c:ℕ) (F:SimpleGraph (Fin (n+1))) [DecidableRel F.Adj]
    (hbound:F.maxDegree≤3) (hrow:(∑ i:Fin (n+1),8^(F.degree i))=c)
    (hclass:∀ H:FinDigraph,z1080 (n+1) c (classOf H)→Nonempty (support H.2 ≃g F))
    (G:FinDigraph):z1018 (support G.2) F↔¬HasCubicShape (n+1) c (classOf G):=by
  classical
  constructor
  · intro hNo hHas
    obtain ⟨y,hy,hs⟩:=hHas
    obtain ⟨H,hH⟩:=z1048 y
    have hsH:z1080 (n+1) c (classOf H):=by rwa [hH]
    obtain ⟨e⟩:=hclass H hsH
    have hyH:SubLE (classOf H) (classOf G):=by rwa [hH]
    obtain ⟨f,hfi,he⟩:=(sub_class H G).mp hyH
    have hsupp:∀ a b,(support H.2).Adj a b↔(support G.2).Adj (f a) (f b):=by
      intro a b
      change (a≠b∧_)↔(f a≠f b∧_)
      rw [hfi.ne_iff,← he,← he]
    apply hNo
    refine ⟨fun i=>f (e.symm i),hfi.comp e.symm.injective,?_⟩
    intro i j
    exact (e.symm.map_adj_iff (v:=i) (w:=j)).symm.trans (hsupp _ _)
  · intro hNo hF
    obtain ⟨f,hfi,he⟩:=hF
    let H:FinDigraph:=⟨n,⟨fun i j=>G.2.Adj (f i) (f j)⟩⟩
    have hsub:SubLE (classOf H) (classOf G):=
      (sub_class H G).mpr ⟨f,hfi,fun _ _=>Iff.rfl⟩
    have hiso:support H.2 ≃g F:={
      toEquiv:=Equiv.refl _
      map_rel_iff':=by
        intro i j
        change F.Adj i j↔(i≠j∧(G.2.Adj (f i) (f j)∨G.2.Adj (f j) (f i)))
        have hh:=he i j
        change F.Adj i j↔(f i≠f j∧_) at hh
        rwa [hfi.ne_iff] at hh }
    exact hNo ⟨classOf H,hsub,cubicShape_of_template_iso n c F hbound hrow H hiso⟩
theorem noTemplate_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (n c:ℕ) (F:SimpleGraph (Fin (n+1))) [DecidableRel F.Adj]
    (hbound:F.maxDegree≤3) (hrow:(∑ i:Fin (n+1),8^(F.degree i))=c)
    (hclass:∀ H:FinDigraph,z1080 (n+1) c (classOf H)→Nonempty (support H.2 ≃g F))
    (G H:FinDigraph) (hH:classOf H=φ (classOf G)):
    z1018 (support H.2) F↔z1018 (support G.2) F:=by
  rw [z1113 n c F hbound hrow hclass,
    z1113 n c F hbound hrow hclass,hH,hasCubicShape_image φ hf (n+1) c]
theorem claw_classifier (G:FinDigraph) (h:z1080 4 536 (classOf G)):
    Nonempty (support G.2 ≃g z1007 (mask4 11)):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n=3:=by have hh:=h.1; change n+1=4 at hh; omega
  subst n
  have hc:rowRaw (⟨3,G⟩:FinDigraph)=536:=(z1109 _ h.2.1).symm.trans h.2.2
  exact (graph_shape_four (support G)).1 hc
theorem square_classifier (G:FinDigraph) (h:z1080 4 256 (classOf G)):
    Nonempty (support G.2 ≃g z1007 (mask4 45)):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n=3:=by have hh:=h.1; change n+1=4 at hh; omega
  subst n
  have hc:rowRaw (⟨3,G⟩:FinDigraph)=256:=(z1109 _ h.2.1).symm.trans h.2.2
  exact (graph_shape_four (support G)).2.2.1 hc
theorem bull_classifier (G:FinDigraph) (h:z1080 5 1104 (classOf G)):
    Nonempty (support G.2 ≃g z1007 (mask5 143)):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n=4:=by have hh:=h.1; change n+1=5 at hh; omega
  subst n
  have hc:rowRaw (⟨4,G⟩:FinDigraph)=1104:=(z1109 _ h.2.1).symm.trans h.2.2
  exact (graph_shape_five (support G)).1 hc
theorem noClaw_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (G H:FinDigraph) (hH:classOf H=φ (classOf G)):
    z1018 (support H.2) (z1007 (mask4 11))↔z1018 (support G.2) (z1007 (mask4 11)):=
  noTemplate_image φ hf 3 536 _ claw_max claw_row claw_classifier G H hH
theorem noSquare_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (G H:FinDigraph) (hH:classOf H=φ (classOf G)):
    z1018 (support H.2) (z1007 (mask4 45))↔z1018 (support G.2) (z1007 (mask4 45)):=
  noTemplate_image φ hf 3 256 _ square_max square_row square_classifier G H hH
theorem noBull_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (G H:FinDigraph) (hH:classOf H=φ (classOf G)):
    z1018 (support H.2) (z1007 (mask5 143))↔z1018 (support G.2) (z1007 (mask5 143)):=
  noTemplate_image φ hf 4 1104 _ bull_max bull_row bull_classifier G H hH
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphSmall
def square_minTwo:∀ i:Fin 4,∃ j k:Fin 4,j≠k∧
    (z1007 (mask4 45)).Adj i j∧(z1007 (mask4 45)).Adj i k:=by decide +kernel
def square_nonedge:¬(z1007 (mask4 45)).Adj 0 2:=by decide +kernel
def bull_del_nonedge:∀ i:Fin 5,∃ j k:Fin 5,j≠k∧j≠i∧k≠i∧
    ¬(z1007 (mask5 143)).Adj j k:=by decide +kernel
end U3DigraphSmall
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment
section AvoidPendant
variable {V:Type} (G:Digraph V)
theorem z1067 {n:ℕ} (F:SimpleGraph (Fin n))
    (hmin:∀ i,∃ j k,j≠k∧F.Adj i j∧F.Adj i k)
    (root:V) (b:Prop) (hNo:z1018 (support G) F):
    z1018 (support (z1026 G root b)) F:=by
  classical
  rintro ⟨f,hf,he⟩
  have hn:∀ v,(support (z1026 G root b)).Adj none v→v=some root:=by
    intro v hv
    cases v with
    | none=>exact (hv.1 rfl).elim
    | some v=>
      have hr:v=root:=hv.2.resolve_left (fun h=>h)
      exact congrArg some hr
  by_cases hnone:∃ i,f i=none
  · obtain ⟨i,hi⟩:=hnone
    obtain ⟨j,k,hjk,hij,hik⟩:=hmin i
    have hj:f j=some root:=hn _ (by rw [← hi]; exact (he i j).mp hij)
    have hk:f k=some root:=hn _ (by rw [← hi]; exact (he i k).mp hik)
    exact hjk (hf (hj.trans hk.symm))
  · have hsome:∀ i,∃ a,f i=some a:=by
      intro i
      cases hi:f i with
      | none=>exact (hnone ⟨i,hi⟩).elim
      | some a=>exact ⟨a,rfl⟩
    choose g hg using hsome
    apply hNo
    refine ⟨g,?_,?_⟩
    · intro i j h
      apply hf
      rw [hg i,hg j,h]
    · intro i j
      have hh:=he i j
      rw [hg i,hg j] at hh
      simpa only [support,z1026,ne_eq,Option.some.injEq] using hh
theorem outPendant_avoids_of_del_nonedge {n:ℕ} (hn:0 < n) (F:SimpleGraph (Fin n))
    (hdel:∀ i,∃ j k,j≠k∧j≠i∧k≠i∧¬F.Adj j k)
    (hcomplete:∀ u v,u≠v→(support G).Adj u v) (root:V) (b:Prop):
    z1018 (support (z1026 G root b)) F:=by
  classical
  rintro ⟨f,hf,he⟩
  have hi:∃ i:Fin n,∀ j,j≠i→f j≠none:=by
    by_cases hnone:∃ i,f i=none
    · obtain ⟨i,hi⟩:=hnone
      exact ⟨i,fun j hji hj=>hji (hf (hj.trans hi.symm))⟩
    · exact ⟨⟨0,hn⟩,fun j hji hj=>hnone ⟨j,hj⟩⟩
  obtain ⟨i,hi⟩:=hi
  obtain ⟨j,k,hjk,hji,hki,hmiss⟩:=hdel i
  cases hj:f j with
  | none=>exact (hi j hji hj).elim
  | some a=>
    cases hk:f k with
    | none=>exact (hi k hki hk).elim
    | some b'=>
      have hab:a≠b':=by
        intro h
        exact hjk (hf (hj.trans ((congrArg some h).trans hk.symm)))
      have habD:=hcomplete a b' hab
      have hadj:(support (z1026 G root b)).Adj (f j) (f k):=by
        rw [hj,hk]
        exact ⟨fun h=>hab (Option.some.inj h),habD.2⟩
      exact hmiss ((he j k).mpr hadj)
end AvoidPendant
theorem leaf_outPendant_eq (N:ℕ) (color:Fin (N+1)) (b:Prop):
    leafGraph N color b=z1026 (oneChain N color).2 ⟨0,Nat.succ_pos N⟩ b:=by
  ext u v
  cases u with
  | none=>cases v <;> rfl
  | some u=>
    cases v with
    | none=>
      change u.val=0↔u=(⟨0,Nat.succ_pos N⟩:Fin (N+1))
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    | some v=>rfl
theorem z1123 (N:ℕ) (color:Fin (N+1)):
    ∀ u v,u≠v→(support (oneChain N color).2).Adj u v:=by
  intro u v huv
  refine ⟨huv,?_⟩
  have hne:u.val≠v.val:=fun h=>huv (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
theorem leaf_noBull (N:ℕ) (color:Fin (N+1)) (b:Prop):
    z1018 (support (leafGraph N color b)) (z1007 (mask5 143)):=by
  rw [leaf_outPendant_eq]
  exact outPendant_avoids_of_del_nonedge _ (by decide) _ bull_del_nonedge (z1123 N color) _ _
theorem leaf_noSquare (N:ℕ) (color:Fin (N+1)) (b:Prop):
    z1018 (support (leafGraph N color b)) (z1007 (mask4 45)):=by
  rw [leaf_outPendant_eq]
  apply z1067 _ _ square_minTwo
  rintro ⟨f,hfi,he⟩
  exact square_nonedge ((he 0 2).mpr (z1123 N color _ _ (hfi.ne (by decide))))
theorem male_noSquare (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    z1018 (support (maleGraph N color b c)) (z1007 (mask4 45)):=
  z1067 _ _ square_minTwo _ _ (leaf_noSquare N color b)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliqueAttachment
def ProtectedTemplate {n:ℕ} (F:SimpleGraph (Fin n)):Prop:=∀ i,
  (∃ j k,j≠k∧F.Adj i j∧F.Adj i k)∨
  (∃ j a b c,F.Adj i j∧a≠b∧a≠c∧b≠c∧F.Adj j a∧F.Adj j b∧F.Adj j c)
end U3CliqueAttachment
namespace U3DigraphSmall
open U3CliqueAttachment
def bull_protected:ProtectedTemplate (z1007 (mask5 143)):=by
  unfold ProtectedTemplate
  decide +kernel
end U3DigraphSmall
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment
section ProtectedPendant
variable {V:Type} (G:Digraph V) (root:V) (bit:Prop)
theorem outPendant_root_neighbors_two
    (hroot:∀ a b,(support G).Adj root a→(support G).Adj root b→a=b):
    ∀ u v w,(support (z1026 G root bit)).Adj (some root) u→
      (support (z1026 G root bit)).Adj (some root) v→
      (support (z1026 G root bit)).Adj (some root) w→u=v∨u=w∨v=w:=by
  have hold:∀ a,(support (z1026 G root bit)).Adj (some root) (some a)→(support G).Adj root a:=by
    intro a h
    exact ⟨fun hh=>h.1 (congrArg some hh),h.2⟩
  intro u v w hu hv hw
  cases u with
  | none=>
    cases v with
    | none=>exact Or.inl rfl
    | some v=>
      cases w with
      | none=>exact Or.inr (Or.inl rfl)
      | some w=>exact Or.inr (Or.inr (congrArg some (hroot v w (hold v hv) (hold w hw))))
  | some u=>
    cases v with
    | none=>
      cases w with
      | none=>exact Or.inr (Or.inr rfl)
      | some w=>exact Or.inr (Or.inl (congrArg some (hroot u w (hold u hu) (hold w hw))))
    | some v=>exact Or.inl (congrArg some (hroot u v (hold u hu) (hold v hv)))
theorem outPendant_avoids_protected {n:ℕ} (F:SimpleGraph (Fin n)) (hprot:ProtectedTemplate F)
    (hroot:∀ a b,(support G).Adj root a→(support G).Adj root b→a=b)
    (hNo:z1018 (support G) F):z1018 (support (z1026 G root bit)) F:=by
  classical
  rintro ⟨f,hf,he⟩
  have hn:∀ v,(support (z1026 G root bit)).Adj none v→v=some root:=by
    intro v hv
    cases v with
    | none=>exact (hv.1 rfl).elim
    | some v=>
      have hr:v=root:=hv.2.resolve_left (fun h=>h)
      exact congrArg some hr
  by_cases hnone:∃ i,f i=none
  · obtain ⟨i,hi⟩:=hnone
    rcases hprot i with ⟨j,k,hjk,hij,hik⟩ | ⟨j,a,b,c,hij,hab,hac,hbc,hja,hjb,hjc⟩
    · have hj:f j=some root:=hn _ (by rw [← hi]; exact (he i j).mp hij)
      have hk:f k=some root:=hn _ (by rw [← hi]; exact (he i k).mp hik)
      exact hjk (hf (hj.trans hk.symm))
    · have hj:f j=some root:=hn _ (by rw [← hi]; exact (he i j).mp hij)
      have ha':=(he j a).mp hja
      have hb':=(he j b).mp hjb
      have hc':=(he j c).mp hjc
      rw [hj] at ha' hb' hc'
      rcases outPendant_root_neighbors_two G root bit hroot (f a) (f b) (f c) ha' hb' hc' with h | h | h
      · exact hab (hf h)
      · exact hac (hf h)
      · exact hbc (hf h)
  · have hsome:∀ i,∃ a,f i=some a:=by
      intro i
      cases hi:f i with
      | none=>exact (hnone ⟨i,hi⟩).elim
      | some a=>exact ⟨a,rfl⟩
    choose g hg using hsome
    apply hNo
    refine ⟨g,?_,?_⟩
    · intro i j h
      apply hf
      rw [hg i,hg j,h]
    · intro i j
      have hh:=he i j
      rw [hg i,hg j] at hh
      simpa only [support,z1026,ne_eq,Option.some.injEq] using hh
end ProtectedPendant
theorem leaf_root_neighbors_unique (N:ℕ) (color:Fin (N+1)) (bit:Prop):
    ∀ u v,(support (leafGraph N color bit)).Adj none u→
      (support (leafGraph N color bit)).Adj none v→u=v:=by
  intro u v hu hv
  cases u with
  | none=>exact (hu.1 rfl).elim
  | some u=>
    cases v with
    | none=>exact (hv.1 rfl).elim
    | some v=>
      have hu0:u.val=0:=hu.2.resolve_left (fun h=>h)
      have hv0:v.val=0:=hv.2.resolve_left (fun h=>h)
      exact congrArg some (Fin.ext (hu0.trans hv0.symm))
theorem male_noBull (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    z1018 (support (maleGraph N color b c)) (z1007 (mask5 143)):=
  outPendant_avoids_protected _ _ _ _ bull_protected (leaf_root_neighbors_unique N color b) (leaf_noBull N color b)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliquePaths
open Function
variable {V:Type} [Fintype V] (G:SimpleGraph V)
def z1049 (i j:ℕ):Prop:=i+1=j∨j+1=i
def PathMap {m:ℕ} (f:Fin m→V):Prop:=
  Function.Injective f∧∀ i j,G.Adj (f i) (f j)↔z1049 i.val j.val
theorem two_le_degree [DecidableRel G.Adj] {v a b:V}
    (ha:G.Adj v a) (hb:G.Adj v b) (hab:a≠b):2≤G.degree v:=by
  classical
  have hs:({a,b}:Finset V) ⊆ G.neighborFinset v:=by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simpa using ha
    · simpa using hb
  have hc:=Finset.card_le_card hs
  simpa only [Finset.card_pair hab,SimpleGraph.card_neighborFinset_eq_degree] using hc
theorem neighbor_of_two [DecidableRel G.Adj] {v a b c:V}
    (hd:G.degree v≤2) (ha:G.Adj v a) (hb:G.Adj v b) (hab:a≠b)
    (hc:G.Adj v c):c=a∨c=b:=by
  classical
  by_contra! h
  have hs:({a,b,c}:Finset V) ⊆ G.neighborFinset v:=by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · simpa using hc
  have hcard:({a,b,c}:Finset V).card=3:=by simp [hab,Ne.symm h.1,Ne.symm h.2]
  have hh:=Finset.card_le_card hs
  rw [hcard,SimpleGraph.card_neighborFinset_eq_degree] at hh
  omega
theorem outside_only_end [DecidableRel G.Adj] {n:ℕ} (f:Fin (n+2)→V)
    (hp:PathMap G f) (hd:∀ v,G.degree v≤2) (z:V)
    (hz:∀ i,z≠f i) (i:Fin (n+2)) (ha:G.Adj z (f i)):
    i.val=0∨i.val=n+1:=by
  by_contra! hi
  let a:Fin (n+2):=⟨i.val-1,by have:=i.isLt; omega⟩
  let b:Fin (n+2):=⟨i.val+1,by have:=i.isLt; omega⟩
  have hia:G.Adj (f i) (f a):=(hp.2 _ _).mpr (Or.inr (by dsimp [a]; omega))
  have hib:G.Adj (f i) (f b):=(hp.2 _ _).mpr (Or.inl rfl)
  have hab:f a≠f b:=by
    intro h
    have hh:=congrArg Fin.val (hp.1 h)
    dsimp [a,b] at hh
    omega
  rcases neighbor_of_two G (hd _) hia hib hab ha.symm with h | h
  · exact hz a h
  · exact hz b h
theorem prepend_path {m:ℕ} (f:Fin m→V) (hp:PathMap G f) (z:V)
    (hz:∀ i,z≠f i) (ha:∀ i,G.Adj z (f i)↔i.val=0):
    PathMap G (Fin.cons z f):=by
  constructor
  · apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      exact hz i hi.symm
    · exact hp.1
  · intro i j
    cases i using Fin.cases with
    | zero=>
      cases j using Fin.cases with
      | zero=>simp [z1049]
      | succ j=>
        simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,ha]
        unfold z1049
        omega
    | succ i=>
      cases j using Fin.cases with
      | zero=>
        simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
        rw [G.adj_comm,ha]
        unfold z1049
        omega
      | succ j=>
        simp only [Fin.cons_succ,Fin.val_succ,hp.2]
        unfold z1049
        omega
theorem reverse_path {m:ℕ} (f:Fin m→V) (hp:PathMap G f):
    PathMap G (fun i=>f (Fin.rev i)):=by
  refine ⟨hp.1.comp Fin.rev_injective,?_⟩
  intro i j
  rw [hp.2]
  unfold z1049
  simp only [Fin.val_rev]
  have hi:=i.isLt; have hj:=j.isLt
  omega
theorem extend_path [DecidableRel G.Adj] {n:ℕ} (f:Fin (n+2)→V)
    (hp:PathMap G f) (hd:∀ v,G.degree v≤2)
    (hni:∀ v,∃ w,G.Adj v w) (hleaf:∃ v,G.degree v=1)
    (hcard:Fintype.card V=n+3):∃ g:Fin (n+3)→V,PathMap G g:=by
  classical
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hp.1
    (by simpa using hcard)
  have hz:∀ i,z≠f i:=by
    intro i he
    apply hz0
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩
  have cover:∀ v,v=z∨∃ i,f i=v:=by
    intro v
    by_cases hv:v ∈ Finset.univ.image f
    · right
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hv
      exact ⟨i,hi⟩
    · exact Or.inl (hzu v hv)
  let first:Fin (n+2):=⟨0,by omega⟩
  let last:Fin (n+2):=⟨n+1,by omega⟩
  have hfl:f first≠f last:=by
    intro h
    have hh:=congrArg Fin.val (hp.1 h)
    dsimp [first,last] at hh
    omega
  have heither:G.Adj z (f first)∨G.Adj z (f last):=by
    obtain ⟨w,hw⟩:=hni z
    rcases cover w with rfl | ⟨i,rfl⟩
    · exact (G.ne_of_adj hw rfl).elim
    · rcases outside_only_end G f hp hd z hz i hw with hi | hi
      · have he:i=first:=Fin.ext hi
        exact Or.inl (by rwa [he] at hw)
      · have he:i=last:=Fin.ext hi
        exact Or.inr (by rwa [he] at hw)
  have hnotboth:¬(G.Adj z (f first)∧G.Adj z (f last)):=by
    rintro ⟨hf,hl⟩
    have all_two:∀ v,2≤G.degree v:=by
      intro v
      rcases cover v with rfl | ⟨i,rfl⟩
      · exact two_le_degree G hf hl hfl
      · by_cases hi0:i.val=0
        · have he:i=first:=Fin.ext hi0
          let j:Fin (n+2):=⟨1,by omega⟩
          have hij:G.Adj (f i) (f j):=(hp.2 _ _).mpr (Or.inl (by change i.val+1=1; omega))
          exact two_le_degree G hij (by simpa [he] using hf.symm) (Ne.symm (hz j))
        · by_cases hil:i.val=n+1
          · have he:i=last:=Fin.ext hil
            let j:Fin (n+2):=⟨n,by omega⟩
            have hij:G.Adj (f i) (f j):=(hp.2 _ _).mpr (Or.inr (by change n+1=i.val; omega))
            exact two_le_degree G hij (by simpa [he] using hl.symm) (Ne.symm (hz j))
          · let a:Fin (n+2):=⟨i.val-1,by have:=i.isLt; omega⟩
            let b:Fin (n+2):=⟨i.val+1,by have:=i.isLt; omega⟩
            have hia:G.Adj (f i) (f a):=(hp.2 _ _).mpr (Or.inr (by dsimp [a]; omega))
            have hib:G.Adj (f i) (f b):=(hp.2 _ _).mpr (Or.inl rfl)
            have hab:f a≠f b:=by
              intro h
              have hh:=congrArg Fin.val (hp.1 h)
              dsimp [a,b] at hh
              omega
            exact two_le_degree G hia hib hab
    obtain ⟨v,hv⟩:=hleaf
    have hh:=all_two v
    omega
  by_cases hfirst:G.Adj z (f first)
  · have hadj:∀ i,G.Adj z (f i)↔i.val=0:=by
      intro i
      constructor
      · intro h
        rcases outside_only_end G f hp hd z hz i h with hi | hi
        · exact hi
        · have he:i=last:=Fin.ext hi
          exact (hnotboth ⟨hfirst,by simpa [he] using h⟩).elim
      · intro hi
        have he:i=first:=Fin.ext hi
        simpa [he] using hfirst
    exact ⟨Fin.cons z f,prepend_path G f hp z hz hadj⟩
  · have hlast:=heither.resolve_left hfirst
    let g:Fin (n+2)→V:=fun i=>f (Fin.rev i)
    have hpg:PathMap G g:=reverse_path G f hp
    have hzg:∀ i,z≠g i:=fun i=>hz (Fin.rev i)
    have hadj:∀ i,G.Adj z (g i)↔i.val=0:=by
      intro i
      constructor
      · intro h
        rcases outside_only_end G f hp hd z hz (Fin.rev i) h with hi | hi
        · have he:Fin.rev i=first:=Fin.ext hi
          exact (hfirst (by simpa [g,he] using h)).elim
        · have hi':=i.isLt
          simp only [Fin.val_rev] at hi
          omega
      · intro hi
        have he:Fin.rev i=last:=by apply Fin.ext; simp [last,Fin.val_rev,hi]
        simpa [g,he] using hlast
    exact ⟨Fin.cons z g,prepend_path G g hpg z hzg hadj⟩
end U3CliquePaths
namespace U3CliquePaths
variable {V:Type} [Fintype V] (G:SimpleGraph V)
theorem path_degree_le [DecidableRel G.Adj] {m:ℕ} (f:Fin m→V)
    (hp:PathMap G f) (hs:Function.Surjective f) (v:V):G.degree v≤2:=by
  classical
  let e:=Equiv.ofBijective f ⟨hp.1,hs⟩
  let i:=e.symm v
  let code:G.neighborSet v→Fin 2:=fun w=>
    if (e.symm w.val).val < i.val then 0 else 1
  have relation (w:G.neighborSet v):z1049 i.val (e.symm w.val).val:=by
    apply (hp.2 i (e.symm w.val)).mp
    change G.Adj (e (e.symm v)) (e (e.symm w.val))
    have hw:G.Adj v w.val:=w.property
    simpa only [Equiv.apply_symm_apply] using hw
  have hcode:Function.Injective code:=by
    intro u w h
    apply Subtype.ext
    apply e.symm.injective
    apply Fin.ext
    have hu:=relation u
    have hw:=relation w
    unfold z1049 at hu hw
    change (if (e.symm u.val).val < i.val then (0:Fin 2) else 1)=
      (if (e.symm w.val).val < i.val then 0 else 1) at h
    by_cases hu':(e.symm u.val).val < i.val <;>
      by_cases hw':(e.symm w.val).val < i.val <;> simp only [hu',hw',ite_true,ite_false] at h <;> omega
  have hcard:=Fintype.card_le_of_injective code hcode
  simpa only [SimpleGraph.card_neighborSet_eq_degree,Fintype.card_fin] using hcard
theorem path_no_isolates {n:ℕ} (f:Fin (n+2)→V)
    (hp:PathMap G f) (hs:Function.Surjective f):∀ v,∃ w,G.Adj v w:=by
  intro v
  obtain ⟨i,rfl⟩:=hs v
  by_cases hi:i.val=0
  · let j:Fin (n+2):=⟨1,by omega⟩
    exact ⟨f j,(hp.2 i j).mpr (Or.inl (by change i.val+1=1; omega))⟩
  · let j:Fin (n+2):=⟨i.val-1,by have:=i.isLt; omega⟩
    exact ⟨f j,(hp.2 i j).mpr (Or.inr (by change i.val-1+1=i.val; omega))⟩
theorem path_has_leaf [DecidableRel G.Adj] {n:ℕ} (f:Fin (n+2)→V)
    (hp:PathMap G f) (hs:Function.Surjective f):∃ v,G.degree v=1:=by
  let first:Fin (n+2):=⟨0,by omega⟩
  let second:Fin (n+2):=⟨1,by omega⟩
  refine ⟨f first,SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ?_⟩
  refine ⟨f second,(hp.2 first second).mpr (Or.inl rfl),?_⟩
  intro w hw
  obtain ⟨i,rfl⟩:=hs w
  have h:=(hp.2 first i).mp hw
  have he:i=second:=by apply Fin.ext; change i.val=1; unfold z1049 at h; change 0+1=i.val∨i.val+1=0 at h; omega
  exact congrArg f he
end U3CliquePaths
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliquePaths
def pathTest:ℕ→D→Prop
  | 0,_=>False
  | 1,x=>rank x=1
  | 2,x=>rank x=2∧maxD x=1
  | n+3,x=>rank x=n+3∧maxD x≤2∧profileD 0 x=0∧0 < profileD 1 x∧
      ∃ y,SubLE y x∧pathTest (n+2) y
 theorem pathTest_rank {m:ℕ} {x:D} (h:pathTest m x):rank x=m:=by
  cases m with
  | zero=>exact h.elim
  | succ m=>
    cases m with
    | zero=>exact h
    | succ m=>
      cases m with
      | zero=>exact h.1
      | succ m=>exact h.1
theorem pathTest_map (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (m:ℕ) (x:D) (h:pathTest m x):pathTest m (φ x):=by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih=>
    rcases m with _ | _ | _ | n
    · exact h.elim
    · change rank (φ x)=1
      rw [z1011 φ x]
      exact h
    · change rank (φ x)=2∧maxD (φ x)=1
      refine ⟨by rw [z1011 φ x]; exact h.1,?_⟩
      rw [cubic_max_image φ hf x (by have:=h.2; omega)]
      exact h.2
    · obtain ⟨hr,hm,h0,h1,y,hy,hp⟩:=h
      change rank (φ x)=n+3∧maxD (φ x)≤2∧profileD 0 (φ x)=0∧
        0 < profileD 1 (φ x)∧∃ y,SubLE y (φ x)∧pathTest (n+2) y
      have hb:maxD x≤3:=by omega
      refine ⟨by rwa [z1011],by rwa [cubic_max_image φ hf x hb],?_,?_,φ y,φ.map_rel_iff.mpr hy,?_⟩
      · rwa [cubic_count_image φ hf x hb ⟨0,by decide⟩]
      · rwa [cubic_count_image φ hf x hb ⟨1,by decide⟩]
      · exact ih (n+2) (by omega) y hp
theorem pathTest_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (m:ℕ) (x:D):pathTest m (φ x)↔pathTest m x:=by
  constructor
  · intro h
    simpa using pathTest_map φ.symm (symm_fix_small φ hf) m (φ x) h
  · exact pathTest_map φ hf m x
theorem pathTest_sound (m:ℕ) (G:FinDigraph) (h:pathTest m (classOf G)):
    ∃ f:Fin m→Fin (G.1+1),PathMap (support G.2) f∧Function.Surjective f:=by
  classical
  induction m using Nat.strong_induction_on generalizing G with
  | h m ih=>
    rcases m with _ | _ | _ | n
    · exact h.elim
    · rcases G with ⟨k,G⟩
      have hk:k=0:=by have:=pathTest_rank h; change k+1=1 at this; omega
      subst k
      refine ⟨id,⟨Function.injective_id,?_⟩,Function.surjective_id⟩
      intro u v
      fin_cases u
      fin_cases v
      simp [z1049]
    · rcases G with ⟨k,G⟩
      have hk:k=1:=by have:=pathTest_rank h; change k+1=2 at this; omega
      subst k
      have hm:(support G).maxDegree=1:=h.2
      have hadj:(support G).Adj (0:Fin 2) 1:=by
        by_contra hn
        have hn':¬(support G).Adj (1:Fin 2) 0:=fun h=>hn h.symm
        have he:support G=⊥:=by
          ext u v
          fin_cases u <;> fin_cases v <;> simp [hn,hn']
        simp [he] at hm
      have hadj':=hadj.symm
      refine ⟨id,⟨Function.injective_id,?_⟩,Function.surjective_id⟩
      intro u v
      fin_cases u <;> fin_cases v <;> simp [z1049,hadj,hadj']
    · obtain ⟨hr,hm,h0,h1,y,hy,hp⟩:=h
      obtain ⟨K,hK⟩:=z1048 y
      have hpK:pathTest (n+2) (classOf K):=by rwa [hK]
      obtain ⟨f,hf,hfs⟩:=ih (n+2) (by omega) K hpK
      have hyK:SubLE (classOf K) (classOf G):=by rwa [hK]
      obtain ⟨e,hei,he⟩:=(sub_class K G).mp hyK
      let p:=e ∘ f
      have hpe:PathMap (support G.2) p:=by
        refine ⟨hei.comp hf.1,?_⟩
        intro i j
        change (e (f i)≠e (f j)∧(G.2.Adj (e (f i)) (e (f j))∨G.2.Adj (e (f j)) (e (f i))))↔_
        rw [hei.ne_iff,← he,← he]
        exact hf.2 i j
      have hd:∀ v,(support G.2).degree v≤2:=by
        intro v
        exact ((support G.2).degree_le_maxDegree v).trans hm
      have hni:∀ v,∃ w,(support G.2).Adj v w:=by
        intro v
        by_contra! hn
        have hiso:(support G.2).IsIsolated v:=hn
        have hz:(support G.2).degree v=0:=hiso.degree_eq_zero
        have hpz:0 < Fintype.card {v:Fin (G.1+1) // (support G.2).degree v=0}:=
          Fintype.card_pos_iff.mpr ⟨⟨v,hz⟩⟩
        change Fintype.card {v:Fin (G.1+1) // (support G.2).degree v=0}=0 at h0
        omega
      have hleaf:∃ v,(support G.2).degree v=1:=by
        change 0 < Fintype.card {v:Fin (G.1+1) // (support G.2).degree v=1} at h1
        obtain ⟨v⟩:=Fintype.card_pos_iff.mp h1
        exact ⟨v.val,v.property⟩
      have hcard:Fintype.card (Fin (G.1+1))=n+3:=by simpa using hr
      obtain ⟨g,hg⟩:=extend_path (support G.2) p hpe hd hni hleaf hcard
      have hgs:Function.Surjective g:=
        ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg.1,by simpa using hcard.symm⟩).2
      exact ⟨g,hg,hgs⟩
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliquePaths
theorem pathTest_complete (m:ℕ) (G:FinDigraph)
    (f:Fin m→Fin (G.1+1)) (hp:PathMap (support G.2) f) (hs:Function.Surjective f):
    pathTest m (classOf G):=by
  classical
  induction m using Nat.strong_induction_on generalizing G with
  | h m ih=>
      have hcard:Fintype.card (Fin (G.1+1))=m:=by
        simpa only [Fintype.card_fin] using (Fintype.card_congr (Equiv.ofBijective f ⟨hp.1,hs⟩)).symm
      have hr:rank (classOf G)=m:=by simpa only [Fintype.card_fin,z1120] using hcard
      rcases m with _ | _ | _ | n
      · obtain ⟨i,hi⟩:=hs 0
        exact Fin.elim0 i
      · exact hr
      · have hd:∀ v,(support G.2).degree v≤1:=by
          intro v
          have hh:=(support G.2).degree_lt_card_verts v
          rw [hcard] at hh
          omega
        have hb:(support G.2).maxDegree≤1:=(support G.2).maxDegree_le_of_forall_degree_le 1 hd
        have ha:(support G.2).Adj (f 0) (f 1):=(hp.2 _ _).mpr (Or.inl rfl)
        have hh:0 < (support G.2).maxDegree:=
          lt_of_lt_of_le ha.degree_pos_left ((support G.2).degree_le_maxDegree _)
        exact ⟨hr,by change (support G.2).maxDegree=1; omega⟩
      · have hd:=path_degree_le (support G.2) f hp hs
        have hbound:maxD (classOf G)≤2:=(support G.2).maxDegree_le_of_forall_degree_le 2 hd
        have hno:=path_no_isolates (support G.2) f hp hs
        have hzero:profileD 0 (classOf G)=0:=by
          change Fintype.card {v:Fin (G.1+1) // (support G.2).degree v=0}=0
          apply Fintype.card_eq_zero_iff.mpr
          refine ⟨?_⟩
          rintro ⟨v,hv⟩
          obtain ⟨w,hw⟩:=hno v
          have hh:=hw.degree_pos_left
          omega
        have hone:0 < profileD 1 (classOf G):=by
          obtain ⟨v,hv⟩:=path_has_leaf (support G.2) f hp hs
          change 0 < Fintype.card {v:Fin (G.1+1) // (support G.2).degree v=1}
          exact Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
        let H:Digraph (Fin (n+2)):=⟨fun i j=>G.2.Adj (f i.castSucc) (f j.castSucc)⟩
        have hH:PathMap (support H) id:=by
          refine ⟨Function.injective_id,?_⟩
          intro i j
          have hh:=hp.2 i.castSucc j.castSucc
          change (f i.castSucc≠f j.castSucc∧_)↔_ at hh
          change (i≠j∧(G.2.Adj (f i.castSucc) (f j.castSucc)∨G.2.Adj (f j.castSucc) (f i.castSucc)))↔_
          simpa only [hp.1.ne_iff,(Fin.castSucc_injective (n+2)).ne_iff,Fin.val_castSucc] using hh
        let K:=packaged H
        let e:=z1010 (Fin (n+2))
        have hpK:PathMap (support K.2) e:=by
          refine ⟨e.injective,?_⟩
          intro i j
          change (e i≠e j∧(H.Adj (e.symm (e i)) (e.symm (e j))∨H.Adj (e.symm (e j)) (e.symm (e i))))↔_
          have hh:=hH.2 i j
          change (i≠j∧(H.Adj i j∨H.Adj j i))↔_ at hh
          simpa only [e.injective.ne_iff,Equiv.symm_apply_apply] using hh
        have hh:=ih (n+2) (by omega) K e hpK e.surjective
        have hle:SubLE (classOn H) (classOf G):=by
          rw [← z1016 G]
          apply z1021 H G.2 (fun i=>f i.castSucc) (hp.1.comp (Fin.castSucc_injective (n+2)))
          intro i j
          rfl
        exact ⟨hr,hbound,hzero,hone,classOn H,hle,hh⟩
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliquePaths
def HasPathTest (m:ℕ) (x:D):Prop:=∃ y,SubLE y x∧pathTest m y
theorem hasPathTest_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (m:ℕ) (x:D):HasPathTest m (φ x)↔HasPathTest m x:=by
  constructor
  · rintro ⟨y,hy,hp⟩
    refine ⟨φ.symm y,?_,?_⟩
    · simpa using φ.symm.map_rel_iff.mpr hy
    · exact (pathTest_image φ hf m (φ.symm y)).mp (by simpa using hp)
  · rintro ⟨y,hy,hp⟩
    exact ⟨φ y,φ.map_rel_iff.mpr hy,(pathTest_image φ hf m y).mpr hp⟩
theorem hasPathTest_of_path {V:Type} [Fintype V] [Nonempty V] (G:Digraph V)
    (m:ℕ) (hm:0 < m) (p:Fin m→V) (hp:PathMap (support G) p):
    HasPathTest m (classOn G):=by
  classical
  letI:Nonempty (Fin m):=⟨⟨0,hm⟩⟩
  let H:Digraph (Fin m):=⟨fun i j=>G.Adj (p i) (p j)⟩
  let K:=packaged H
  let e:=z1010 (Fin m)
  have hH:PathMap (support H) id:=by
    refine ⟨Function.injective_id,?_⟩
    intro i j
    have hh:=hp.2 i j
    change (p i≠p j∧(G.Adj (p i) (p j)∨G.Adj (p j) (p i)))↔_ at hh
    change (i≠j∧(G.Adj (p i) (p j)∨G.Adj (p j) (p i)))↔_
    simpa only [hp.1.ne_iff] using hh
  have hK:PathMap (support K.2) e:=by
    refine ⟨e.injective,?_⟩
    intro i j
    change (e i≠e j∧(H.Adj (e.symm (e i)) (e.symm (e j))∨H.Adj (e.symm (e j)) (e.symm (e i))))↔_
    have hh:=hH.2 i j
    change (i≠j∧(H.Adj i j∨H.Adj j i))↔_ at hh
    simpa only [e.injective.ne_iff,Equiv.symm_apply_apply] using hh
  refine ⟨classOn H,?_,pathTest_complete m K e hK e.surjective⟩
  exact z1021 H G p hp.1 (fun _ _=>Iff.rfl)
theorem hasPathTest_class_iff (m:ℕ) (hm:0 < m) (G:FinDigraph):
    HasPathTest m (classOf G)↔∃ p:Fin m→Fin (G.1+1),PathMap (support G.2) p:=by
  classical
  constructor
  · rintro ⟨y,hy,hpy⟩
    obtain ⟨H,hH⟩:=z1048 y
    have hpH:pathTest m (classOf H):=by rwa [hH]
    obtain ⟨p,hp,_⟩:=pathTest_sound m H hpH
    have hyH:SubLE (classOf H) (classOf G):=by rwa [hH]
    obtain ⟨f,hfi,he⟩:=(sub_class H G).mp hyH
    refine ⟨f ∘ p,⟨hfi.comp hp.1,?_⟩⟩
    intro i j
    change (f (p i)≠f (p j)∧(G.2.Adj (f (p i)) (f (p j))∨G.2.Adj (f (p j)) (f (p i))))↔_
    rw [hfi.ne_iff,← he,← he]
    exact hp.2 i j
  · rintro ⟨p,hp⟩
    rw [← z1016 G]
    exact hasPathTest_of_path G.2 m hm p hp
theorem male_has_path (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (b c:Prop):
    HasPathTest 4 (classOn (maleGraph N color b c)):=by
  classical
  let a0:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  let a1:Fin (N+1):=⟨1,by omega⟩
  let p:Fin 4→Option (Option (Fin (N+1))):=
    ![some (some a1),some (some a0),some none,none]
  apply hasPathTest_of_path _ 4 (by decide) p
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p,a0,a1]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [p,support,maleGraph,z1026,leafGraph,a0,a1,z1049] <;>
      change (0:ℕ) < 1 <;> decide
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliqueAttachment
open OMA.S_arxiv_1806_09209.U3Foundation U3DigraphSmall U3CliquePaths
theorem tuple5_injective {V:Type} (a b c d e:V)
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hae:a≠e)
    (hbc:b≠c) (hbd:b≠d) (hbe:b≠e)
    (hcd:c≠d) (hce:c≠e) (hde:d≠e):Function.Injective ![a,b,c,d,e]:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
theorem internal_marker_block_bull {V:Type} (G:SimpleGraph V)
    {M:ℕ} (f:Fin M→V) (hf:Function.Injective f)
    (hcl:∀ a b,a≠b→G.Adj (f a) (f b))
    (p:Fin 4→V) (hp:PathMap G p) (a b c:Fin M)
    (ha:p 1=f a) (hb:p 2=f b) (hc1:c≠a) (hc2:c≠b)
    (hout0:∀ i,p 0≠f i) (hout3:∀ i,p 3≠f i)
    (hone0:∀ i j,G.Adj (p 0) (f i)→G.Adj (p 0) (f j)→i=j)
    (hone3:∀ i j,G.Adj (p 3) (f i)→G.Adj (p 3) (f j)→i=j):
    ¬z1018 G (z1007 (mask5 143)):=by
  intro hNo
  have hp01:G.Adj (p 0) (f a):=by rw [← ha]; exact (hp.2 0 1).mpr (Or.inl rfl)
  have hp32:G.Adj (p 3) (f b):=by rw [← hb]; exact (hp.2 3 2).mpr (Or.inr rfl)
  have hpc0:¬G.Adj (p 0) (f c):=fun h=>hc1 (hone0 c a h hp01)
  have hpc3:¬G.Adj (p 3) (f c):=fun h=>hc2 (hone3 c b h hp32)
  have hcp0:¬G.Adj (f c) (p 0):=fun h=>hpc0 h.symm
  have hcp3:¬G.Adj (f c) (p 3):=fun h=>hpc3 h.symm
  have hpc1:G.Adj (p 1) (f c):=by rw [ha]; exact hcl a c hc1.symm
  have hpc2:G.Adj (p 2) (f c):=by rw [hb]; exact hcl b c hc2.symm
  have hcp1:=hpc1.symm
  have hcp2:=hpc2.symm
  have hneq:∀ i j:Fin 4,i≠j→p i≠p j:=fun i j hij=>hp.1.ne hij
  have h1c:p 1≠f c:=by rw [ha]; exact hf.ne hc1.symm
  have h2c:p 2≠f c:=by rw [hb]; exact hf.ne hc2.symm
  let g:Fin 5→V:=![p 1,p 2,f c,p 0,p 3]
  apply hNo
  refine ⟨g,tuple5_injective _ _ _ _ _ (hneq 1 2 (by decide)) h1c (hneq 1 0 (by decide))
    (hneq 1 3 (by decide)) h2c (hneq 2 0 (by decide)) (hneq 2 3 (by decide))
    (hout0 c).symm (hout3 c).symm (hneq 0 3 (by decide)),?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [g,z1007,mask5,pairEquiv5,pairIndex5,weight,hp.2,z1049,
      hpc0,hpc3,hcp0,hcp3,hpc1,hpc2,hcp1,hcp2]
end U3CliqueAttachment
namespace U3CliquePaths
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
theorem path_no_triangle {m:ℕ} (p:Fin m→V) (hp:PathMap G p) (i j k:Fin m)
    (hij:G.Adj (p i) (p j)) (hik:G.Adj (p i) (p k)) (hjk:G.Adj (p j) (p k)):False:=by
  have h1:=(hp.2 i j).mp hij
  have h2:=(hp.2 i k).mp hik
  have h3:=(hp.2 j k).mp hjk
  unfold z1049 at h1 h2 h3
  omega
theorem path_clique_card {m:ℕ} (p:Fin m→V) (hp:PathMap G p) (S:Finset V)
    (hcl:∀ u ∈ S,∀ v ∈ S,u≠v→G.Adj u v):
    (Finset.univ.filter (fun i=>p i ∈ S)).card≤2:=by
  classical
  by_contra h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩:=Finset.two_lt_card_iff.mp (by omega:2 < (Finset.univ.filter (fun i=>p i ∈ S)).card)
  have hi':=(Finset.mem_filter.mp hi).2
  have hj':=(Finset.mem_filter.mp hj).2
  have hk':=(Finset.mem_filter.mp hk).2
  exact path_no_triangle G p hp i j k (hcl _ hi' _ hj' (hp.1.ne hij))
    (hcl _ hi' _ hk' (hp.1.ne hik)) (hcl _ hj' _ hk' (hp.1.ne hjk))
end U3CliquePaths
namespace U3CliquePaths
variable {V:Type} (G:SimpleGraph V)
end U3CliquePaths
namespace U3CliquePaths
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
theorem path_one_clique_fill (k:ℕ) (p:Fin (k+2)→V) (hp:PathMap G p)
    (S:Finset V) (hS:∀ u ∈ S,∀ v ∈ S,u≠v→G.Adj u v)
    (hout:(Finset.univ \ S).card=k):
    (Finset.univ.filter (fun i=>p i ∈ S)).card=2∧
    (Finset.univ.filter (fun i=>p i ∉ S)).image p=Finset.univ \ S:=by
  classical
  let A:=Finset.univ.filter (fun i=>p i ∈ S)
  let C:=Finset.univ.filter (fun i=>p i ∉ S)
  have hd:Disjoint A C:=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2 ((Finset.mem_filter.mp hi).2)
  have hcover:A ∪ C=Finset.univ:=by ext i; by_cases hs:p i ∈ S <;> simp [A,C,hs]
  have hcards:A.card+C.card=k+2:=by
    rw [← Finset.card_union_of_disjoint hd,hcover]
    exact Finset.card_fin _
  have hsub:C.image p ⊆ Finset.univ \ S:=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have hci:(C.image p).card=C.card:=Finset.card_image_of_injective C hp.1
  have hcb:C.card≤k:=by
    calc
      C.card=(C.image p).card:=hci.symm
      _≤(Finset.univ \ S).card:=Finset.card_le_card hsub
      _=k:=hout
  have hab:A.card≤2:=path_clique_card G p hp S hS
  have ha:A.card=2:=by omega
  have hc:C.card=k:=by omega
  refine ⟨ha,Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [hout,hci,hc]
end U3CliquePaths
namespace U3CliqueAttachment
open U3CliquePaths U3DigraphSmall
theorem path_tail_no_second_attachment {V:Type} (G:SimpleGraph V)
    {M:ℕ} (f:Fin M→V) (hf:Function.Injective f)
    (hcl:∀ a b,a≠b→G.Adj (f a) (f b)) (p:Fin 4→V) (hp:PathMap G p)
    (r:Fin M) (hr:p 1=f r)
    (hout2:∀ i,p 2≠f i) (hout3:∀ i,p 3≠f i)
    (hone:∀ i j,G.Adj (p 2) (f i)→G.Adj (p 2) (f j)→i=j)
    (hNo:z1018 G (z1007 (mask4 45))):∀ t,¬G.Adj (p 3) (f t):=by
  intro t ht
  have h13:¬G.Adj (p 1) (p 3):=by
    intro h
    have hh:=(hp.2 1 3).mp h
    norm_num [z1049] at hh
  have htr:t≠r:=by intro h; rw [h,← hr] at ht; exact h13 ht.symm
  have h2r:G.Adj (p 2) (f r):=by
    rw [← hr]
    exact (hp.2 2 1).mpr (Or.inr rfl)
  have h2t:¬G.Adj (p 2) (f t):=fun h=>htr (hone t r h h2r)
  have ht2:¬G.Adj (f t) (p 2):=fun h=>h2t h.symm
  have h1t:G.Adj (p 1) (f t):=by rw [hr]; exact hcl r t htr.symm
  have ht1:=h1t.symm
  have ht3:=ht.symm
  have h31:¬G.Adj (p 3) (p 1):=fun h=>h13 h.symm
  have h1ne:p 1≠f t:=by rw [hr]; exact hf.ne htr.symm
  let g:Fin 4→V:=![p 1,p 2,p 3,f t]
  apply hNo
  refine ⟨g,tuple4_injective _ _ _ _ (hp.1.ne (by decide:(1:Fin 4)≠2))
    (hp.1.ne (by decide:(1:Fin 4)≠3)) h1ne (hp.1.ne (by decide:(2:Fin 4)≠3))
    (hout2 t) (hout3 t),?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [g,z1007,mask4,pairEquiv4,pairIndex4,weight,hp.2,z1049,h13,h31,h1t,ht1,h2t,ht2,ht,ht3]
end U3CliqueAttachment
namespace U3CliqueAttachment
open U3CliquePaths U3DigraphSmall
theorem third_fin (M:ℕ) (hM:3≤M) (a b:Fin M):∃ c:Fin M,c≠a∧c≠b:=by
  classical
  by_contra h
  have hs:(Finset.univ:Finset (Fin M)) ⊆ {a,b}:=by
    intro c hc
    by_cases ha:c=a
    · exact Finset.mem_insert.mpr (Or.inl ha)
    · by_cases hb:c=b
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hb))
      · exact (h ⟨c,ha,hb⟩).elim
  have hh:=Finset.card_le_card hs
  have hp:({a,b}:Finset (Fin M)).card≤2:=Finset.card_le_two
  simp only [Finset.card_univ,Fintype.card_fin] at hh
  omega
theorem path4_clique_end {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    (M:ℕ) (hM:3≤M) (f:Fin M→V) (hf:Function.Injective f)
    (hcl:∀ a b,a≠b→G.Adj (f a) (f b))
    (p:Fin 4→V) (hp:PathMap G p)
    (htwo:(Finset.univ.filter (fun i=>p i ∈ Finset.univ.image f)).card=2)
    (hone:∀ z,(∀ i,z≠f i)→∀ i j,G.Adj z (f i)→G.Adj z (f j)→i=j)
    (hNo:z1018 G (z1007 (mask5 143))):
    ∃ q:Fin 4→V,PathMap G q∧q 0 ∈ Finset.univ.image f∧q 1 ∈ Finset.univ.image f∧
      q 2 ∉ Finset.univ.image f∧q 3 ∉ Finset.univ.image f:=by
  classical
  let S:=Finset.univ.image f
  have hnotmid:¬(p 1 ∈ S∧p 2 ∈ S∧p 0 ∉ S∧p 3 ∉ S):=by
    rintro ⟨h1,h2,h0,h3⟩
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h1
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp h2
    obtain ⟨c,hca,hcb⟩:=third_fin M hM a b
    have hout0:∀ i,p 0≠f i:=by
      intro i h
      apply h0
      rw [h]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hout3:∀ i,p 3≠f i:=by
      intro i h
      apply h3
      rw [h]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact internal_marker_block_bull G f hf hcl p hp a b c ha.symm hb.symm hca hcb
      hout0 hout3 (hone (p 0) hout0) (hone (p 3) hout3) hNo
  have htwo':(Finset.univ.filter (fun i=>p i ∈ S)).card=2:=htwo
  obtain ⟨i,j,hij,heq⟩:=Finset.card_eq_two.mp htwo'
  have hmem:∀ t:Fin 4,p t ∈ S↔t=i∨t=j:=by
    intro t
    have hh:=Finset.ext_iff.mp heq t
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using hh
  have hi:p i ∈ S:=(hmem i).mpr (Or.inl rfl)
  have hj:p j ∈ S:=(hmem j).mpr (Or.inr rfl)
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hi
  obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hj
  have hab:a≠b:=by
    intro h
    apply hij
    apply hp.1
    exact ha.symm.trans ((congrArg f h).trans hb)
  have hadj:G.Adj (p i) (p j):=by rw [← ha,← hb]; exact hcl a b hab
  have hcon:=(hp.2 i j).mp hadj
  change ∃ q:Fin 4→V,PathMap G q∧q 0 ∈ S∧q 1 ∈ S∧q 2 ∉ S∧q 3 ∉ S
  have hcases:(p 0 ∈ S∧p 1 ∈ S∧p 2 ∉ S∧p 3 ∉ S)∨
      (p 3 ∈ S∧p 2 ∈ S∧p 1 ∉ S∧p 0 ∉ S):=by
    fin_cases i <;> fin_cases j <;> norm_num [z1049] at hcon
    all_goals simp_all [hmem]
  rcases hcases with ⟨h0,h1,h2,h3⟩ | ⟨h3,h2,h1,h0⟩
  · exact ⟨p,hp,h0,h1,h2,h3⟩
  · exact ⟨fun t=>p (Fin.rev t),reverse_path G p hp,
      by change p 3 ∈ S; exact h3,by change p 2 ∈ S; exact h2,
      by change p 1 ∉ S; exact h1,by change p 0 ∉ S; exact h0⟩
end U3CliqueAttachment
namespace OMA.S_arxiv_1806_09209.U3Foundation
section PendantCliqueBound
variable {V:Type} [Fintype V] [Nonempty V]
theorem outPendant_cliqueBound (G:Digraph V) (root:V) (b:Prop) (M:ℕ) (hM:2≤M)
    (hB:z1031 (classOn G) M):z1031 (classOn (z1026 G root b)) M:=by
  classical
  intro x hx hc
  by_cases hr:rank x≤M
  · exact hr
  obtain ⟨H,hH⟩:=z1048 x
  have hsize:3≤H.1+1:=by have hh:=congrArg rank hH; simp only [z1120] at hh; omega
  have hs:SubLE (classOn H.2) (classOn (z1026 G root b)):=by rwa [z1016,hH]
  obtain ⟨f,hf,he⟩:=(z1017 H.2 (z1026 G root b)).mp hs
  have hcomplete:z1098 H.2:=(complete_class H).mp (by rwa [hH])
  have hsome:∀ u,∃ v:V,f u=some v:=by
    intro u
    cases hfu:f u with
    | some v=>exact ⟨v,rfl⟩
    | none=>
      have hrange:∀ v,f v=none∨f v=some root:=by
        intro v
        cases hfv:f v with
        | none=>exact Or.inl rfl
        | some a=>
          have hvu:v≠u:=by intro h; have hh:=h ▸ hfv; rw [hfu] at hh; cases hh
          rcases hcomplete u v hvu.symm with hh | hh
          · have hadj:=(he u v).mp hh
            rw [hfu,hfv] at hadj
            exact hadj.elim
          · have hadj:=(he v u).mp hh
            rw [hfv,hfu] at hadj
            have ha:a=root:=hadj
            exact Or.inr (by simpa only [ha] using hfv)
      let code:Fin (H.1+1)→Fin 2:=fun v=>if f v=none then 0 else 1
      have hci:Function.Injective code:=by
        intro a c h
        apply hf
        rcases hrange a with ha | ha <;> rcases hrange c with hc | hc
        · exact ha.trans hc.symm
        · simp [code,ha,hc] at h
        · simp [code,ha,hc] at h
        · exact ha.trans hc.symm
      have hh:=Fintype.card_le_of_injective code hci
      simp only [Fintype.card_fin] at hh
      omega
  choose g hg using hsome
  have hgi:Function.Injective g:=by
    intro u v h
    apply hf
    rw [hg u,hg v,h]
  have hge:∀ u v,H.2.Adj u v↔G.Adj (g u) (g v):=by
    intro u v
    have hh:=he u v
    simpa only [hg u,hg v,z1026] using hh
  have hsub:SubLE x (classOn G):=by
    rw [← hH,← z1016 H]
    exact z1021 H.2 G g hgi hge
  exact hB x hsub hc
end PendantCliqueBound
theorem male_cliqueBound (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (b c:Prop):
    z1031 (classOn (maleGraph N color b c)) (N+1):=
  outPendant_cliqueBound _ _ _ _ (by omega) (leaf_cliqueBound N hN color b)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment U3CliquePaths
theorem male_noDiamond (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    NoDiamond (support (maleGraph N color b c)):=
  z1067 _ diamond diamond_two_neighbors _ _ (leaf_noDiamond N color b)
theorem male_characterization (N:ℕ) (hN:2≤N) (color:Fin (N+1)) (b c:Prop)
    [Decidable b] [Decidable c] (G:FinDigraph) (hsize:G.1+1=N+3)
    (hB:z1031 (classOf G) (N+1)) (hD:NoDiamond (support G.2))
    (hBull:z1018 (support G.2) (z1007 (mask5 143)))
    (hSquare:z1018 (support G.2) (z1007 (mask4 45)))
    (hnr:NoRecip G.2) (hF:NoInFork G.2) (hPath:HasPathTest 4 (classOf G))
    (hLeaf:SubLE (classOn (leafGraph N color b)) (classOf G))
    (hLoops:loopsD (classOf G)=1+(if b then 1 else 0)+(if c then 1 else 0)):
    classOf G=classOn (maleGraph N color b c):=by
  classical
  have hLeaf':SubLE (classOn (leafGraph N color b)) (classOn G.2):=by rwa [z1016]
  obtain ⟨g,hgi,hge⟩:=(z1017 (leafGraph N color b) G.2).mp hLeaf'
  let f:Fin (N+1)→Fin (G.1+1):=fun i=>g (some i)
  let a:=g none
  have hfi:Function.Injective f:=hgi.comp (Option.some_injective _)
  have ha:∀ i,a≠f i:=by
    intro i h
    have hh:=hgi h
    cases hh
  have hcomplete:∀ i j,i≠j→(support G.2).Adj (f i) (f j):=by
    intro i j hij
    refine ⟨hfi.ne hij,?_⟩
    have hne:i.val≠j.val:=fun h=>hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((hge (some i) (some j)).mp (Or.inl h))
    · exact Or.inr ((hge (some j) (some i)).mp (Or.inl h))
  let S:=Finset.univ.image f
  have hScl:∀ u ∈ S,∀ v ∈ S,u≠v→(support G.2).Adj u v:=by
    intro u hu v hv huv
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
    exact hcomplete i j (fun h=>huv (congrArg f h))
  have hScard:S.card=N+1:=by simpa [S] using Finset.card_image_of_injective Finset.univ hfi
  have hOut:(Finset.univ \ S).card=2:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,hScard,hsize]
    omega
  have hone:∀ z,(∀ i,z≠f i)→∀ i j,(support G.2).Adj z (f i)→(support G.2).Adj z (f j)→i=j:=
    fun z hz=>z1091 G N hB hD f hfi hcomplete z hz
  obtain ⟨p,hp⟩:=(hasPathTest_class_iff 4 (by decide) G).mp hPath
  have htwo:=(path_one_clique_fill (support G.2) 2 p hp S hScl hOut).1
  obtain ⟨q,hq,hq0,hq1,hq2,hq3⟩:=path4_clique_end (support G.2) (N+1) (by omega)
    f hfi hcomplete p hp htwo hone hBull
  obtain ⟨r,_,hr⟩:=Finset.mem_image.mp hq1
  have hout2:∀ i,q 2≠f i:=by
    intro i h
    apply hq2
    rw [h]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hout3:∀ i,q 3≠f i:=by
    intro i h
    apply hq3
    rw [h]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hlast:=path_tail_no_second_attachment (support G.2) f hfi hcomplete q hq r hr.symm
    hout2 hout3 (hone (q 2) hout2) hSquare
  have haS:a ∉ S:=by
    intro h
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
    exact ha i hi.symm
  have hfill:=(path_one_clique_fill (support G.2) 2 q hq S hScl hOut).2
  have hamem:a ∈ (Finset.univ.filter (fun i=>q i ∉ S)).image q:=by
    rw [hfill]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,haS⟩
  obtain ⟨i,hi,hqa⟩:=Finset.mem_image.mp hamem
  have hiout:=(Finset.mem_filter.mp hi).2
  have haeq:q 2=a∨q 3=a:=by
    fin_cases i
    · exact (hiout hq0).elim
    · exact (hiout hq1).elim
    · exact Or.inl hqa
    · exact Or.inr hqa
  let root:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  have hRoot:G.2.Adj (f root) a:=(hge (some root) none).mp rfl
  have hIncoming:∀ i,¬G.2.Adj a (f i):=fun i h=>(hge none (some i)).mpr h
  have hRootSupp:(support G.2).Adj a (f root):=⟨ha root,Or.inr hRoot⟩
  have hnot3a:q 3≠a:=by
    intro h
    apply hlast root
    simpa only [h] using hRootSupp
  have h2a:q 2=a:=haeq.resolve_right hnot3a
  let z:=q 3
  have hNoMark:∀ i,¬G.2.Adj z (f i)∧¬G.2.Adj (f i) z:=fun i=>
    ⟨fun h=>hlast i ⟨hout3 i,Or.inl h⟩,fun h=>hlast i ⟨hout3 i,Or.inr h⟩⟩
  have hAZ:(support G.2).Adj a z:=by
    rw [← h2a]
    exact (hq.2 2 3).mpr (Or.inl rfl)
  have hin:¬G.2.Adj z a:=by
    intro hin
    have hout:¬G.2.Adj a z:=fun h=>hnr a z hAZ.1 ⟨h,hin⟩
    exact hF (f root) a z (ha root).symm hAZ.1 (hout3 root).symm
      hRoot hin (hIncoming root) hout (hNoMark root).2 (hNoMark root).1
  have hout:G.2.Adj a z:=hAZ.2.resolve_right hin
  have hz:∀ v,z≠g v:=by
    intro v
    cases v with
    | none=>exact hAZ.1.symm
    | some i=>exact hout3 i
  let k:Option (Option (Fin (N+1)))→Fin (G.1+1):=fun v=>v.elim z g
  have hki:Function.Injective k:=by
    intro u v h
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some v=>exact (hz v h).elim
    | some u=>
      cases v with
      | none=>exact (hz u h.symm).elim
      | some v=>exact congrArg some (hgi h)
  have hkcard:Fintype.card (Option (Option (Fin (N+1))))=Fintype.card (Fin (G.1+1)):=by
    simp only [Fintype.card_option,Fintype.card_fin,hsize]
  let e:=Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr ⟨hki,hkcard⟩)
  let bit:=G.2.Adj z z
  have he:∀ u v,(maleGraph N color b bit).Adj u v↔G.2.Adj (e u) (e v):=by
    intro u v
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some v=>
        cases v with
        | none=>exact ⟨False.elim,fun h=>hin h⟩
        | some i=>exact ⟨False.elim,fun h=>(hNoMark i).1 h⟩
    | some u=>
      cases v with
      | some v=>exact hge u v
      | none=>
        cases u with
        | none=>exact ⟨fun _=>hout,fun _=>rfl⟩
        | some i=>
          constructor
          · intro h; cases h
          · intro h; exact ((hNoMark i).2 h).elim
  have hiso:classOf G=classOn (maleGraph N color b bit):=
    (z1016 G).symm.trans (z1046 _ G.2 e he).symm
  have hl:loopsD (classOf G)=1+(if b then 1 else 0)+(if bit then 1 else 0):=
    (congrArg loopsD hiso).trans ((z1142 _).trans (male_loops N color b bit))
  have hbit:=Nat.add_left_cancel (hLoops.symm.trans hl)
  have hbc:bit=c:=by
    apply propext
    by_cases hc:c <;> by_cases hb:bit <;>
      simp_all only [hc,hb,ite_true,ite_false,zero_ne_one,one_ne_zero,iff_self]
  simpa only [hbc] using hiso
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliqueAttachment
theorem noTemplate_iso {V W U:Type} (G:SimpleGraph V) (H:SimpleGraph W)
    (F:SimpleGraph U) (e:G ≃g H):z1018 G F↔z1018 H F:=by
  constructor
  · intro hG hH
    obtain ⟨f,hfi,he⟩:=hH
    apply hG
    refine ⟨e.symm ∘ f,e.symm.injective.comp hfi,?_⟩
    intro i j
    exact (he i j).trans (e.symm.map_adj_iff).symm
  · intro hH hG
    obtain ⟨f,hfi,he⟩:=hG
    apply hH
    refine ⟨e ∘ f,e.injective.comp hfi,?_⟩
    intro i j
    exact (he i j).trans (e.map_adj_iff).symm
end U3CliqueAttachment
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment
theorem male_rank (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    rank (classOn (maleGraph N color b c))=N+3:=by
  rw [z1028,Fintype.card_option,Fintype.card_option,Fintype.card_fin]
theorem male_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (hN:2≤N) (color:Fin (N+1)) (b c:Prop):
    φ (classOn (maleGraph N color b c))=classOn (maleGraph N color b c):=by
  classical
  let L:=maleGraph N color b c
  let S:=classOn L
  let R:=packaged L
  obtain ⟨G,hG⟩:=z1048 (φ S)
  have hsize:G.1+1=N+3:=
    (congrArg rank hG).trans ((z1011 φ S).trans (male_rank N color b c))
  have hB:z1031 (classOf G) (N+1):=
    (congrArg (fun x=>z1031 x (N+1)) hG).mpr
      ((z1131 φ hf S (N+1)).mpr (male_cliqueBound N (by omega) color b c))
  have e:support R.2 ≃g support L:=supportIso R.2 L
    (z1010 (Option (Option (Fin (N+1))))).symm (fun _ _=>Iff.rfl)
  have hDR:NoDiamond (support R.2):=(noDiamond_iso _ _ e).mpr (male_noDiamond N color b c)
  have hD:NoDiamond (support G.2):=(noDiamond_image φ hf R G hG).mpr hDR
  have hBR:z1018 (support R.2) (z1007 (mask5 143)):=
    (noTemplate_iso _ _ _ e).mpr (male_noBull N color b c)
  have hBull:z1018 (support G.2) (z1007 (mask5 143)):=(noBull_image φ hf R G hG).mpr hBR
  have hSR:z1018 (support R.2) (z1007 (mask4 45)):=
    (noTemplate_iso _ _ _ e).mpr (male_noSquare N color b c)
  have hSquare:z1018 (support G.2) (z1007 (mask4 45)):=(noSquare_image φ hf R G hG).mpr hSR
  have hnr:NoRecip G.2:=(noRecip_class G).mp
    ((congrArg noRecipD hG).mpr ((noRecip_image φ hf S).mpr
      ((z1124 L).mpr (male_noRecip N color b c))))
  have hF:NoInFork G.2:=(noInFork_class G).mp
    ((congrArg (patternD 3 z1106) hG).mpr
      ((z1112 φ hf 3 (by decide) (by decide) z1106 S).mpr
        ((noInFork_classOn L).mpr (male_noInFork N color b c))))
  have hPath:HasPathTest 4 (classOf G):=
    (congrArg (HasPathTest 4) hG).mpr ((hasPathTest_image φ hf 4 S).mpr (male_has_path N (by omega) color b c))
  have hLeaf:=φ.map_rel_iff.mpr (male_leaf_sub N color b c)
  rw [leaf_image φ hf N (by omega) color b,← hG] at hLeaf
  have hLoops:loopsD (classOf G)=1+(if b then 1 else 0)+(if c then 1 else 0):=
    (congrArg loopsD hG).trans ((loops_image φ (hf unlooped (by decide)) S).trans
      ((z1142 L).trans (male_loops N color b c)))
  exact hG.symm.trans (male_characterization N hN color b c G hsize hB hD hBull hSquare hnr hF hPath hLeaf hLoops)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section OneExtraEquiv
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
theorem one_extra_equiv (f:V→W) (hf:Function.Injective f)
    (hc:Fintype.card W=Fintype.card V+1):
    ∃ e:Option V ≃ W,∀ a,e (some a)=f a:=by
  classical
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf hc
  have hz:∀ v,z≠f v:=by
    intro v h
    exact hz0 (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,h.symm⟩)
  let g:Option V→W:=fun a=>a.elim z f
  have hgi:Function.Injective g:=by
    intro a b h
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some b=>exact (hz b h).elim
    | some a=>
      cases b with
      | none=>exact (hz a h.symm).elim
      | some b=>exact congrArg some (hf h)
  have hgc:Fintype.card (Option V)=Fintype.card W:=by simpa using hc.symm
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hgc⟩),fun _=>rfl⟩
end OneExtraEquiv
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section MarkedMarkerRigid
variable {I:Type} [Fintype I] [Nonempty I]
theorem oneChain_into_marked (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (i:I) (f:Fin (N+2)→(I × Fin (N+2)) ⊕ I) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val∨a=b∧a=(color i).succ)↔
      (z1014 N color G).Adj (f a) (f b)):∀ a,f a=Sum.inl (i,a):=by
  classical
  have hnonroot:∃ u j a,f u=Sum.inl (j,a)∧a.val≠0:=by
    by_contra h
    have hzero:∀ u j a,f u=Sum.inl (j,a)→a.val=0:=by
      intro u j a ha
      by_contra hn
      exact h ⟨u,j,a,ha,hn⟩
    let code:Fin (N+2)→I ⊕ I:=fun u=>match f u with
      | Sum.inl (j,_)=>Sum.inl j
      | Sum.inr j=>Sum.inr j
    have hci:Function.Injective code:=by
      intro u v hcode
      cases hu:f u with
      | inl x=>
        rcases x with ⟨j,a⟩
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          have hjk:j=k:=Sum.inl.inj hcode
          have hab:a=b:=Fin.ext ((hzero u j a hu).trans (hzero v k b hv).symm)
          apply hf
          rw [hu,hv,hjk,hab]
        | inr k=>
          simp only [code,hu,hv] at hcode
          cases hcode
      | inr j=>
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          cases hcode
        | inr k=>
          simp only [code,hu,hv] at hcode
          have hjk:j=k:=Sum.inr.inj hcode
          apply hf
          rw [hu,hv,hjk]
    have hh:=Fintype.card_le_of_injective code hci
    simp only [Fintype.card_fin,Fintype.card_sum] at hh
    omega
  obtain ⟨u0,j,a0,hu0,ha0⟩:=hnonroot
  have hpair:∀ a,a≠u0→(z1014 N color G).Adj (f u0) (f a)∨
      (z1014 N color G).Adj (f a) (f u0):=by
    intro a ha
    have hne:u0.val≠a.val:=fun h=>ha (Fin.ext h).symm
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((he u0 a).mp (Or.inl h))
    · exact Or.inr ((he a u0).mp (Or.inl h))
  have hleft:∀ a,∃ v:Fin (N+2),f a=Sum.inl (j,v):=by
    intro a
    by_cases ha:a=u0
    · exact ⟨a0,by rwa [ha]⟩
    have hadj:=hpair a ha
    cases hfa:f a with
    | inl p=>
      rcases p with ⟨k,v⟩
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact ⟨v,by simpa only [h.1] using hfa⟩
      · exact ⟨v,by simpa only [h.1] using hfa⟩
    | inr k=>
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact (ha0 h.2).elim
      · exact h.elim
  choose g hg using hleft
  have hgi:Function.Injective g:=by
    intro a b h
    apply hf
    rw [hg a,hg b,h]
  have hge:∀ a b,(a.val < b.val∨a=b∧a=(color i).succ)↔
      ((g a).val < (g b).val∨g a=g b∧g a=(color j).succ):=by
    intro a b
    have hh:=he a b
    rw [hg a,hg b] at hh
    simpa only [z1014,true_and] using hh
  have hc:(color i).succ=(color j).succ:=(z1146 _ _).mp
    (sub_equal_size (G:=oneChain (N+1) (color i).succ) (H:=oneChain (N+1) (color j).succ) ⟨g,hgi,hge⟩ rfl)
  have hij:i=j:=hcolor (Fin.succ_inj.mp hc)
  have hm:=z1051 (m:=N+1) (n:=N+1)
    (p:=fun a=>a=(color i).succ) (q:=fun a=>a=(color j).succ) g hgi hge
  intro a
  have hlo:=z1061 g hm a
  have hhi:=z1086 g hm a
  have ha:=a.isLt
  have hga:=(g a).isLt
  have hga':g a=a:=Fin.ext (by omega)
  rw [hg a,hga',← hij]
end MarkedMarkerRigid
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section MarkedOneExtra
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]
theorem marked_one_extra_shape (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (i:I) (H:Digraph V) (hcard:Fintype.card V=N+3)
    (a:Fin (N+2)→V) (ha:Function.Injective a)
    (he:∀ u v,(u.val<v.val∨u=v∧u=(color i).succ)↔H.Adj (a u) (a v))
    (q:V→(I × Fin (N+2)) ⊕ I) (hq:Function.Injective q)
    (hqe:∀ u v,H.Adj u v↔(z1014 N color G).Adj (q u) (q v)):
    (∃ b:Prop,classOn H=classOn (z1009 (oneChain (N+1) (color i).succ).2 b))∨
    classOn H=classOn (leafGraph (N+1) (color i).succ (G.Adj i i)):=by
  classical
  have hqa:∀ u,q (a u)=Sum.inl (i,u):=oneChain_into_marked N color hcolor G hsize i
    (q ∘ a) (hq.comp ha) (fun u v=>(he u v).trans (hqe (a u) (a v)))
  obtain ⟨e,heq⟩:=one_extra_equiv a ha (by simpa only [Fintype.card_fin] using hcard)
  let z:=e none
  have hza:∀ u,z≠a u:=by
    intro u h
    have hh:(none:Option (Fin (N+2)))=some u:=e.injective (h.trans (heq u).symm)
    cases hh
  have hqz:∀ u,q z≠Sum.inl (i,u):=by
    intro u h
    exact hza u (hq (h.trans (hqa u).symm))
  have hiso (hsep:∀ u,¬H.Adj z (a u)∧¬H.Adj (a u) z):
      ∃ b:Prop,classOn H=classOn (z1009 (oneChain (N+1) (color i).succ).2 b):=by
    refine ⟨H.Adj z z,(z1046 _ H e ?_).symm⟩
    intro u v
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some v=>
        change False↔H.Adj z (e (some v))
        rw [heq v]
        exact (iff_false_intro (hsep v).1).symm
    | some u=>
      cases v with
      | none=>
        change False↔H.Adj (e (some u)) z
        rw [heq u]
        exact (iff_false_intro (hsep u).2).symm
      | some v=>simpa only [heq u,heq v,z1009,oneChain,chainFin] using he u v
  cases hz:q z with
  | inl p=>
    rcases p with ⟨j,b⟩
    have hij:i≠j:=by
      intro h
      apply hqz b
      simpa only [h] using hz
    left
    apply hiso
    intro u
    constructor
    · intro hadj
      have hh:=(hqe z (a u)).mp hadj
      rw [hz,hqa u] at hh
      exact hij hh.1.symm
    · intro hadj
      have hh:=(hqe (a u) z).mp hadj
      rw [hz,hqa u] at hh
      exact hij hh.1
  | inr j=>
    by_cases hij:i=j
    · subst j
      right
      apply (z1046 _ H e ?_).symm
      intro u v
      have hh:=hqe (e u) (e v)
      cases u with
      | none=>
        cases v with
        | none=>
          change G.Adj i i↔H.Adj z z
          exact ((hqe z z).trans (by rw [hz]; rfl)).symm
        | some v=>
          rw [heq v] at hh
          rw [hqa v] at hh
          change False↔H.Adj z (e (some v))
          rw [heq v]
          exact ((hqe z (a v)).trans (by rw [hz,hqa v]; rfl)).symm
      | some u=>
        rw [heq u] at hh
        cases v with
        | none=>
          rw [hqa u] at hh
          change u.val=0↔H.Adj (e (some u)) z
          rw [heq u]
          exact (hh.trans (by rw [hz]; simp only [z1014,true_and])).symm
        | some v=>simpa only [heq u,heq v,leafGraph] using he u v
    · left
      apply hiso
      intro u
      constructor
      · intro hadj
        have hh:=(hqe z (a u)).mp hadj
        rw [hz,hqa u] at hh
        exact hh
      · intro hadj
        have hh:=(hqe (a u) z).mp hadj
        rw [hz,hqa u] at hh
        exact hij hh.1
end MarkedOneExtra
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
def ExtOver (marker:D) (k:ℕ) (y:D):Prop:=rank y=rank marker+k∧SubLE marker y
def AllOver (marker:D) (k:ℕ) (P:D→Prop) (x:D):Prop:=
  ∀ y,ExtOver marker k y→SubLE y x→P y
theorem extOver_image (φ:SubLE ≃r SubLE) (marker:D) (k:ℕ) (y:D):
    ExtOver (φ marker) k (φ y)↔ExtOver marker k y:=by
  simp only [ExtOver,z1011,φ.map_rel_iff]
theorem allOver_image (φ:SubLE ≃r SubLE) (P:D→Prop) (hP:∀ y,P (φ y)↔P y)
    (marker:D) (k:ℕ) (x:D):AllOver (φ marker) k P (φ x)↔AllOver marker k P x:=by
  constructor
  · intro h y hy hyx
    exact (hP y).mp (h (φ y) ((extOver_image φ marker k y).mpr hy) (φ.map_rel_iff.mpr hyx))
  · intro h y hy hyx
    have hy':ExtOver marker k (φ.symm y):=
      (extOver_image φ marker k (φ.symm y)).mp (by simpa only [RelIso.apply_symm_apply] using hy)
    have hyx':SubLE (φ.symm y) x:=by simpa using φ.symm.map_rel_iff.mpr hyx
    have hh:=(hP (φ.symm y)).mpr (h _ hy' hyx')
    simpa only [RelIso.apply_symm_apply] using hh
def AnchorBody (marker left right:D) (k:ℕ) (y:D):Prop:=
  ExtOver marker k y∧SubLE left y∧SubLE right y
def ReadAt (marker left right:D) (k:ℕ) (P:D→Prop) (x:D):Prop:=
  ∃ y,AnchorBody marker left right k y∧P y∧SubLE y x
theorem anchorBody_image (φ:SubLE ≃r SubLE) (marker left right:D) (k:ℕ) (y:D):
    AnchorBody (φ marker) (φ left) (φ right) k (φ y)↔AnchorBody marker left right k y:=by
  simp only [AnchorBody,extOver_image,φ.map_rel_iff]
theorem readAt_image (φ:SubLE ≃r SubLE) (P:D→Prop) (hP:∀ y,P (φ y)↔P y)
    (marker left right:D) (k:ℕ) (x:D):
    ReadAt (φ marker) (φ left) (φ right) k P (φ x)↔ReadAt marker left right k P x:=by
  constructor
  · rintro ⟨y,hy,hpy,hyx⟩
    refine ⟨φ.symm y,?_,?_,?_⟩
    · exact (anchorBody_image φ marker left right k (φ.symm y)).mp
        (by simpa only [RelIso.apply_symm_apply] using hy)
    · exact (hP (φ.symm y)).mp (by simpa only [RelIso.apply_symm_apply] using hpy)
    · simpa using φ.symm.map_rel_iff.mpr hyx
  · rintro ⟨y,hy,hpy,hyx⟩
    exact ⟨φ y,(anchorBody_image φ marker left right k y).mpr hy,(hP y).mpr hpy,φ.map_rel_iff.mpr hyx⟩
def z1079 (marker left right x:D):Prop:=ReadAt marker left right 1 (fun _=>True) x
def OneWayAt (marker left right tail x:D):Prop:=ReadAt marker left right 2 (SubLE tail) x
def BidiAt (marker left right x:D):Prop:=ReadAt marker left right 2 (fun y=>¬noRecipD y) x
theorem sharedLabelAt_image (φ:SubLE ≃r SubLE) (marker left right:D)
    (hm:φ marker=marker) (hl:φ left=left) (hr:φ right=right) (x:D):
    z1079 marker left right (φ x)↔z1079 marker left right x:=by
  simpa only [z1079,hm,hl,hr] using readAt_image φ (fun _=>True) (fun _=>Iff.rfl) marker left right 1 x
theorem oneWayAt_image (φ:SubLE ≃r SubLE) (marker left right tail:D)
    (hm:φ marker=marker) (hl:φ left=left) (hr:φ right=right) (ht:φ tail=tail) (x:D):
    OneWayAt marker left right tail (φ x)↔OneWayAt marker left right tail x:=by
  have hp:∀ y,SubLE tail (φ y)↔SubLE tail y:=by
    intro y
    have hh:SubLE (φ tail) (φ y)↔SubLE tail y:=φ.map_rel_iff
    simpa only [ht] using hh
  simpa only [OneWayAt,hm,hl,hr] using readAt_image φ (SubLE tail) hp marker left right 2 x
theorem bidiAt_image (φ:SubLE ≃r SubLE) (hf:∀ y,rank y≤3→φ y=y)
    (marker left right:D) (hm:φ marker=marker) (hl:φ left=left) (hr:φ right=right) (x:D):
    BidiAt marker left right (φ x)↔BidiAt marker left right x:=by
  have hp:∀ y,(¬noRecipD (φ y))↔¬noRecipD y:=fun y=>not_congr (noRecip_image φ hf y)
  simpa only [BidiAt,hm,hl,hr] using readAt_image φ (fun y=>¬noRecipD y) hp marker left right 2 x
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
def z1099 (N:ℕ) (color:Fin (N+1)) (bit:Prop) (y:D):Prop:=
  (∃ b:Prop,y=classOn (z1009 (oneChain N color).2 b))∨
    y=classOn (leafGraph N color bit)
theorem allowedOne_image (φ:SubLE ≃r SubLE) (N:ℕ) (color:Fin (N+1)) (bit:Prop)
    (hiso:∀ b:Prop,φ (classOn (z1009 (oneChain N color).2 b))=
      classOn (z1009 (oneChain N color).2 b))
    (hleaf:φ (classOn (leafGraph N color bit))=classOn (leafGraph N color bit)) (y:D):
    z1099 N color bit (φ y)↔z1099 N color bit y:=by
  constructor
  · rintro (⟨b,hb⟩|hl)
    · exact Or.inl ⟨b,φ.injective (hb.trans (hiso b).symm)⟩
    · exact Or.inr (φ.injective (hl.trans hleaf.symm))
  · rintro (⟨b,rfl⟩|rfl)
    · exact Or.inl ⟨b,hiso b⟩
    · exact Or.inr hleaf
section MarkedAllowedOne
variable {I:Type} [Fintype I] [Nonempty I]
theorem marked_allOne (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2) (i:I):
    AllOver (classOn (oneChain (N+1) (color i).succ).2) 1
      (z1099 (N+1) (color i).succ (G.Adj i i)) (classOn (z1014 N color G)):=by
  intro y hy hyx
  obtain ⟨H,hH⟩:=z1019 y
  have hcy:classOn H.2=y:=(z1016 H).trans hH
  have hcard:Fintype.card (Fin (H.1+1))=N+3:=by
    have hrm:rank (classOn (oneChain (N+1) (color i).succ).2)=N+2:=by
      rw [z1028]
      exact Fintype.card_fin _
    calc
      Fintype.card (Fin (H.1+1))=rank (classOn H.2):=(z1028 _).symm
      _=rank y:=congrArg rank hcy
      _=N+3:=by simpa only [hrm] using hy.1
  have hmarker:SubLE (classOn (oneChain (N+1) (color i).succ).2) (classOn H.2):=by
    rw [hcy]
    exact hy.2
  obtain ⟨a,ha,he⟩:=(z1017 _ _).mp hmarker
  have hsub:SubLE (classOn H.2) (classOn (z1014 N color G)):=by
    rwa [hcy]
  obtain ⟨q,hq,hqe⟩:=(z1017 _ _).mp hsub
  have he':∀ u v,(u.val<v.val∨u=v∧u=(color i).succ)↔H.2.Adj (a u) (a v):=he
  have hh:=marked_one_extra_shape N color hcolor G hsize i H.2 hcard a ha he' q hq hqe
  exact (congrArg (z1099 (N+1) (color i).succ (G.Adj i i)) hcy).mp hh
end MarkedAllowedOne
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section IsolatedCongr
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
theorem addIsolated_classOn_equiv (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v↔H.Adj (e u) (e v)) (b:Prop):
    classOn (z1009 G b)=classOn (z1009 H b):=by
  apply z1046 _ _ (Equiv.optionCongr e)
  intro u v
  cases u with
  | none=>cases v <;> rfl
  | some u=>
    cases v with
    | none=>rfl
    | some v=>exact he u v
end IsolatedCongr
theorem oneChain_extra_image (φ:SubLE ≃r SubLE) (hf:∀ y,rank y≤3→φ y=y)
    (N:ℕ) (color:Fin (N+1)) (b:Prop):
    φ (classOn (z1009 (oneChain N color).2 b))=classOn (z1009 (oneChain N color).2 b):=by
  let c:Unit→Fin (N+1):=fun _=>color
  let e:Unit × Fin (N+1) ≃ Fin (N+1):={
    toFun:=Prod.snd
    invFun:=fun v=>((),v)
    left_inv:=by
      rintro ⟨u,v⟩
      cases u
      rfl
    right_inv:=fun _=>rfl }
  have he:∀ u v,(z1006 N c).Adj u v↔(oneChain N color).2.Adj (e u) (e v):=by
    rintro ⟨a,u⟩ ⟨b,v⟩
    cases a
    cases b
    change (Unit.unit=Unit.unit∧_)↔_
    simp only [true_and]
    rfl
  have hcong:=addIsolated_classOn_equiv (z1006 N c) (oneChain N color).2 e he b
  have hfix:=marker_extra_image φ hf N c (fun u v h=>Subsingleton.elim _ _) b
  exact (congrArg φ hcong.symm).trans (hfix.trans hcong)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section MarkedAllOneImage
variable {I:Type} [Fintype I] [Nonempty I]
theorem marked_allOne_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (hN:1≤N) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2) (i:I):
    AllOver (classOn (oneChain (N+1) (color i).succ).2) 1
      (z1099 (N+1) (color i).succ (G.Adj i i)) (φ (classOn (z1014 N color G))):=by
  have hm:φ (classOn (oneChain (N+1) (color i).succ).2)=classOn (oneChain (N+1) (color i).succ).2:=by
    rw [z1016]
    exact oneChain_image φ hf (N+1) (color i).succ
  have hp:∀ y,z1099 (N+1) (color i).succ (G.Adj i i) (φ y)↔
      z1099 (N+1) (color i).succ (G.Adj i i) y:=
    allowedOne_image φ (N+1) (color i).succ (G.Adj i i)
      (oneChain_extra_image φ hf (N+1) (color i).succ)
      (leaf_image φ hf (N+1) (by omega) (color i).succ (G.Adj i i))
  have hh:=allOver_image φ _ hp (classOn (oneChain (N+1) (color i).succ).2) 1
    (classOn (z1014 N color G))
  rw [hm] at hh
  exact hh.mpr (marked_allOne N color hcolor G hsize i)
end MarkedAllOneImage
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section WeakMarkedGraph
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z1004 (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop):
    Digraph ((I × Fin (N+2)) ⊕ E) where
  Adj u v:=match u,v with
    | Sum.inl (i,a),Sum.inl (j,b)=>i=j∧(a.val<b.val∨a=b∧a=(color i).succ)
    | Sum.inl (i,a),Sum.inr e=>attach i e∧a.val=0
    | Sum.inr _,Sum.inl _=>False
    | Sum.inr e,Sum.inr f=>G.Adj e f
theorem z1085 (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph E) (attach:I→E→Prop)
    (hsize:Fintype.card I+Fintype.card E < N+2)
    (i:I) (f:Fin (N+2)→(I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val∨a=b∧a=(color i).succ)↔
      (z1004 N color G attach).Adj (f a) (f b)):∀ a,f a=Sum.inl (i,a):=by
  classical
  have hnonroot:∃ u j a,f u=Sum.inl (j,a)∧a.val≠0:=by
    by_contra h
    have hzero:∀ u j a,f u=Sum.inl (j,a)→a.val=0:=by
      intro u j a ha
      by_contra hn
      exact h ⟨u,j,a,ha,hn⟩
    let code:Fin (N+2)→I ⊕ E:=fun u=>match f u with
      | Sum.inl (j,_)=>Sum.inl j
      | Sum.inr j=>Sum.inr j
    have hci:Function.Injective code:=by
      intro u v hcode
      cases hu:f u with
      | inl x=>
        rcases x with ⟨j,a⟩
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          have hjk:j=k:=Sum.inl.inj hcode
          have hab:a=b:=Fin.ext ((hzero u j a hu).trans (hzero v k b hv).symm)
          apply hf
          rw [hu,hv,hjk,hab]
        | inr k=>
          simp only [code,hu,hv] at hcode
          cases hcode
      | inr j=>
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          cases hcode
        | inr k=>
          simp only [code,hu,hv] at hcode
          have hjk:j=k:=Sum.inr.inj hcode
          apply hf
          rw [hu,hv,hjk]
    have hh:=Fintype.card_le_of_injective code hci
    simp only [Fintype.card_fin,Fintype.card_sum] at hh
    omega
  obtain ⟨u0,j,a0,hu0,ha0⟩:=hnonroot
  have hpair:∀ a,a≠u0→(z1004 N color G attach).Adj (f u0) (f a)∨
      (z1004 N color G attach).Adj (f a) (f u0):=by
    intro a ha
    have hne:u0.val≠a.val:=fun h=>ha (Fin.ext h).symm
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((he u0 a).mp (Or.inl h))
    · exact Or.inr ((he a u0).mp (Or.inl h))
  have hleft:∀ a,∃ v:Fin (N+2),f a=Sum.inl (j,v):=by
    intro a
    by_cases ha:a=u0
    · exact ⟨a0,by rwa [ha]⟩
    have hadj:=hpair a ha
    cases hfa:f a with
    | inl p=>
      rcases p with ⟨k,v⟩
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact ⟨v,by simpa only [h.1] using hfa⟩
      · exact ⟨v,by simpa only [h.1] using hfa⟩
    | inr k=>
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact (ha0 h.2).elim
      · exact h.elim
  choose g hg using hleft
  have hgi:Function.Injective g:=by
    intro a b h
    apply hf
    rw [hg a,hg b,h]
  have hge:∀ a b,(a.val < b.val∨a=b∧a=(color i).succ)↔
      ((g a).val < (g b).val∨g a=g b∧g a=(color j).succ):=by
    intro a b
    have hh:=he a b
    rw [hg a,hg b] at hh
    simpa only [z1004,true_and] using hh
  have hc:(color i).succ=(color j).succ:=(z1146 _ _).mp
    (sub_equal_size (G:=oneChain (N+1) (color i).succ) (H:=oneChain (N+1) (color j).succ) ⟨g,hgi,hge⟩ rfl)
  have hij:i=j:=hcolor (Fin.succ_inj.mp hc)
  have hm:=z1051 (m:=N+1) (n:=N+1)
    (p:=fun a=>a=(color i).succ) (q:=fun a=>a=(color j).succ) g hgi hge
  intro a
  have hlo:=z1061 g hm a
  have hhi:=z1086 g hm a
  have ha:=a.isLt
  have hga:=(g a).isLt
  have hga':g a=a:=Fin.ext (by omega)
  rw [hg a,hga',← hij]
end WeakMarkedGraph
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
def z1037 (N:ℕ) (color:Fin (N+1)) (attach bit:Prop):
    Digraph (Option (Fin (N+2))) where
  Adj u v:=match u,v with
    | some a,some b=>a.val<b.val∨a=b∧a=color.succ
    | some a,none=>attach∧a.val=0
    | none,some _=>False
    | none,none=>bit
def z1110 (N:ℕ):Option (Fin (N+2)) ≃ (Unit × Fin (N+2)) ⊕ Unit where
  toFun v:=match v with | some a=>Sum.inl ((),a) | none=>Sum.inr ()
  invFun v:=match v with | Sum.inl (_,a)=>some a | Sum.inr _=>none
  left_inv v:=by cases v <;> rfl
  right_inv v:=by
    cases v with
    | inl p=>rcases p with ⟨u,a⟩; cases u; rfl
    | inr u=>cases u; rfl
theorem rootExtra_strong (N:ℕ) (color:Fin (N+1)) (attach bit:Prop):
    ∀ u v,(z1037 N color attach bit).Adj u v↔
      (z1004 N (fun _:Unit=>color) (⟨fun _ _:Unit=>bit⟩:Digraph Unit)
        (fun _ _=>attach)).Adj (z1110 N u) (z1110 N v):=by
  intro u v
  cases u <;> cases v <;> simp only [z1037,z1004,z1110,Equiv.coe_fn_mk,true_and]
theorem oneChain_into_rootExtra (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (attach bit:Prop)
    (f:Fin (N+2)→Option (Fin (N+2))) (hf:Function.Injective f)
    (he:∀ a b,(a.val<b.val∨a=b∧a=color.succ)↔(z1037 N color attach bit).Adj (f a) (f b)):
    ∀ a,f a=some a:=by
  have hh:=z1085 N (fun _:Unit=>color) (fun _ _ _=>Subsingleton.elim _ _)
    (⟨fun _ _:Unit=>bit⟩:Digraph Unit) (fun _ _=>attach)
    (by simp only [Fintype.card_unit]; omega) () ((z1110 N) ∘ f)
    ((z1110 N).injective.comp hf)
    (fun a b=>(he a b).trans (rootExtra_strong N color attach bit (f a) (f b)))
  intro a
  exact (z1110 N).injective (hh a)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem rootExtra_of_class (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (attach bit:Prop)
    (H:Digraph (Option (Fin (N+2))))
    (hmarker:∀ a b,(a.val<b.val∨a=b∧a=color.succ)↔H.Adj (some a) (some b))
    (hclass:classOn H=classOn (z1037 N color attach bit)):
    (H.Adj none none↔bit)∧(∀ a,¬H.Adj none (some a))∧
      (∀ a,H.Adj (some a) none↔attach∧a.val=0):=by
  have hs:SubLE (classOn H) (classOn (z1037 N color attach bit)):=by
    rw [hclass]
    exact relation_refl _
  obtain ⟨q,hq,hqe⟩:=(z1017 _ _).mp hs
  have hsome:∀ a,q (some a)=some a:=oneChain_into_rootExtra N hN color attach bit
    (q ∘ some) (hq.comp (Option.some_injective _)) (fun a b=>(hmarker a b).trans (hqe _ _))
  have hnone:q none=none:=by
    cases hh:q none with
    | none=>rfl
    | some a=>
      have hh':(none:Option (Fin (N+2)))=some a:=hq (hh.trans (hsome a).symm)
      cases hh'
  refine ⟨?_,?_,?_⟩
  · simpa only [hnone,z1037] using hqe none none
  · intro a ha
    have hh:=(hqe none (some a)).mp ha
    simpa only [hnone,hsome a,z1037] using hh
  · intro a
    simpa only [hnone,hsome a,z1037] using hqe (some a) none
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem isolated_rootExtra (N:ℕ) (color:Fin (N+1)) (b:Prop):
    classOn (z1009 (oneChain (N+1) color.succ).2 b)=classOn (z1037 N color False b):=by
  apply z1046 _ _ (Equiv.refl _)
  intro u v
  change (z1009 (oneChain (N+1) color.succ).2 b).Adj u v↔(z1037 N color False b).Adj u v
  cases u <;> cases v <;> simp [z1009,oneChain,chainFin,z1037]
theorem leaf_rootExtra (N:ℕ) (color:Fin (N+1)) (b:Prop):
    classOn (leafGraph (N+1) color.succ b)=classOn (z1037 N color True b):=by
  apply z1046 _ _ (Equiv.refl _)
  intro u v
  change (leafGraph (N+1) color.succ b).Adj u v↔(z1037 N color True b).Adj u v
  cases u <;> cases v <;> simp [leafGraph,z1037]
theorem allowedOne_attachments (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (bit:Prop)
    (H:Digraph (Option (Fin (N+2))))
    (hmarker:∀ a b,(a.val<b.val∨a=b∧a=color.succ)↔H.Adj (some a) (some b))
    (hAllow:z1099 (N+1) color.succ bit (classOn H)):
    (∀ a,¬H.Adj none (some a))∧
      ((∀ a,¬H.Adj (some a) none)∨
       ((H.Adj none none↔bit)∧(∀ a,H.Adj (some a) none↔a.val=0))):=by
  rcases hAllow with ⟨b,hb⟩ | hb
  · have hh:=rootExtra_of_class N hN color False b H hmarker (hb.trans (isolated_rootExtra N color b))
    refine ⟨hh.2.1,Or.inl ?_⟩
    intro a ha
    exact ((hh.2.2 a).mp ha).1
  · have hh:=rootExtra_of_class N hN color True bit H hmarker (hb.trans (leaf_rootExtra N color bit))
    refine ⟨hh.2.1,Or.inr ⟨hh.1,?_⟩⟩
    intro a
    simpa only [true_and] using hh.2.2 a
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section AllOneAttachment
variable {V:Type} [Fintype V] [Nonempty V]
theorem allOne_attachment (N:ℕ) (hN:1≤N) (color:Fin (N+1)) (bit:Prop)
    (H:Digraph V)
    (hAll:AllOver (classOn (oneChain (N+1) color.succ).2) 1
      (z1099 (N+1) color.succ bit) (classOn H))
    (f:Fin (N+2)→V) (hf:Function.Injective f)
    (hfe:∀ a b,(a.val<b.val∨a=b∧a=color.succ)↔H.Adj (f a) (f b))
    (z:V) (hz:∀ a,z≠f a):
    (∀ a,¬H.Adj z (f a))∧
      ((∀ a,¬H.Adj (f a) z)∨
       ((H.Adj z z↔bit)∧(∀ a,H.Adj (f a) z↔a.val=0))):=by
  let e:Option (Fin (N+2))→V:=fun a=>a.elim z f
  let K:Digraph (Option (Fin (N+2))):=⟨fun a b=>H.Adj (e a) (e b)⟩
  have hei:Function.Injective e:=by
    intro a b h
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some b=>exact (hz b h).elim
    | some a=>
      cases b with
      | none=>exact (hz a h.symm).elim
      | some b=>exact congrArg some (hf h)
  have hsub:SubLE (classOn K) (classOn H):=z1021 K H e hei (fun _ _=>Iff.rfl)
  have hmark:SubLE (classOn (oneChain (N+1) color.succ).2) (classOn K):=
    z1021 _ K some (Option.some_injective _) hfe
  have hr:rank (classOn K)=rank (classOn (oneChain (N+1) color.succ).2)+1:=by
    rw [z1028,z1028,Fintype.card_option]
    rfl
  have hallow:=hAll _ ⟨hr,hmark⟩ hsub
  exact allowedOne_attachments N hN color bit K hfe hallow
end AllOneAttachment
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
abbrev Outside {A V:Type} (f:A→V):={v:V // ∀ a,v≠f a}
noncomputable instance outsideFintype {A V:Type} [Fintype V] (f:A→V):Fintype (Outside f):=by
  classical
  infer_instance
noncomputable def z1096 {A V:Type} (f:A→V) (hf:Function.Injective f):
    A ⊕ Outside f ≃ V:=by
  classical
  let g:A ⊕ Outside f→V:=Sum.elim f Subtype.val
  apply Equiv.ofBijective g
  constructor
  · intro a b h
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact congrArg Sum.inl (hf h)
      | inr b=>exact (b.2 a h.symm).elim
    | inr a=>
      cases b with
      | inl b=>exact (a.2 b h).elim
      | inr b=>exact congrArg Sum.inr (Subtype.ext h)
  · intro v
    by_cases h:∃ a,f a=v
    · obtain ⟨a,ha⟩:=h
      exact ⟨Sum.inl a,ha⟩
    · exact ⟨Sum.inr ⟨v,fun a ha=>h ⟨a,ha.symm⟩⟩,rfl⟩
@[simp] theorem jointSplitEquiv_inl {A V:Type} (f:A→V) (hf:Function.Injective f) (a:A):
    z1096 f hf (Sum.inl a)=f a:=rfl
@[simp] theorem jointSplitEquiv_inr {A V:Type} (f:A→V) (hf:Function.Injective f) (v:Outside f):
    z1096 f hf (Sum.inr v)=v.val:=rfl
theorem outside_card {A V:Type} [Fintype A] [Fintype V] (f:A→V) (hf:Function.Injective f):
    Fintype.card A+Fintype.card (Outside f)=Fintype.card V:=by
  simpa only [Fintype.card_sum] using Fintype.card_congr (z1096 f hf)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section WeakSplit
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]
def splitExtra (H:Digraph V) {N:ℕ} (f:I × Fin (N+2)→V):Digraph (Outside f):=
  ⟨fun u v=>H.Adj u.val v.val⟩
def splitAttach (N:ℕ) (H:Digraph V) (f:I × Fin (N+2)→V) (i:I) (e:Outside f):Prop:=
  H.Adj (f (i,0)) e.val
theorem weak_split_strong (N:ℕ) (hN:1≤N) (color:I→Fin (N+1)) (bit:I→Prop)
    (H:Digraph V) (f:I × Fin (N+2)→V) (hf:Function.Injective f)
    (he:∀ u v,(z1006 (N+1) (fun i=>(color i).succ)).Adj u v↔H.Adj (f u) (f v))
    (hA:∀ i,AllOver (classOn (oneChain (N+1) (color i).succ).2) 1
      (z1099 (N+1) (color i).succ (bit i)) (classOn H)):
    ∀ u v,(z1004 N color (splitExtra H f) (splitAttach N H f)).Adj u v↔
      H.Adj (z1096 f hf u) (z1096 f hf v):=by
  have ha (i:I) (e:Outside f):=allOne_attachment N hN (color i) (bit i) H (hA i)
    (fun a=>f (i,a)) (fun _ _ h=>congrArg Prod.snd (hf h))
    (fun a b=>by simpa only [z1006,true_and] using he (i,a) (i,b)) e.val
    (fun a=>e.2 (i,a))
  have hroot (i:I) (e:Outside f) (a:Fin (N+2)):
      H.Adj (f (i,a)) e.val↔splitAttach N H f i e∧a.val=0:=by
    rcases (ha i e).2 with hn | ⟨hb,hr⟩
    · constructor
      · intro h
        exact (hn a h).elim
      · intro h
        exact (hn 0 h.1).elim
    · have hz:splitAttach N H f i e:=(hr 0).mpr rfl
      constructor
      · intro h
        exact ⟨hz,(hr a).mp h⟩
      · intro h
        exact (hr a).mpr h.2
  intro u v
  cases u with
  | inl u=>
    rcases u with ⟨i,a⟩
    cases v with
    | inl v=>exact he (i,a) v
    | inr e=>exact (hroot i e a).symm
  | inr e=>
    cases v with
    | inl v=>
      rcases v with ⟨i,a⟩
      exact (iff_false_intro ((ha i e).1 a)).symm
    | inr e'=>rfl
theorem weak_split_class (N:ℕ) (hN:1≤N) (color:I→Fin (N+1)) (bit:I→Prop)
    (H:Digraph V) (f:I × Fin (N+2)→V) (hf:Function.Injective f)
    (he:∀ u v,(z1006 (N+1) (fun i=>(color i).succ)).Adj u v↔H.Adj (f u) (f v))
    (hA:∀ i,AllOver (classOn (oneChain (N+1) (color i).succ).2) 1
      (z1099 (N+1) (color i).succ (bit i)) (classOn H)):
    classOn (z1004 N color (splitExtra H f) (splitAttach N H f))=classOn H:=
  z1046 _ _ (z1096 f hf) (weak_split_strong N hN color bit H f hf he hA)
end WeakSplit
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section WeakLabels
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
theorem weak_leaf_embedding (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (i:I) (bit:Prop) (f:Option (Fin (N+2))→(I × Fin (N+2)) ⊕ E)
    (hf:Function.Injective f)
    (he:∀ u v,(leafGraph (N+1) (color i).succ bit).Adj u v↔
      (z1004 N color G attach).Adj (f u) (f v)):
    ∃ e:E,f none=Sum.inr e∧attach i e∧(G.Adj e e↔bit)∧
      ∀ a,f (some a)=Sum.inl (i,a):=by
  have hmarker:∀ a,f (some a)=Sum.inl (i,a):=
    z1085 N color hcolor G attach hsize i (fun a=>f (some a))
      (hf.comp (Option.some_injective _)) (fun a b=>he (some a) (some b))
  have harc:(z1004 N color G attach).Adj (f (some 0)) (f none):=
    (he (some 0) none).mp rfl
  cases hn:f none with
  | inl p=>
    rcases p with ⟨j,a⟩
    rw [hmarker 0,hn] at harc
    have hij:i=j:=harc.1
    have heq:f none=f (some a):=by rw [hn,hmarker a,hij]
    have hh:(none:Option (Fin (N+2)))=some a:=hf heq
    cases hh
  | inr e=>
    refine ⟨e,rfl,?_,?_,hmarker⟩
    · rw [hmarker 0,hn] at harc
      exact harc.1
    · have hh:=he none none
      rw [hn] at hh
      exact hh.symm
theorem z1075 (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i:I) (bit:Prop) (f:Option (Fin (N+2))→(I × Fin (N+2)) ⊕ E)
    (hf:Function.Injective f)
    (he:∀ u v,(leafGraph (N+1) (color i).succ bit).Adj u v↔
      (z1004 N color G attach).Adj (f u) (f v)):
    f none=Sum.inr (label i)∧∀ a,f (some a)=Sum.inl (i,a):=by
  obtain ⟨e,he,hA,hbit,hm⟩:=weak_leaf_embedding N color hcolor G attach hsize i bit f hf he
  exact ⟨he.trans (congrArg Sum.inr ((hlabel i e).mp hA)),hm⟩
theorem weak_leaf_sub_label (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (i:I) (bit:Prop)
    (hsub:SubLE (classOn (leafGraph (N+1) (color i).succ bit))
      (classOn (z1004 N color G attach))):
    ∃ e:E,attach i e∧(G.Adj e e↔bit):=by
  obtain ⟨f,hf,he⟩:=(z1017 _ _).mp hsub
  obtain ⟨e,_,ha,hb,_⟩:=weak_leaf_embedding N color hcolor G attach hsize i bit f hf he
  exact ⟨e,ha,hb⟩
theorem weak_male_embedding (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i:I) (b c:Prop)
    (f:Option (Option (Fin (N+2)))→(I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (he:∀ u v,(maleGraph (N+1) (color i).succ b c).Adj u v↔
      (z1004 N color G attach).Adj (f u) (f v)):
    ∃ e:E,f none=Sum.inr e∧e≠label i∧G.Adj (label i) e∧¬G.Adj e (label i)∧
      (G.Adj e e↔c)∧f (some none)=Sum.inr (label i)∧
      ∀ a,f (some (some a))=Sum.inl (i,a):=by
  have hleaf:=z1075 N color hcolor G attach hsize label hlabel i b
    (fun a=>f (some a)) (hf.comp (Option.some_injective _)) (fun u v=>he (some u) (some v))
  have harc:(z1004 N color G attach).Adj (f (some none)) (f none):=
    (he (some none) none).mp rfl
  cases hn:f none with
  | inl p=>
    rw [hleaf.1,hn] at harc
    exact harc.elim
  | inr e=>
    refine ⟨e,rfl,?_,?_,?_,?_,hleaf.1,hleaf.2⟩
    · intro h
      have hh:(none:Option (Option (Fin (N+2))))=some none:=
        hf (by rw [hn,hleaf.1,h])
      cases hh
    · rwa [hleaf.1,hn] at harc
    · intro hback
      have hh:(z1004 N color G attach).Adj (f none) (f (some none)):=by
        rw [hn,hleaf.1]
        exact hback
      exact (he none (some none)).mpr hh
    · have hh:=he none none
      rw [hn] at hh
      exact hh.symm
end WeakLabels
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3CliqueAttachment
def z1029 {m:ℕ} (F:SimpleGraph (Fin m)):Prop:=
  ∀ s:Finset (Fin m),m-2≤s.card→
    (∀ i ∈ s,∀ j ∈ s,i≠j→F.Adj i j)→
    ∃ a b,a ∉ s∧b ∉ s∧a≠b∧
      (∃ i ∈ s,F.Adj a i)∧(∃ i ∈ s,F.Adj b i)
end U3CliqueAttachment
namespace U3DigraphSmall
open U3CliqueAttachment
def claw_pair_connector:z1029 (z1007 (mask4 11)):=by
  unfold z1029
  decide +kernel
def bowtie_pair_connector:z1029 (z1007 (mask5 591)):=by
  unfold z1029
  decide +kernel
end U3DigraphSmall
namespace U3CliqueAttachment
section NearClique
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
theorem near_clique_avoids {m:ℕ} (F:SimpleGraph (Fin m)) (hcert:z1029 F)
    (C:Finset V) (hsmall:(Finset.univ \ C).card≤2)
    (hcl:∀ u ∈ C,∀ v ∈ C,u≠v→G.Adj u v)
    (huni:∀ z w,z ∉ C→w ∉ C→
      (∃ c ∈ C,G.Adj z c)→(∃ c ∈ C,G.Adj w c)→z=w):z1018 G F:=by
  classical
  rintro ⟨f,hf,he⟩
  let s:=Finset.univ.filter (fun i=>f i ∈ C)
  have hmem:∀ i,i ∈ s↔f i ∈ C:=by intro i; simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
  have hcount:(Finset.univ \ s).card≤2:=by
    apply le_trans (Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h=>hf h)) hsmall
    intro i hi
    have hnot:i ∉ s:=(Finset.mem_sdiff.mp hi).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>hnot ((hmem i).mpr h)⟩
  have hsum:(Finset.univ \ s).card+s.card=m:=by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  obtain ⟨a,b,ha,hb,hab,hac,hbc⟩:=hcert s (by omega) (by
    intro i hi j hj hij
    exact (he i j).mpr (hcl (f i) ((hmem i).mp hi) (f j) ((hmem j).mp hj) (hf.ne hij)))
  have hfa:f a ∉ C:=fun h=>ha ((hmem a).mpr h)
  have hfb:f b ∉ C:=fun h=>hb ((hmem b).mpr h)
  have hadj:∃ c ∈ C,G.Adj (f a) c:=by
    obtain ⟨i,hi,hai⟩:=hac
    exact ⟨f i,(hmem i).mp hi,(he a i).mp hai⟩
  have hbadj:∃ c ∈ C,G.Adj (f b) c:=by
    obtain ⟨i,hi,hbi⟩:=hbc
    exact ⟨f i,(hmem i).mp hi,(he b i).mp hbi⟩
  exact hab (hf (huni (f a) (f b) hfa hfb hadj hbadj))
end NearClique
end U3CliqueAttachment
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliqueAttachment
section MarkedTwoExtra
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]
theorem z1135 (N:ℕ) (color:I→Fin (N+1)) (G:Digraph I)
    (i:I) (H:Digraph V) (a:Fin (N+2)→V)
    (q:V→(I × Fin (N+2)) ⊕ I) (hq:Function.Injective q)
    (hqe:∀ u v,H.Adj u v↔(z1014 N color G).Adj (q u) (q v))
    (hqa:∀ u,q (a u)=Sum.inl (i,u))
    (z:V) (hz:∀ u,z≠a u) (u:Fin (N+2)) (hadj:(support H).Adj z (a u)):
    q z=Sum.inr i:=by
  cases hh:q z with
  | inl p=>
    rcases p with ⟨j,b⟩
    have hij:i≠j:=by
      intro h
      have hqzb:q z=q (a b):=by rw [hqa b,hh,h]
      exact hz b (hq hqzb)
    rcases hadj.2 with h | h
    · have he:=(hqe z (a u)).mp h
      rw [hh,hqa u] at he
      exact (hij he.1.symm).elim
    · have he:=(hqe (a u) z).mp h
      rw [hh,hqa u] at he
      exact (hij he.1).elim
  | inr j=>
    rcases hadj.2 with h | h
    · have he:=(hqe z (a u)).mp h
      rw [hh,hqa u] at he
      exact he.elim
    · have he:=(hqe (a u) z).mp h
      rw [hh,hqa u] at he
      simpa only [he.1] using hh
theorem marked_two_extra_avoids (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (i:I) (H:Digraph V) (hcard:Fintype.card V=N+4)
    (a:Fin (N+2)→V) (ha:Function.Injective a)
    (he:∀ u v,(u.val<v.val∨u=v∧u=(color i).succ)↔H.Adj (a u) (a v))
    (q:V→(I × Fin (N+2)) ⊕ I) (hq:Function.Injective q)
    (hqe:∀ u v,H.Adj u v↔(z1014 N color G).Adj (q u) (q v))
    {m:ℕ} (F:SimpleGraph (Fin m)) (hcert:z1029 F):
    z1018 (support H) F:=by
  classical
  have hqa:∀ u,q (a u)=Sum.inl (i,u):=oneChain_into_marked N color hcolor G hsize i
    (q ∘ a) (hq.comp ha) (fun u v=>(he u v).trans (hqe (a u) (a v)))
  let C:=Finset.univ.image a
  have hC:C.card=N+2:=(Finset.card_image_of_injective _ ha).trans (by simp)
  apply near_clique_avoids (support H) F hcert C
  · have hc:(Finset.univ \ C).card=Fintype.card V-C.card:=by
      simpa only [Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ C)
    exact le_of_eq (hc.trans (by rw [hcard,hC]; omega))
  · intro u hu v hv huv
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hv
    refine ⟨huv,?_⟩
    have hbc:b.val≠c.val:=fun h=>huv (congrArg a (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hbc with h | h
    · exact Or.inl ((he b c).mp (Or.inl h))
    · exact Or.inr ((he c b).mp (Or.inl h))
  · intro z w hz hw hzc hwc
    obtain ⟨v,hv,hzv⟩:=hzc
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨v,hv,hwv⟩:=hwc
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hv
    have hz':∀ u,z≠a u:=by
      intro u h
      exact hz (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,h.symm⟩)
    have hw':∀ u,w≠a u:=by
      intro u h
      exact hw (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,h.symm⟩)
    exact hq ((z1135 N color G i H a q hq hqe hqa z hz' b hzv).trans
      (z1135 N color G i H a q hq hqe hqa w hw' c hwv).symm)
end MarkedTwoExtra
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphSmall
def z1003 (v:Fin 10→Fin 2):Bool:=
  let f:=v ∘ pairEquiv5
  decide (z1104 f=16388↔
    ∃ c:Fin 5,degreeOn f Finset.univ c=4∧∀ u,u≠c→degreeOn f Finset.univ u=2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk0:z1001 2 3 (fun v=>z1003 (z1000 0 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk1:z1001 2 3 (fun v=>z1003 (z1000 1 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk2:z1001 2 3 (fun v=>z1003 (z1000 2 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk3:z1001 2 3 (fun v=>z1003 (z1000 3 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk4:z1001 2 3 (fun v=>z1003 (z1000 4 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk5:z1001 2 3 (fun v=>z1003 (z1000 5 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk6:z1001 2 3 (fun v=>z1003 (z1000 6 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk7:z1001 2 3 (fun v=>z1003 (z1000 7 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk8:z1001 2 3 (fun v=>z1003 (z1000 8 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk9:z1001 2 3 (fun v=>z1003 (z1000 9 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk10:z1001 2 3 (fun v=>z1003 (z1000 10 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk11:z1001 2 3 (fun v=>z1003 (z1000 11 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk12:z1001 2 3 (fun v=>z1003 (z1000 12 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk13:z1001 2 3 (fun v=>z1003 (z1000 13 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk14:z1001 2 3 (fun v=>z1003 (z1000 14 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk15:z1001 2 3 (fun v=>z1003 (z1000 15 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk16:z1001 2 3 (fun v=>z1003 (z1000 16 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk17:z1001 2 3 (fun v=>z1003 (z1000 17 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk18:z1001 2 3 (fun v=>z1003 (z1000 18 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk19:z1001 2 3 (fun v=>z1003 (z1000 19 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk20:z1001 2 3 (fun v=>z1003 (z1000 20 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk21:z1001 2 3 (fun v=>z1003 (z1000 21 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk22:z1001 2 3 (fun v=>z1003 (z1000 22 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk23:z1001 2 3 (fun v=>z1003 (z1000 23 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk24:z1001 2 3 (fun v=>z1003 (z1000 24 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk25:z1001 2 3 (fun v=>z1003 (z1000 25 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk26:z1001 2 3 (fun v=>z1003 (z1000 26 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk27:z1001 2 3 (fun v=>z1003 (z1000 27 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk28:z1001 2 3 (fun v=>z1003 (z1000 28 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk29:z1001 2 3 (fun v=>z1003 (z1000 29 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk30:z1001 2 3 (fun v=>z1003 (z1000 30 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk31:z1001 2 3 (fun v=>z1003 (z1000 31 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk32:z1001 2 3 (fun v=>z1003 (z1000 32 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk33:z1001 2 3 (fun v=>z1003 (z1000 33 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk34:z1001 2 3 (fun v=>z1003 (z1000 34 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk35:z1001 2 3 (fun v=>z1003 (z1000 35 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk36:z1001 2 3 (fun v=>z1003 (z1000 36 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk37:z1001 2 3 (fun v=>z1003 (z1000 37 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk38:z1001 2 3 (fun v=>z1003 (z1000 38 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk39:z1001 2 3 (fun v=>z1003 (z1000 39 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk40:z1001 2 3 (fun v=>z1003 (z1000 40 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk41:z1001 2 3 (fun v=>z1003 (z1000 41 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk42:z1001 2 3 (fun v=>z1003 (z1000 42 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk43:z1001 2 3 (fun v=>z1003 (z1000 43 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk44:z1001 2 3 (fun v=>z1003 (z1000 44 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk45:z1001 2 3 (fun v=>z1003 (z1000 45 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk46:z1001 2 3 (fun v=>z1003 (z1000 46 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk47:z1001 2 3 (fun v=>z1003 (z1000 47 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk48:z1001 2 3 (fun v=>z1003 (z1000 48 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk49:z1001 2 3 (fun v=>z1003 (z1000 49 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk50:z1001 2 3 (fun v=>z1003 (z1000 50 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk51:z1001 2 3 (fun v=>z1003 (z1000 51 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk52:z1001 2 3 (fun v=>z1003 (z1000 52 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk53:z1001 2 3 (fun v=>z1003 (z1000 53 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk54:z1001 2 3 (fun v=>z1003 (z1000 54 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk55:z1001 2 3 (fun v=>z1003 (z1000 55 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk56:z1001 2 3 (fun v=>z1003 (z1000 56 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk57:z1001 2 3 (fun v=>z1003 (z1000 57 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk58:z1001 2 3 (fun v=>z1003 (z1000 58 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk59:z1001 2 3 (fun v=>z1003 (z1000 59 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk60:z1001 2 3 (fun v=>z1003 (z1000 60 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk61:z1001 2 3 (fun v=>z1003 (z1000 61 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk62:z1001 2 3 (fun v=>z1003 (z1000 62 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk63:z1001 2 3 (fun v=>z1003 (z1000 63 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk64:z1001 2 3 (fun v=>z1003 (z1000 64 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk65:z1001 2 3 (fun v=>z1003 (z1000 65 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk66:z1001 2 3 (fun v=>z1003 (z1000 66 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk67:z1001 2 3 (fun v=>z1003 (z1000 67 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk68:z1001 2 3 (fun v=>z1003 (z1000 68 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk69:z1001 2 3 (fun v=>z1003 (z1000 69 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk70:z1001 2 3 (fun v=>z1003 (z1000 70 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk71:z1001 2 3 (fun v=>z1003 (z1000 71 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk72:z1001 2 3 (fun v=>z1003 (z1000 72 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk73:z1001 2 3 (fun v=>z1003 (z1000 73 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk74:z1001 2 3 (fun v=>z1003 (z1000 74 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk75:z1001 2 3 (fun v=>z1003 (z1000 75 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk76:z1001 2 3 (fun v=>z1003 (z1000 76 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk77:z1001 2 3 (fun v=>z1003 (z1000 77 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk78:z1001 2 3 (fun v=>z1003 (z1000 78 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk79:z1001 2 3 (fun v=>z1003 (z1000 79 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk80:z1001 2 3 (fun v=>z1003 (z1000 80 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk81:z1001 2 3 (fun v=>z1003 (z1000 81 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk82:z1001 2 3 (fun v=>z1003 (z1000 82 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk83:z1001 2 3 (fun v=>z1003 (z1000 83 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk84:z1001 2 3 (fun v=>z1003 (z1000 84 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk85:z1001 2 3 (fun v=>z1003 (z1000 85 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk86:z1001 2 3 (fun v=>z1003 (z1000 86 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk87:z1001 2 3 (fun v=>z1003 (z1000 87 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk88:z1001 2 3 (fun v=>z1003 (z1000 88 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk89:z1001 2 3 (fun v=>z1003 (z1000 89 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk90:z1001 2 3 (fun v=>z1003 (z1000 90 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk91:z1001 2 3 (fun v=>z1003 (z1000 91 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk92:z1001 2 3 (fun v=>z1003 (z1000 92 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk93:z1001 2 3 (fun v=>z1003 (z1000 93 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk94:z1001 2 3 (fun v=>z1003 (z1000 94 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk95:z1001 2 3 (fun v=>z1003 (z1000 95 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk96:z1001 2 3 (fun v=>z1003 (z1000 96 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk97:z1001 2 3 (fun v=>z1003 (z1000 97 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk98:z1001 2 3 (fun v=>z1003 (z1000 98 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk99:z1001 2 3 (fun v=>z1003 (z1000 99 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk100:z1001 2 3 (fun v=>z1003 (z1000 100 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk101:z1001 2 3 (fun v=>z1003 (z1000 101 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk102:z1001 2 3 (fun v=>z1003 (z1000 102 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk103:z1001 2 3 (fun v=>z1003 (z1000 103 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk104:z1001 2 3 (fun v=>z1003 (z1000 104 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk105:z1001 2 3 (fun v=>z1003 (z1000 105 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk106:z1001 2 3 (fun v=>z1003 (z1000 106 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk107:z1001 2 3 (fun v=>z1003 (z1000 107 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk108:z1001 2 3 (fun v=>z1003 (z1000 108 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk109:z1001 2 3 (fun v=>z1003 (z1000 109 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk110:z1001 2 3 (fun v=>z1003 (z1000 110 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk111:z1001 2 3 (fun v=>z1003 (z1000 111 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk112:z1001 2 3 (fun v=>z1003 (z1000 112 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk113:z1001 2 3 (fun v=>z1003 (z1000 113 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk114:z1001 2 3 (fun v=>z1003 (z1000 114 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk115:z1001 2 3 (fun v=>z1003 (z1000 115 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk116:z1001 2 3 (fun v=>z1003 (z1000 116 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk117:z1001 2 3 (fun v=>z1003 (z1000 117 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk118:z1001 2 3 (fun v=>z1003 (z1000 118 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk119:z1001 2 3 (fun v=>z1003 (z1000 119 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk120:z1001 2 3 (fun v=>z1003 (z1000 120 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk121:z1001 2 3 (fun v=>z1003 (z1000 121 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk122:z1001 2 3 (fun v=>z1003 (z1000 122 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk123:z1001 2 3 (fun v=>z1003 (z1000 123 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk124:z1001 2 3 (fun v=>z1003 (z1000 124 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk125:z1001 2 3 (fun v=>z1003 (z1000 125 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk126:z1001 2 3 (fun v=>z1003 (z1000 126 v))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def bowtie_chunk127:z1001 2 3 (fun v=>z1003 (z1000 127 v))=true:=by decide +kernel
def bowtie_chunks (p:Fin 128):z1001 2 3 (fun v=>z1003 (z1000 p.val v))=true:=by
  fin_cases p
  · exact bowtie_chunk0
  · exact bowtie_chunk1
  · exact bowtie_chunk2
  · exact bowtie_chunk3
  · exact bowtie_chunk4
  · exact bowtie_chunk5
  · exact bowtie_chunk6
  · exact bowtie_chunk7
  · exact bowtie_chunk8
  · exact bowtie_chunk9
  · exact bowtie_chunk10
  · exact bowtie_chunk11
  · exact bowtie_chunk12
  · exact bowtie_chunk13
  · exact bowtie_chunk14
  · exact bowtie_chunk15
  · exact bowtie_chunk16
  · exact bowtie_chunk17
  · exact bowtie_chunk18
  · exact bowtie_chunk19
  · exact bowtie_chunk20
  · exact bowtie_chunk21
  · exact bowtie_chunk22
  · exact bowtie_chunk23
  · exact bowtie_chunk24
  · exact bowtie_chunk25
  · exact bowtie_chunk26
  · exact bowtie_chunk27
  · exact bowtie_chunk28
  · exact bowtie_chunk29
  · exact bowtie_chunk30
  · exact bowtie_chunk31
  · exact bowtie_chunk32
  · exact bowtie_chunk33
  · exact bowtie_chunk34
  · exact bowtie_chunk35
  · exact bowtie_chunk36
  · exact bowtie_chunk37
  · exact bowtie_chunk38
  · exact bowtie_chunk39
  · exact bowtie_chunk40
  · exact bowtie_chunk41
  · exact bowtie_chunk42
  · exact bowtie_chunk43
  · exact bowtie_chunk44
  · exact bowtie_chunk45
  · exact bowtie_chunk46
  · exact bowtie_chunk47
  · exact bowtie_chunk48
  · exact bowtie_chunk49
  · exact bowtie_chunk50
  · exact bowtie_chunk51
  · exact bowtie_chunk52
  · exact bowtie_chunk53
  · exact bowtie_chunk54
  · exact bowtie_chunk55
  · exact bowtie_chunk56
  · exact bowtie_chunk57
  · exact bowtie_chunk58
  · exact bowtie_chunk59
  · exact bowtie_chunk60
  · exact bowtie_chunk61
  · exact bowtie_chunk62
  · exact bowtie_chunk63
  · exact bowtie_chunk64
  · exact bowtie_chunk65
  · exact bowtie_chunk66
  · exact bowtie_chunk67
  · exact bowtie_chunk68
  · exact bowtie_chunk69
  · exact bowtie_chunk70
  · exact bowtie_chunk71
  · exact bowtie_chunk72
  · exact bowtie_chunk73
  · exact bowtie_chunk74
  · exact bowtie_chunk75
  · exact bowtie_chunk76
  · exact bowtie_chunk77
  · exact bowtie_chunk78
  · exact bowtie_chunk79
  · exact bowtie_chunk80
  · exact bowtie_chunk81
  · exact bowtie_chunk82
  · exact bowtie_chunk83
  · exact bowtie_chunk84
  · exact bowtie_chunk85
  · exact bowtie_chunk86
  · exact bowtie_chunk87
  · exact bowtie_chunk88
  · exact bowtie_chunk89
  · exact bowtie_chunk90
  · exact bowtie_chunk91
  · exact bowtie_chunk92
  · exact bowtie_chunk93
  · exact bowtie_chunk94
  · exact bowtie_chunk95
  · exact bowtie_chunk96
  · exact bowtie_chunk97
  · exact bowtie_chunk98
  · exact bowtie_chunk99
  · exact bowtie_chunk100
  · exact bowtie_chunk101
  · exact bowtie_chunk102
  · exact bowtie_chunk103
  · exact bowtie_chunk104
  · exact bowtie_chunk105
  · exact bowtie_chunk106
  · exact bowtie_chunk107
  · exact bowtie_chunk108
  · exact bowtie_chunk109
  · exact bowtie_chunk110
  · exact bowtie_chunk111
  · exact bowtie_chunk112
  · exact bowtie_chunk113
  · exact bowtie_chunk114
  · exact bowtie_chunk115
  · exact bowtie_chunk116
  · exact bowtie_chunk117
  · exact bowtie_chunk118
  · exact bowtie_chunk119
  · exact bowtie_chunk120
  · exact bowtie_chunk121
  · exact bowtie_chunk122
  · exact bowtie_chunk123
  · exact bowtie_chunk124
  · exact bowtie_chunk125
  · exact bowtie_chunk126
  · exact bowtie_chunk127
theorem bowtie_vector (v:Fin 10→Fin 2):z1003 v=true:=by
  let pre:Fin 7→Fin 2:=fun i=>v ⟨i.val,by omega⟩
  let post:Fin 3→Fin 2:=fun i=>v ⟨i.val + 7,by omega⟩
  let p:=z1025 2 7 pre
  have hp:p < 128:=z1139 2 7 (by decide) pre
  have he:z1000 p post=v:=by
    funext i
    unfold z1000
    split_ifs with hi
    · apply Fin.ext
      exact z1054 2 7 (by decide) pre ⟨i.val,hi⟩
    · dsimp [post]
      apply congrArg v
      exact Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_gt hi))
  have h:=z1150 2 3 (fun w=>z1003 (z1000 p w))
    (bowtie_chunks ⟨p,hp⟩) post
  rwa [he] at h
theorem bowtie_certificate (f:PairIx 5→Fin 2):
    z1104 f=16388↔
      ∃ c:Fin 5,degreeOn f Finset.univ c=4∧∀ u,u≠c→degreeOn f Finset.univ u=2:=by
  have h:=bowtie_vector (f ∘ pairEquiv5.symm)
  simpa [z1003,Function.comp_def] using h
end U3DigraphSmall
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment
def HasOf (P:D→Prop) (x:D):Prop:=∃ y,SubLE y x∧P y
theorem noTemplate_iff_notHasOf (n:ℕ) (F:SimpleGraph (Fin (n+1))) (P:D→Prop)
    (hclass:∀ H:FinDigraph,P (classOf H)→Nonempty (support H.2 ≃g F))
    (hfrom:∀ H:FinDigraph,(support H.2 ≃g F)→P (classOf H))
    (G:FinDigraph):z1018 (support G.2) F↔¬HasOf P (classOf G):=by
  classical
  constructor
  · intro hNo hHas
    obtain ⟨y,hy,hs⟩:=hHas
    obtain ⟨H,hH⟩:=z1048 y
    have hsH:P (classOf H):=by rwa [hH]
    obtain ⟨e⟩:=hclass H hsH
    have hyH:SubLE (classOf H) (classOf G):=by rwa [hH]
    obtain ⟨f,hfi,he⟩:=(sub_class H G).mp hyH
    have hsupp:∀ a b,(support H.2).Adj a b↔(support G.2).Adj (f a) (f b):=by
      intro a b
      change (a≠b∧_)↔(f a≠f b∧_)
      rw [hfi.ne_iff,← he,← he]
    apply hNo
    refine ⟨fun i=>f (e.symm i),hfi.comp e.symm.injective,?_⟩
    intro i j
    exact (e.symm.map_adj_iff (v:=i) (w:=j)).symm.trans (hsupp _ _)
  · intro hNo hF
    obtain ⟨f,hfi,he⟩:=hF
    let H:FinDigraph:=⟨n,⟨fun i j=>G.2.Adj (f i) (f j)⟩⟩
    have hsub:SubLE (classOf H) (classOf G):=
      (sub_class H G).mpr ⟨f,hfi,fun _ _=>Iff.rfl⟩
    have hiso:support H.2 ≃g F:={
      toEquiv:=Equiv.refl _
      map_rel_iff':=by
        intro i j
        change F.Adj i j↔(i≠j∧(G.2.Adj (f i) (f j)∨G.2.Adj (f j) (f i)))
        have hh:=he i j
        change F.Adj i j↔(f i≠f j∧_) at hh
        rwa [hfi.ne_iff] at hh }
    exact hNo ⟨classOf H,hsub,hfrom H hiso⟩
theorem hasOf_image (φ:SubLE ≃r SubLE) (P:D→Prop) (hP:∀ x,P (φ x)↔P x)
    (x:D):HasOf P (φ x)↔HasOf P x:=by
  constructor
  · rintro ⟨y,hy,hpy⟩
    refine ⟨φ.symm y,?_,?_⟩
    · simpa using φ.symm.map_rel_iff.mpr hy
    · exact (hP (φ.symm y)).mp (by simpa using hpy)
  · rintro ⟨y,hy,hpy⟩
    exact ⟨φ y,φ.map_rel_iff.mpr hy,(hP y).mpr hpy⟩
theorem noTemplate_image_of_pred (φ:SubLE ≃r SubLE) (n:ℕ) (F:SimpleGraph (Fin (n+1)))
    (P:D→Prop) (hP:∀ x,P (φ x)↔P x)
    (hclass:∀ H:FinDigraph,P (classOf H)→Nonempty (support H.2 ≃g F))
    (hfrom:∀ H:FinDigraph,(support H.2 ≃g F)→P (classOf H))
    (G H:FinDigraph) (hH:classOf H=φ (classOf G)):
    z1018 (support H.2) F↔z1018 (support G.2) F:=by
  rw [noTemplate_iff_notHasOf n F P hclass hfrom,noTemplate_iff_notHasOf n F P hclass hfrom,
    hH,hasOf_image φ P hP]
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphSmall
def bowtie_degrees:∀ v:Fin 5,(z1007 (mask5 591)).degree v=if v=0 then 4 else 2:=by decide +kernel
theorem bowtie_degree_code (f:PairIx 5→Fin 2) (c:Fin 5)
    (hc:degreeOn f Finset.univ c=4) (hd:∀ u,u≠c→degreeOn f Finset.univ u=2):
    z1033 f=4352:=by
  classical
  unfold z1033
  calc
    (∑ u:Fin 5,8^(degreeOn f Finset.univ u))=
        ∑ u:Fin 5,if u=c then (8:ℕ)^4 else 8^2:=by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h:u=c
      · simp only [h,hc,ite_true]
      · simp only [hd u h,h,ite_false]
    _=4352:=by
      rw [Finset.sum_ite]
      have h₁:(Finset.univ.filter (fun u:Fin 5=>u=c))={c}:=by ext u; simp
      have h₂:(Finset.univ.filter (fun u:Fin 5=>u≠c))=Finset.univ.erase c:=by ext u; simp
      rw [h₁,h₂]
      simp
end U3DigraphSmall
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment
def BowtieClass (x:D):Prop:=rank x=5∧keyFour x=16388
theorem bowtieClass_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x) (x:D):
    BowtieClass (φ x)↔BowtieClass x:=by
  unfold BowtieClass
  rw [z1011,keyFour_image φ hf x]
theorem bowtie_classifier (G:FinDigraph) (h:BowtieClass (classOf G)):
    Nonempty (support G.2 ≃g z1007 (mask5 591)):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n=4:=by have hh:=h.1; change n+1=5 at hh; omega
  subst n
  let f:=z1027 (support G)
  have hk:z1104 f=16388:=(keyFour_class (⟨4,G⟩:FinDigraph)).symm.trans h.2
  obtain ⟨c,hc,hd⟩:=(bowtie_certificate f).mp hk
  exact z1039 (support G) _ ((shape_five f).2 (bowtie_degree_code f c hc hd))
theorem bowtie_of_iso (G:FinDigraph) (e:support G.2 ≃g z1007 (mask5 591)):
    BowtieClass (classOf G):=by
  classical
  have hcard:=Fintype.card_congr e.toEquiv
  have hr:rank (classOf G)=5:=by simpa only [z1120,Fintype.card_fin] using hcard
  rcases G with ⟨n,G⟩
  have hn:n=4:=by change n+1=5 at hr; omega
  subst n
  let f:=z1027 (support G)
  let c:=e.symm (0:Fin 5)
  have hc:(support G).degree c=4:=by
    have hh:=(e.degree_eq c).symm
    simpa only [c,RelIso.apply_symm_apply,bowtie_degrees,eq_self_iff_true,ite_true] using hh
  have hd:∀ u,u≠c→(support G).degree u=2:=by
    intro u hu
    have heu:e u≠(0:Fin 5):=by
      intro h
      apply hu
      apply e.injective
      exact h.trans (e.apply_symm_apply _).symm
    have hh:=(e.degree_eq u).symm
    simpa only [bowtie_degrees,if_neg heu] using hh
  have hcf:degreeOn f Finset.univ c=4:=(degree_code (support G) c).trans hc
  have hdf:∀ u,u≠c→degreeOn f Finset.univ u=2:=
    fun u hu=>(degree_code (support G) u).trans (hd u hu)
  have hk:z1104 f=16388:=(bowtie_certificate f).mpr ⟨c,hcf,hdf⟩
  exact ⟨hr,(keyFour_class (⟨4,G⟩:FinDigraph)).trans hk⟩
theorem noBowtie_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (G H:FinDigraph) (hH:classOf H=φ (classOf G)):
    z1018 (support H.2) (z1007 (mask5 591))↔z1018 (support G.2) (z1007 (mask5 591)):=
  noTemplate_image_of_pred φ 4 _ BowtieClass (bowtieClass_image φ hf) bowtie_classifier bowtie_of_iso G H hH
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphSmall U3CliqueAttachment
section MarkedTwoExtraImage
variable {I:Type} [Fintype I] [Nonempty I]
theorem marked_image_two_extra_avoids (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2) (i:I)
    (K:FinDigraph) (hcard:K.1+1=N+4)
    (hmark:SubLE (classOn (oneChain (N+1) (color i).succ).2) (classOf K))
    (hsub:SubLE (classOf K) (φ (classOn (z1014 N color G)))):
    z1018 (support K.2) (z1007 (mask4 11))∧
      z1018 (support K.2) (z1007 (mask5 591)):=by
  classical
  obtain ⟨H,hH⟩:=z1048 (φ.symm (classOf K))
  have hHK:classOf K=φ (classOf H):=by rw [hH]; simp only [RelIso.apply_symm_apply]
  have hcardH:Fintype.card (Fin (H.1+1))=N+4:=by
    calc
      Fintype.card (Fin (H.1+1))=rank (classOf H):=Fintype.card_fin _
      _=rank (classOf K):=(congrArg rank hH).trans (z1011 φ.symm _)
      _=N+4:=hcard
  have hm:φ (classOn (oneChain (N+1) (color i).succ).2)=classOn (oneChain (N+1) (color i).succ).2:=by
    rw [z1016]
    exact oneChain_image φ hf (N+1) (color i).succ
  have hmarkH:SubLE (classOn (oneChain (N+1) (color i).succ).2) (classOn H.2):=by
    have hKH:classOf K=φ (classOn H.2):=by rw [z1016]; exact hHK
    apply φ.map_rel_iff.mp
    rw [hm,← hKH]
    exact hmark
  have hsubH:SubLE (classOn H.2) (classOn (z1014 N color G)):=by
    have hKH:classOf K=φ (classOn H.2):=by rw [z1016]; exact hHK
    apply φ.map_rel_iff.mp
    rw [← hKH]
    exact hsub
  obtain ⟨a,ha,he⟩:=(z1017 _ _).mp hmarkH
  obtain ⟨q,hq,hqe⟩:=(z1017 _ _).mp hsubH
  have hh (m:ℕ) (F:SimpleGraph (Fin m)) (hc:z1029 F):z1018 (support H.2) F:=
    marked_two_extra_avoids N color hcolor G hsize i H.2 hcardH a ha he q hq hqe F hc
  exact ⟨(noClaw_image φ hf H K hHK).mpr (hh 4 _ claw_pair_connector),
    (noBowtie_image φ hf H K hHK).mpr (hh 5 _ bowtie_pair_connector)⟩
end MarkedTwoExtraImage
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section JointMarkers
variable {I:Type} [Fintype I] [Nonempty I]
theorem marked_full_union_sub (N:ℕ) (color:I→Fin (N+1)) (G:Digraph I):
    SubLE (classOn (z1006 (N+1) (fun i=>(color i).succ)))
      (classOn (z1014 N color G)):=
  z1021 _ _ Sum.inl (fun _ _ h=>Sum.inl.inj h) (fun _ _=>Iff.rfl)
theorem marked_image_joint_markers (φ:SubLE ≃r SubLE)
    (hφ:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (H:FinDigraph) (hH:classOf H=φ (classOn (z1014 N color G))):
    ∃ f:I × Fin (N+2)→Fin (H.1+1),Function.Injective f∧
      (∀ u v,(u.1=v.1∧(u.2.val<v.2.val∨u.2=v.2∧u.2=(color u.1).succ))↔
        H.2.Adj (f u) (f v))∧
      (Finset.univ \ Finset.univ.image f).card=Fintype.card I:=by
  classical
  have hc:Function.Injective (fun i=>(color i).succ):=by
    intro i j h
    exact hcolor (Fin.succ_inj.mp h)
  have hs:=φ.map_rel_iff.mpr (marked_full_union_sub N color G)
  rw [marker_image φ hφ (N+1) (fun i=>(color i).succ) hc,← hH,← z1016 H] at hs
  obtain ⟨f,hfi,hfe⟩:=(z1017 _ _).mp hs
  refine ⟨f,hfi,hfe,?_⟩
  have hsize:H.1+1=Fintype.card I*(N+3):=by
    have hh:=(congrArg rank hH).trans (z1011 φ _)
    exact hh.trans (marked_rank N color G)
  have hs:(Finset.univ.image f).card=Fintype.card I*(N+2):=by
    rw [Finset.card_image_of_injective _ hfi]
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  have hcount:(Finset.univ \ Finset.univ.image f).card=H.1+1-Fintype.card I*(N+2):=by
    simpa only [Finset.card_univ,Fintype.card_fin,hs] using
      Finset.card_sdiff_of_subset (Finset.subset_univ (Finset.univ.image f))
  have harith:Fintype.card I*(N+3)=Fintype.card I*(N+2)+Fintype.card I:=by ring
  exact hcount.trans (by rw [hsize,harith]; omega)
end JointMarkers
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphSmall
def claw_adj_spec:∀ i j:Fin 4,(z1007 (mask4 11)).Adj i j↔
    i≠j∧(i=0∨j=0):=by decide +kernel
def bowtie_adj_spec:∀ i j:Fin 5,(z1007 (mask5 591)).Adj i j↔
    i≠j∧(i=0∨j=0∨(i=1∨i=2)∧(j=1∨j=2)∨(i=3∨i=4)∧(j=3∨j=4)):=by decide +kernel
end U3DigraphSmall
namespace U3CliqueAttachment
open U3DigraphSmall
section PairAttached
variable {V:Type} (G:SimpleGraph V)
theorem two_root_attachments (r u v z w:V)
    (hru:r≠u) (hrv:r≠v) (huv:u≠v)
    (hzr:z≠r) (hzu:z≠u) (hzv:z≠v)
    (hwr:w≠r) (hwu:w≠u) (hwv:w≠v) (hzw:z≠w)
    (eru:G.Adj r u) (erv:G.Adj r v) (euv:G.Adj u v)
    (erz:G.Adj r z) (erw:G.Adj r w)
    (nzu:¬G.Adj z u) (nzv:¬G.Adj z v) (nwu:¬G.Adj w u) (nwv:¬G.Adj w v)
    (hC:z1018 G (z1007 (mask4 11)))
    (hB:z1018 G (z1007 (mask5 591))):False:=by
  classical
  have eur:=G.adj_symm eru
  have evr:=G.adj_symm erv
  have evu:=G.adj_symm euv
  have ezr:=G.adj_symm erz
  have ewr:=G.adj_symm erw
  have nuz:¬G.Adj u z:=fun h=>nzu (G.adj_symm h)
  have nvz:¬G.Adj v z:=fun h=>nzv (G.adj_symm h)
  have nuw:¬G.Adj u w:=fun h=>nwu (G.adj_symm h)
  have nvw:¬G.Adj v w:=fun h=>nwv (G.adj_symm h)
  by_cases ezw:G.Adj z w
  · have ewz:=G.adj_symm ezw
    apply hB
    refine ⟨![r,u,v,z,w],?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j
      rw [bowtie_adj_spec]
      fin_cases i <;> fin_cases j <;> simp_all
  · have ewz:¬G.Adj w z:=fun h=>ezw (G.adj_symm h)
    apply hC
    refine ⟨![r,u,z,w],?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j
      rw [claw_adj_spec]
      fin_cases i <;> fin_cases j <;> simp_all
end PairAttached
end U3CliqueAttachment
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliqueAttachment U3DigraphSmall
section WeakAttachmentUnique
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z1081 (N:ℕ) (i:I) (z w:E):Fin (N+2) ⊕ Fin 2→(I × Fin (N+2)) ⊕ E
  | Sum.inl a=>Sum.inl (i,a)
  | Sum.inr j=>Sum.inr (if j=0 then z else w)
def z1088 (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop)
    (i:I) (z w:E):Digraph (Fin (N+2) ⊕ Fin 2):=
  ⟨fun u v=>(z1004 N color G attach).Adj (z1081 N i z w u) (z1081 N i z w v)⟩
theorem twoExtraMap_injective (N:ℕ) (i:I) (z w:E) (hzw:z≠w):
    Function.Injective (z1081 N i z w):=by
  intro a b h
  cases a with
  | inl a=>
    cases b with
    | inl b=>exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl.inj h))
    | inr b=>cases h
  | inr a=>
    cases b with
    | inl b=>cases h
    | inr b=>
      fin_cases a <;> fin_cases b <;> simp_all [z1081]
theorem weak_attachment_unique (N:ℕ) (hN:1≤N) (color:I→Fin (N+1))
    (G:Digraph E) (attach:I→E→Prop) (i:I)
    (hB:∀ z w:E,z≠w→
      z1018 (support (z1088 N color G attach i z w)) (z1007 (mask4 11))∧
      z1018 (support (z1088 N color G attach i z w)) (z1007 (mask5 591))):
    ∀ z w:E,attach i z→attach i w→z=w:=by
  classical
  intro z w hz hw
  by_contra hzw
  let K:=z1088 N color G attach i z w
  let r:Fin (N+2):=⟨0,by omega⟩
  let u:Fin (N+2):=⟨1,by omega⟩
  let v:Fin (N+2):=⟨2,by omega⟩
  have hno:=hB z w hzw
  apply two_root_attachments (support K) (Sum.inl r) (Sum.inl u) (Sum.inl v) (Sum.inr 0) (Sum.inr 1)
  · simp [r,u]
  · simp [r,v]
  · simp [u,v]
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact (by decide:(0:Fin 2)≠1) (Sum.inr.inj h)
  · simp [K,z1088,z1081,z1004,support,r,u]
  · refine ⟨by simp [r,v],Or.inl ?_⟩
    change i=i∧((0:ℕ)<2∨_)
    exact ⟨rfl,Or.inl (by decide)⟩
  · refine ⟨by simp [u,v],Or.inl ?_⟩
    change i=i∧((1:ℕ)<2∨_)
    exact ⟨rfl,Or.inl (by decide)⟩
  · simp [K,z1088,z1081,z1004,support,r,hz]
  · simp [K,z1088,z1081,z1004,support,r,hw]
  · simp [K,z1088,z1081,z1004,support,u]
  · simp [K,z1088,z1081,z1004,support,v]
  · simp [K,z1088,z1081,z1004,support,u]
  · simp [K,z1088,z1081,z1004,support,v]
  · exact hno.1
  · exact hno.2
end WeakAttachmentUnique
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section ImageWeakSetup
variable {I:Type} [Fintype I] [Nonempty I]
theorem image_weak_setup (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (hN:1≤N) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I<N+2)
    (H:FinDigraph) (hH:classOf H=φ (classOn (z1014 N color G))):
    ∃ f:I × Fin (N+2)→Fin (H.1+1),∃ hfi:Function.Injective f,
      (∀ u v,(z1006 (N+1) (fun i=>(color i).succ)).Adj u v↔H.2.Adj (f u) (f v))∧
      Fintype.card (Outside f)=Fintype.card I∧
      classOn (z1004 N color (splitExtra H.2 f) (splitAttach N H.2 f))=
        φ (classOn (z1014 N color G)):=by
  classical
  obtain ⟨f,hfi,hfe,hfc⟩:=marked_image_joint_markers φ hf N color hcolor G H hH
  have hfe':∀ u v,(z1006 (N+1) (fun i=>(color i).succ)).Adj u v↔H.2.Adj (f u) (f v):=hfe
  have hcard:Fintype.card (Outside f)=Fintype.card I:=by
    have hh:=outside_card f hfi
    have hsizeH:H.1+1=Fintype.card I*(N+3):=
      (congrArg rank hH).trans ((z1011 φ _).trans (marked_rank N color G))
    have hh':Fintype.card I*(N+2)+Fintype.card (Outside f)=Fintype.card I*(N+3):=by
      simpa only [Fintype.card_prod,Fintype.card_fin,hsizeH] using hh
    have harith:Fintype.card I*(N+3)=Fintype.card I*(N+2)+Fintype.card I:=by ring
    rw [harith] at hh'
    omega
  have hA:∀ i,AllOver (classOn (oneChain (N+1) (color i).succ).2) 1
      (z1099 (N+1) (color i).succ (G.Adj i i)) (classOn H.2):=by
    intro i
    have hCH:classOn H.2=φ (classOn (z1014 N color G)):=(z1016 H).trans hH
    exact (congrArg (fun x=>AllOver (classOn (oneChain (N+1) (color i).succ).2) 1
      (z1099 (N+1) (color i).succ (G.Adj i i)) x) hCH).mpr
        (marked_allOne_image φ hf N hN color hcolor G hsize i)
  exact ⟨f,hfi,hfe',hcard,(weak_split_class N hN color (fun i=>G.Adj i i) H.2 f hfi hfe' hA).trans
    ((z1016 H).trans hH)⟩
end ImageWeakSetup
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3CliqueAttachment U3DigraphSmall
section WeakImageLabels
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
theorem weak_image_attachment_unique (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (hN:1≤N) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I<N+2)
    (F:Digraph E) (attach:I→E→Prop)
    (hclass:classOn (z1004 N color F attach)=φ (classOn (z1014 N color G))):
    ∀ i z w,attach i z→attach i w→z=w:=by
  classical
  intro i
  apply weak_attachment_unique N hN color F attach i
  intro z w hzw
  let K:=z1088 N color F attach i z w
  let R:=packaged K
  have hrank:R.1+1=N+4:=by
    change rank (classOn K)=N+4
    simp only [z1028,Fintype.card_sum,Fintype.card_fin]
  have hmark:SubLE (classOn (oneChain (N+1) (color i).succ).2) (classOf R):=by
    apply z1021 _ K Sum.inl (fun _ _ h=>Sum.inl.inj h)
    intro a b
    change (a.val<b.val∨a=b∧a=(color i).succ)↔
      i=i∧(a.val<b.val∨a=b∧a=(color i).succ)
    simp only [true_and]
  have hsub:SubLE (classOf R) (φ (classOn (z1014 N color G))):=by
    have hh:SubLE (classOf R) (classOn (z1004 N color F attach)):=
      z1021 K _ (z1081 N i z w) (twoExtraMap_injective N i z w hzw) (fun _ _=>Iff.rfl)
    exact (congrArg (SubLE (classOf R)) hclass).mp hh
  have hNo:=marked_image_two_extra_avoids φ hf N color hcolor G hsize i R hrank hmark hsub
  let e:support R.2 ≃g support K:=supportIso R.2 K (z1010 (Fin (N+2) ⊕ Fin 2)).symm (fun _ _=>Iff.rfl)
  exact ⟨(noTemplate_iso _ _ _ e).mp hNo.1,(noTemplate_iso _ _ _ e).mp hNo.2⟩
theorem weak_image_labels (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (hN:1≤N) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I<N+2)
    (F:Digraph E) (attach:I→E→Prop) (hcard:Fintype.card E=Fintype.card I)
    (hclass:classOn (z1004 N color F attach)=φ (classOn (z1014 N color G))):
    ∃ label:I→E,(∀ i e,attach i e↔e=label i)∧∀ i,F.Adj (label i) (label i)↔G.Adj i i:=by
  classical
  have hlarge:Fintype.card I+Fintype.card E<N+2:=by rw [hcard]; omega
  have hex:∀ i,∃ e:E,attach i e∧(F.Adj e e↔G.Adj i i):=by
    intro i
    have hh:=φ.map_rel_iff.mpr (marked_leaf_sub N color G i)
    rw [leaf_image φ hf (N+1) (by omega) (color i).succ (G.Adj i i)] at hh
    have hsub:SubLE (classOn (leafGraph (N+1) (color i).succ (G.Adj i i)))
        (classOn (z1004 N color F attach)):=
      (congrArg (SubLE (classOn (leafGraph (N+1) (color i).succ (G.Adj i i)))) hclass).mpr hh
    exact weak_leaf_sub_label N color hcolor F attach hlarge i (G.Adj i i) hsub
  choose label hlabel hloop using hex
  have huni:=weak_image_attachment_unique φ hf N hN color hcolor G hsize F attach hclass
  refine ⟨label,?_,hloop⟩
  intro i e
  constructor
  · intro he
    exact huni i e (label i) he (hlabel i)
  · intro he
    simpa only [he] using hlabel i
end WeakImageLabels
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section PairPick
variable {A:Type}
def pairPick (i j:A) (p:Fin 2):A:=if p=0 then i else j
theorem z1059 (i j:A) (hij:i≠j):Function.Injective (pairPick i j):=by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all [pairPick]
end PairPick
section PairAnchorRange
variable {I E V:Type} [Fintype I] [Nonempty I] [Fintype E] [Fintype V] [Nonempty V]
def z1047 (N:ℕ) (color:I→Fin (N+1)) (i j:I):Digraph (Fin 2 × Fin (N+2)):=
  z1006 (N+1) (fun p=>(color (pairPick i j p)).succ)
def pairedMap (N:ℕ) (i j:I) (x y:E):(Fin 2 × Fin (N+2)) ⊕ Fin 2→(I × Fin (N+2)) ⊕ E
  | Sum.inl (p,a)=>Sum.inl (pairPick i j p,a)
  | Sum.inr p=>Sum.inr (pairPick x y p)
theorem z1093 (N:ℕ) (i j:I) (hij:i≠j) (x y:E) (hxy:x≠y):
    Function.Injective (pairedMap N i j x y):=by
  intro a b h
  cases a with
  | inl a=>
    rcases a with ⟨p,a⟩
    cases b with
    | inl b=>
      rcases b with ⟨q,b⟩
      have hh:=Sum.inl.inj h
      have hpq:p=q:=z1059 i j hij (congrArg (fun t:I × Fin (N+2)=>t.1) hh)
      have hab:a=b:=congrArg (fun t:I × Fin (N+2)=>t.2) hh
      exact congrArg Sum.inl (Prod.ext hpq hab)
    | inr q=>cases h
  | inr p=>
    cases b with
    | inl b=>cases h
    | inr q=>exact congrArg Sum.inr (z1059 x y hxy (Sum.inr.inj h))
theorem pair_marker_embedding_fixed (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (i j:I) (f:Fin 2 × Fin (N+2)→(I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (he:∀ u v,(z1047 N color i j).Adj u v↔(z1004 N color G attach).Adj (f u) (f v)):
    ∀ p a,f (p,a)=Sum.inl (pairPick i j p,a):=by
  intro p a
  exact z1085 N color hcolor G attach hsize (pairPick i j p)
    (fun b=>f (p,b)) (fun _ _ h=>congrArg Prod.snd (hf h))
    (fun b c=>by simpa only [z1047,z1006,true_and] using he (p,b) (p,c)) a
theorem pair_marker_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color) (i j:I) (hij:i≠j):
    φ (classOn (z1047 N color i j))=classOn (z1047 N color i j):=by
  apply marker_image φ hf (N+1) (fun p=>(color (pairPick i j p)).succ)
  intro p q h
  exact z1059 i j hij (hcolor (Fin.succ_inj.mp h))
theorem anchor_range_cover (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i j:I) (bi bj:Prop) (K:Digraph V)
    (q:V→(I × Fin (N+2)) ⊕ E) (hq:Function.Injective q)
    (hqe:∀ u v,K.Adj u v↔(z1004 N color G attach).Adj (q u) (q v))
    (hM:SubLE (classOn (z1047 N color i j)) (classOn K))
    (hL:SubLE (classOn (leafGraph (N+1) (color i).succ bi)) (classOn K))
    (hR:SubLE (classOn (leafGraph (N+1) (color j).succ bj)) (classOn K)):
    ∀ p:(Fin 2 × Fin (N+2)) ⊕ Fin 2,∃ v:V,
      q v=pairedMap N i j (label i) (label j) p:=by
  obtain ⟨m,hmi,hme⟩:=(z1017 _ _).mp hM
  have hm:=pair_marker_embedding_fixed N color hcolor G attach hsize i j (q ∘ m) (hq.comp hmi)
    (fun u v=>(hme u v).trans (hqe (m u) (m v)))
  obtain ⟨l,hli,hle⟩:=(z1017 _ _).mp hL
  obtain ⟨r,hri,hre⟩:=(z1017 _ _).mp hR
  have hl:=z1075 N color hcolor G attach hsize label hlabel i bi
    (q ∘ l) (hq.comp hli) (fun u v=>(hle u v).trans (hqe (l u) (l v)))
  have hr:=z1075 N color hcolor G attach hsize label hlabel j bj
    (q ∘ r) (hq.comp hri) (fun u v=>(hre u v).trans (hqe (r u) (r v)))
  intro p
  cases p with
  | inl p=>exact ⟨m p,hm p.1 p.2⟩
  | inr p=>
    fin_cases p
    · exact ⟨l none,hl.1⟩
    · exact ⟨r none,hr.1⟩
end PairAnchorRange
section RangeCover
variable {A V W:Type} [Fintype A] [Fintype V]
theorem range_cover_card (q:V→W) (r:A→W) (hr:Function.Injective r)
    (hc:∀ a,∃ v,q v=r a):Fintype.card A≤Fintype.card V:=by
  classical
  choose f hf using hc
  have hfi:Function.Injective f:=by
    intro a b h
    exact hr ((hf a).symm.trans ((congrArg q h).trans (hf b)))
  exact Fintype.card_le_of_injective f hfi
theorem range_cover_saturated (q:V→W) (r:A→W) (hr:Function.Injective r)
    (hc:∀ a,∃ v,q v=r a) (hcard:Fintype.card V=Fintype.card A):
    ∀ v,∃ a,q v=r a:=by
  classical
  choose f hf using hc
  have hfi:Function.Injective f:=by
    intro a b h
    exact hr ((hf a).symm.trans ((congrArg q h).trans (hf b)))
  have hs:=((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,hcard.symm⟩).2
  intro v
  obtain ⟨a,ha⟩:=hs v
  exact ⟨a,by rw [← ha]; exact hf a⟩
end RangeCover
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section SharedLabel
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
theorem no_sharedLabelAt (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i j:I) (hij:i≠j) (hlabels:label i≠label j) (bi bj:Prop):
    ¬z1079 (classOn (z1047 N color i j))
      (classOn (leafGraph (N+1) (color i).succ bi)) (classOn (leafGraph (N+1) (color j).succ bj))
      (classOn (z1004 N color G attach)):=by
  rintro ⟨y,hy,_,hyX⟩
  obtain ⟨K,hK⟩:=z1019 y
  have hcy:classOn K.2=y:=(z1016 K).trans hK
  have hsub:SubLE (classOn K.2) (classOn (z1004 N color G attach)):=by rwa [hcy]
  obtain ⟨q,hq,hqe⟩:=(z1017 _ _).mp hsub
  have hM:SubLE (classOn (z1047 N color i j)) (classOn K.2):=by rw [hcy]; exact hy.1.2
  have hL:SubLE (classOn (leafGraph (N+1) (color i).succ bi)) (classOn K.2):=by rw [hcy]; exact hy.2.1
  have hR:SubLE (classOn (leafGraph (N+1) (color j).succ bj)) (classOn K.2):=by rw [hcy]; exact hy.2.2
  have hcov:=anchor_range_cover N color hcolor G attach hsize label hlabel i j bi bj K.2 q hq hqe hM hL hR
  have hbound:=range_cover_card q (pairedMap N i j (label i) (label j))
    (z1093 N i j hij (label i) (label j) hlabels) hcov
  have hbound':2*(N+2)+2≤Fintype.card (Fin (K.1+1)):=by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hbound
  have hmarkerRank:rank (classOn (z1047 N color i j))=2*(N+2):=by
    simp only [z1028,Fintype.card_prod,Fintype.card_fin]
  have hrank:Fintype.card (Fin (K.1+1))=2*(N+2)+1:=by
    calc
      Fintype.card (Fin (K.1+1))=rank (classOn K.2):=(z1028 _).symm
      _=rank y:=congrArg rank hcy
      _=rank (classOn (z1047 N color i j))+1:=hy.1.1
      _=2*(N+2)+1:=by rw [hmarkerRank]
  omega
def sharedMap (N:ℕ) (i j:I) (x:E):Option (Fin 2 × Fin (N+2))→(I × Fin (N+2)) ⊕ E
  | none=>Sum.inr x
  | some (p,a)=>Sum.inl (pairPick i j p,a)
def sharedGraph (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop)
    (i j:I) (x:E):Digraph (Option (Fin 2 × Fin (N+2))):=
  ⟨fun u v=>(z1004 N color G attach).Adj (sharedMap N i j x u) (sharedMap N i j x v)⟩
theorem sharedMap_injective (N:ℕ) (i j:I) (hij:i≠j) (x:E):
    Function.Injective (sharedMap N i j x):=by
  intro u v h
  cases u with
  | none=>cases v <;> simp_all [sharedMap]
  | some u=>
    rcases u with ⟨p,a⟩
    cases v with
    | none=>cases h
    | some v=>
      rcases v with ⟨q,b⟩
      have hh:=Sum.inl.inj h
      have hpq:p=q:=z1059 i j hij (congrArg (fun t:I × Fin (N+2)=>t.1) hh)
      have hab:a=b:=congrArg (fun t:I × Fin (N+2)=>t.2) hh
      exact congrArg some (Prod.ext hpq hab)
theorem shared_marker_sub (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop)
    (i j:I) (hij:i≠j) (x:E):
    SubLE (classOn (z1047 N color i j)) (classOn (sharedGraph N color G attach i j x)):=by
  apply z1021 _ _ some (Option.some_injective _)
  rintro ⟨p,a⟩ ⟨q,b⟩
  change (p=q∧_)↔(pairPick i j p=pairPick i j q∧_)
  rw [(z1059 i j hij).eq_iff]
theorem shared_leaf_sub (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop)
    (i j:I) (x:E) (p:Fin 2) (bit:Prop) (hA:attach (pairPick i j p) x) (hbit:G.Adj x x↔bit):
    SubLE (classOn (leafGraph (N+1) (color (pairPick i j p)).succ bit))
      (classOn (sharedGraph N color G attach i j x)):=by
  let f:Option (Fin (N+2))→Option (Fin 2 × Fin (N+2)):=Option.map (fun a=>(p,a))
  apply z1021 _ _ f
  · intro u v h
    cases u with
    | none=>cases v <;> simp_all [f]
    | some u=>
      cases v with
      | none=>cases h
      | some v=>exact congrArg some (congrArg Prod.snd (Option.some.inj h))
  · intro u v
    cases u with
    | none=>
      cases v with
      | none=>exact hbit.symm
      | some v=>rfl
    | some u=>
      cases v with
      | none=>simpa only [f,Option.map_some,Option.map_none,sharedGraph,sharedMap,leafGraph,z1004,hA,true_and]
      | some v=>simp only [f,Option.map_some,Option.map_none,sharedGraph,sharedMap,leafGraph,z1004,true_and]
theorem sharedLabelAt_of_collision (N:ℕ) (color:I→Fin (N+1))
    (G:Digraph E) (attach:I→E→Prop) (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i j:I) (hij:i≠j) (hc:label i=label j) (bi bj:Prop)
    (hbi:G.Adj (label i) (label i)↔bi) (hbj:G.Adj (label j) (label j)↔bj):
    z1079 (classOn (z1047 N color i j))
      (classOn (leafGraph (N+1) (color i).succ bi)) (classOn (leafGraph (N+1) (color j).succ bj))
      (classOn (z1004 N color G attach)):=by
  let K:=sharedGraph N color G attach i j (label i)
  have hsub:SubLE (classOn K) (classOn (z1004 N color G attach)):=
    z1021 K _ (sharedMap N i j (label i)) (sharedMap_injective N i j hij (label i)) (fun _ _=>Iff.rfl)
  refine ⟨classOn K,⟨⟨?_,shared_marker_sub N color G attach i j hij (label i)⟩,?_,?_⟩,trivial,hsub⟩
  · simp only [z1028,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  · have hh:=shared_leaf_sub N color G attach i j (label i) 0 bi ((hlabel i (label i)).mpr rfl) hbi
    simpa only [pairPick,ite_true] using hh
  · have hj:G.Adj (label i) (label i)↔bj:=by rw [hc]; exact hbj
    have ha:attach j (label i):=(hlabel j (label i)).mpr hc
    have hh:=shared_leaf_sub N color G attach i j (label i) 1 bj ha hj
    simpa [pairPick] using hh
end SharedLabel
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section ImageLabelsInjective
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
theorem marked_no_sharedLabelAt (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I<N+2) (i j:I) (hij:i≠j) (bi bj:Prop):
    ¬z1079 (classOn (z1047 N color i j))
      (classOn (leafGraph (N+1) (color i).succ bi)) (classOn (leafGraph (N+1) (color j).succ bj))
      (classOn (z1014 N color G)):=by
  have hgraph:z1014 N color G=z1004 N color G (fun i e=>i=e):=by
    ext u v
    cases u <;> cases v <;> rfl
  rw [hgraph]
  exact no_sharedLabelAt N color hcolor G (fun i e=>i=e) (by omega) id
    (fun _ _=>⟨Eq.symm,Eq.symm⟩) i j hij hij bi bj
theorem z1108 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I<N+2)
    (F:Digraph E) (attach:I→E→Prop) (label:I→E)
    (hlabel:∀ i e,attach i e↔e=label i) (hloop:∀ i,F.Adj (label i) (label i)↔G.Adj i i)
    (hclass:classOn (z1004 N color F attach)=φ (classOn (z1014 N color G))):
    Function.Injective label:=by
  intro i j hc
  by_contra hij
  let M:=classOn (z1047 N color i j)
  let Li:=classOn (leafGraph (N+1) (color i).succ (G.Adj i i))
  let Lj:=classOn (leafGraph (N+1) (color j).succ (G.Adj j j))
  have hPos:z1079 M Li Lj (classOn (z1004 N color F attach)):=
    sharedLabelAt_of_collision N color F attach label hlabel i j hij hc (G.Adj i i) (G.Adj j j) (hloop i) (hloop j)
  have hImage:z1079 M Li Lj (φ (classOn (z1014 N color G))):=
    (congrArg (z1079 M Li Lj) hclass).mp hPos
  have hm:φ M=M:=pair_marker_image φ hf N color hcolor i j hij
  have hi:φ Li=Li:=leaf_image φ hf (N+1) (by omega) (color i).succ (G.Adj i i)
  have hj:φ Lj=Lj:=leaf_image φ hf (N+1) (by omega) (color j).succ (G.Adj j j)
  have hOrig:=(sharedLabelAt_image φ M Li Lj hm hi hj (classOn (z1014 N color G))).mp hImage
  exact marked_no_sharedLabelAt N color hcolor G hsize i j hij (G.Adj i i) (G.Adj j j) hOrig
end ImageLabelsInjective
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section PairedGraph
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z1052 (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop)
    (i j:I) (x y:E):Digraph ((Fin 2 × Fin (N+2)) ⊕ Fin 2):=
  ⟨fun u v=>(z1004 N color G attach).Adj (pairedMap N i j x y u) (pairedMap N i j x y v)⟩
theorem paired_marker_sub (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop)
    (i j:I) (hij:i≠j) (x y:E):
    SubLE (classOn (z1047 N color i j)) (classOn (z1052 N color G attach i j x y)):=by
  apply z1021 _ _ Sum.inl (fun _ _ h=>Sum.inl.inj h)
  rintro ⟨p,a⟩ ⟨q,b⟩
  change (p=q∧_)↔(pairPick i j p=pairPick i j q∧_)
  rw [(z1059 i j hij).eq_iff]
theorem paired_leaf_sub (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop)
    (i j:I) (x y:E) (p:Fin 2) (bit:Prop)
    (hA:attach (pairPick i j p) (pairPick x y p)) (hbit:G.Adj (pairPick x y p) (pairPick x y p)↔bit):
    SubLE (classOn (leafGraph (N+1) (color (pairPick i j p)).succ bit))
      (classOn (z1052 N color G attach i j x y)):=by
  let f:Option (Fin (N+2))→(Fin 2 × Fin (N+2)) ⊕ Fin 2:=
    fun u=>match u with | none=>Sum.inr p | some a=>Sum.inl (p,a)
  apply z1021 _ _ f
  · intro u v h
    cases u with
    | none=>cases v <;> simp_all [f]
    | some u=>
      cases v with
      | none=>cases h
      | some v=>exact congrArg some (congrArg Prod.snd (Sum.inl.inj h))
  · intro u v
    cases u with
    | none=>cases v with
      | none=>exact hbit.symm
      | some v=>rfl
    | some u=>cases v with
      | none=>simp only [f,z1052,pairedMap,leafGraph,z1004,hA,true_and]
      | some v=>simp only [f,z1052,pairedMap,leafGraph,z1004,true_and]
def z1122 (N:ℕ):Option (Option (Fin (N+2)))→(Fin 2 × Fin (N+2)) ⊕ Fin 2
  | none=>Sum.inr 1
  | some none=>Sum.inr 0
  | some (some a)=>Sum.inl (0,a)
theorem pairTailMap_injective (N:ℕ):Function.Injective (z1122 N):=by
  intro u v h
  cases u with
  | none=>
    cases v with
    | none=>rfl
    | some v=>cases v with
      | none=>exact ((by decide:(1:Fin 2)≠0) (Sum.inr.inj h)).elim
      | some v=>cases h
  | some u=>cases u with
    | none=>cases v with
      | none=>exact ((by decide:(0:Fin 2)≠1) (Sum.inr.inj h)).elim
      | some v=>cases v with
        | none=>rfl
        | some v=>cases h
    | some u=>cases v with
      | none=>cases h
      | some v=>cases v with
        | none=>cases h
        | some v=>exact congrArg some (congrArg some (congrArg Prod.snd (Sum.inl.inj h)))
theorem paired_male_sub (N:ℕ) (color:I→Fin (N+1))
    (G:Digraph E) (attach:I→E→Prop) (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i j:I) (hlabels:label i≠label j) (bi bj:Prop)
    (hbi:G.Adj (label i) (label i)↔bi) (hbj:G.Adj (label j) (label j)↔bj)
    (harc:G.Adj (label i) (label j)) (hback:¬G.Adj (label j) (label i)):
    SubLE (classOn (maleGraph (N+1) (color i).succ bi bj))
      (classOn (z1052 N color G attach i j (label i) (label j))):=by
  apply z1021 _ _ (z1122 N) (pairTailMap_injective N)
  intro u v
  have hji:label j≠label i:=Ne.symm hlabels
  cases u with
  | none=>cases v with
    | none=>simpa [maleGraph,z1026,z1052,pairedMap,z1122,pairPick,z1004] using hbj.symm
    | some v=>cases v <;> simp [maleGraph,z1026,leafGraph,z1052,pairedMap,z1122,pairPick,z1004,hlabel,hlabels,hji,hback]
  | some u=>cases u with
    | none=>cases v with
      | none=>simp [maleGraph,z1026,z1052,pairedMap,z1122,pairPick,z1004,harc]
      | some v=>cases v with
        | none=>simpa [maleGraph,z1026,leafGraph,z1052,pairedMap,z1122,pairPick,z1004] using hbi.symm
        | some v=>simp [maleGraph,z1026,leafGraph,z1052,pairedMap,z1122,pairPick,z1004]
    | some u=>cases v with
      | none=>simp [maleGraph,z1026,leafGraph,z1052,pairedMap,z1122,pairPick,z1004,hlabel,hlabels,hji]
      | some v=>cases v <;> simp [maleGraph,z1026,leafGraph,z1052,pairedMap,z1122,pairPick,z1004,hlabel]
end PairedGraph
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section OneWayReadout
variable {I E V:Type} [Fintype I] [Nonempty I] [Fintype E] [Fintype V] [Nonempty V]
theorem z1105 (N:ℕ) (i j:I) (x y e:E)
    (p:(Fin 2 × Fin (N+2)) ⊕ Fin 2) (h:pairedMap N i j x y p=Sum.inr e):e=x∨e=y:=by
  cases p with
  | inl p=>cases h
  | inr p=>
    fin_cases p
    · exact Or.inl (Sum.inr.inj h).symm
    · exact Or.inr (Sum.inr.inj h).symm
theorem anchor_range_saturated (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i j:I) (hij:i≠j) (hlabels:label i≠label j) (bi bj:Prop)
    (K:Digraph V) (q:V→(I × Fin (N+2)) ⊕ E) (hq:Function.Injective q)
    (hqe:∀ u v,K.Adj u v↔(z1004 N color G attach).Adj (q u) (q v))
    (ha:AnchorBody (classOn (z1047 N color i j)) (classOn (leafGraph (N+1) (color i).succ bi))
      (classOn (leafGraph (N+1) (color j).succ bj)) 2 (classOn K)):
    ∀ v,∃ p,q v=pairedMap N i j (label i) (label j) p:=by
  apply range_cover_saturated q _ (z1093 N i j hij (label i) (label j) hlabels)
  · exact anchor_range_cover N color hcolor G attach hsize label hlabel i j bi bj K q hq hqe ha.1.2 ha.2.1 ha.2.2
  · calc
      Fintype.card V=rank (classOn K):=(z1028 _).symm
      _=rank (classOn (z1047 N color i j))+2:=ha.1.1
      _=Fintype.card ((Fin 2 × Fin (N+2)) ⊕ Fin 2):=by
        simp only [z1028,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
end OneWayReadout
section OneWayEquivalence
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
theorem oneWayAt_iff (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i j:I) (hij:i≠j) (hlabels:label i≠label j) (bi bj:Prop)
    (hbi:G.Adj (label i) (label i)↔bi) (hbj:G.Adj (label j) (label j)↔bj):
    OneWayAt (classOn (z1047 N color i j))
      (classOn (leafGraph (N+1) (color i).succ bi)) (classOn (leafGraph (N+1) (color j).succ bj))
      (classOn (maleGraph (N+1) (color i).succ bi bj)) (classOn (z1004 N color G attach))↔
        G.Adj (label i) (label j)∧¬G.Adj (label j) (label i):=by
  classical
  constructor
  · rintro ⟨y,hy,htail,hyX⟩
    obtain ⟨K,hK⟩:=z1019 y
    have hcy:classOn K.2=y:=(z1016 K).trans hK
    have hsub:SubLE (classOn K.2) (classOn (z1004 N color G attach)):=by rwa [hcy]
    obtain ⟨q,hq,hqe⟩:=(z1017 _ _).mp hsub
    have ha:AnchorBody (classOn (z1047 N color i j)) (classOn (leafGraph (N+1) (color i).succ bi))
        (classOn (leafGraph (N+1) (color j).succ bj)) 2 (classOn K.2):=
      (congrArg (AnchorBody _ _ _ 2) hcy).mpr hy
    have hrange:=anchor_range_saturated N color hcolor G attach hsize label hlabel i j hij hlabels bi bj K.2 q hq hqe ha
    have htail':SubLE (classOn (maleGraph (N+1) (color i).succ bi bj)) (classOn K.2):=by rwa [hcy]
    obtain ⟨t,hti,hte⟩:=(z1017 _ _).mp htail'
    obtain ⟨e,he,hne,hfwd,hback,hbit,hfirst,hmarker⟩:=weak_male_embedding N color hcolor G attach hsize label hlabel i bi bj
      (q ∘ t) (hq.comp hti) (fun u v=>(hte u v).trans (hqe (t u) (t v)))
    obtain ⟨p,hp⟩:=hrange (t none)
    rcases z1105 N i j (label i) (label j) e p (hp.symm.trans he) with hei | hej
    · exact (hne hei).elim
    · simpa only [hej] using And.intro hfwd hback
  · rintro ⟨harc,hback⟩
    let K:=z1052 N color G attach i j (label i) (label j)
    have hsub:SubLE (classOn K) (classOn (z1004 N color G attach)):=
      z1021 K _ (pairedMap N i j (label i) (label j)) (z1093 N i j hij (label i) (label j) hlabels) (fun _ _=>Iff.rfl)
    refine ⟨classOn K,⟨⟨?_,paired_marker_sub N color G attach i j hij (label i) (label j)⟩,?_,?_⟩,
      paired_male_sub N color G attach label hlabel i j hlabels bi bj hbi hbj harc hback,hsub⟩
    · simp only [z1028,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    · have hh:=paired_leaf_sub N color G attach i j (label i) (label j) 0 bi ((hlabel i (label i)).mpr rfl) hbi
      simpa only [pairPick,ite_true] using hh
    · have hh:=paired_leaf_sub N color G attach i j (label i) (label j) 1 bj ((hlabel j (label j)).mpr rfl) hbj
      simpa [pairPick] using hh
end OneWayEquivalence
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section BidiReadout
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
theorem weak_reciprocal_extra (N:ℕ) (color:I→Fin (N+1)) (G:Digraph E) (attach:I→E→Prop)
    (u v:(I × Fin (N+2)) ⊕ E) (hne:u≠v)
    (huv:(z1004 N color G attach).Adj u v) (hvu:(z1004 N color G attach).Adj v u):
    ∃ e e':E,u=Sum.inr e∧v=Sum.inr e'∧e≠e'∧G.Adj e e'∧G.Adj e' e:=by
  cases u with
  | inl u=>
    rcases u with ⟨i,a⟩
    cases v with
    | inr e=>exact hvu.elim
    | inl v=>
      rcases v with ⟨j,b⟩
      have hij:i=j:=huv.1
      subst j
      have hab:a≠b:=fun h=>hne (congrArg Sum.inl (Prod.ext rfl h))
      have ha:a.val<b.val:=huv.2.resolve_right (fun h=>hab h.1)
      have hb:b.val<a.val:=hvu.2.resolve_right (fun h=>hab h.1.symm)
      omega
  | inr e=>
    cases v with
    | inl v=>exact huv.elim
    | inr e'=>exact ⟨e,e',rfl,rfl,(fun h=>hne (congrArg Sum.inr h)),huv,hvu⟩
theorem bidiAt_iff (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<N+2)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (i j:I) (hij:i≠j) (hlabels:label i≠label j) (bi bj:Prop)
    (hbi:G.Adj (label i) (label i)↔bi) (hbj:G.Adj (label j) (label j)↔bj):
    BidiAt (classOn (z1047 N color i j))
      (classOn (leafGraph (N+1) (color i).succ bi)) (classOn (leafGraph (N+1) (color j).succ bj))
      (classOn (z1004 N color G attach))↔
        G.Adj (label i) (label j)∧G.Adj (label j) (label i):=by
  classical
  constructor
  · rintro ⟨y,hy,hnr,hyX⟩
    obtain ⟨K,hK⟩:=z1019 y
    have hcy:classOn K.2=y:=(z1016 K).trans hK
    have hsub:SubLE (classOn K.2) (classOn (z1004 N color G attach)):=by rwa [hcy]
    obtain ⟨q,hq,hqe⟩:=(z1017 _ _).mp hsub
    have ha:AnchorBody (classOn (z1047 N color i j)) (classOn (leafGraph (N+1) (color i).succ bi))
        (classOn (leafGraph (N+1) (color j).succ bj)) 2 (classOn K.2):=
      (congrArg (AnchorBody _ _ _ 2) hcy).mpr hy
    have hrange:=anchor_range_saturated N color hcolor G attach hsize label hlabel i j hij hlabels bi bj K.2 q hq hqe ha
    have hnr':¬NoRecip K.2:=by
      intro h
      exact hnr ((congrArg noRecipD hcy).mp ((z1124 K.2).mpr h))
    have hex:∃ u v,u≠v∧K.2.Adj u v∧K.2.Adj v u:=by
      by_contra hn
      apply hnr'
      intro u v huv he
      exact hn ⟨u,v,huv,he⟩
    obtain ⟨u,v,huv,hfor,hback⟩:=hex
    obtain ⟨e,e',hue,hve',hee',hArc,hRev⟩:=weak_reciprocal_extra N color G attach (q u) (q v) (hq.ne huv)
      ((hqe u v).mp hfor) ((hqe v u).mp hback)
    obtain ⟨p,hp⟩:=hrange u
    obtain ⟨p',hp'⟩:=hrange v
    have he:=z1105 N i j (label i) (label j) e p (hp.symm.trans hue)
    have he':=z1105 N i j (label i) (label j) e' p' (hp'.symm.trans hve')
    rcases he with he | he <;> rcases he' with he' | he'
    · exact (hee' (he.trans he'.symm)).elim
    · simpa only [he,he'] using And.intro hArc hRev
    · simpa only [he,he'] using And.intro hRev hArc
    · exact (hee' (he.trans he'.symm)).elim
  · rintro ⟨harc,hback⟩
    let K:=z1052 N color G attach i j (label i) (label j)
    have hsub:SubLE (classOn K) (classOn (z1004 N color G attach)):=
      z1021 K _ (pairedMap N i j (label i) (label j)) (z1093 N i j hij (label i) (label j) hlabels) (fun _ _=>Iff.rfl)
    have hNo:¬noRecipD (classOn K):=by
      intro h
      have hh:=(z1124 K).mp h
      apply hh (Sum.inr 0) (Sum.inr 1)
      · intro he
        exact (by decide:(0:Fin 2)≠1) (Sum.inr.inj he)
      · constructor
        · simpa only [K,z1052,pairedMap,pairPick,ite_true,if_neg (by decide:(1:Fin 2)≠0),z1004] using harc
        · simpa only [K,z1052,pairedMap,pairPick,ite_true,if_neg (by decide:(1:Fin 2)≠0),z1004] using hback
    refine ⟨classOn K,⟨⟨?_,paired_marker_sub N color G attach i j hij (label i) (label j)⟩,?_,?_⟩,hNo,hsub⟩
    · simp only [z1028,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    · have hh:=paired_leaf_sub N color G attach i j (label i) (label j) 0 bi ((hlabel i (label i)).mpr rfl) hbi
      simpa only [pairPick,ite_true] using hh
    · have hh:=paired_leaf_sub N color G attach i j (label i) (label j) 1 bj ((hlabel j (label j)).mpr rfl) hbj
      simpa [pairPick] using hh
end BidiReadout
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section WeakImageArcs
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
theorem marked_as_weak (N:ℕ) (color:I→Fin (N+1)) (G:Digraph I):
    z1014 N color G=z1004 N color G (fun i e=>i=e):=by
  ext u v
  cases u <;> cases v <;> rfl
theorem weak_image_arcs (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (hN:1≤N) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I<N+2)
    (F:Digraph E) (attach:I→E→Prop) (hlarge:Fintype.card I+Fintype.card E<N+2)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (hloop:∀ i,F.Adj (label i) (label i)↔G.Adj i i)
    (hclass:classOn (z1004 N color F attach)=φ (classOn (z1014 N color G))):
    ∀ i j,F.Adj (label i) (label j)↔G.Adj i j:=by
  have hInjective:=z1108 φ hf N color hcolor G hsize F attach label hlabel hloop hclass
  intro i j
  by_cases hij:i=j
  · subst j
    exact hloop i
  · let M:=classOn (z1047 N color i j)
    let Li:=classOn (leafGraph (N+1) (color i).succ (G.Adj i i))
    let Lj:=classOn (leafGraph (N+1) (color j).succ (G.Adj j j))
    let Ti:=classOn (maleGraph (N+1) (color i).succ (G.Adj i i) (G.Adj j j))
    have hm:φ M=M:=pair_marker_image φ hf N color hcolor i j hij
    have hi:φ Li=Li:=leaf_image φ hf (N+1) (by omega) (color i).succ (G.Adj i i)
    have hj:φ Lj=Lj:=leaf_image φ hf (N+1) (by omega) (color j).succ (G.Adj j j)
    have ht:φ Ti=Ti:=male_image φ hf (N+1) (by omega) (color i).succ (G.Adj i i) (G.Adj j j)
    have hFO:=oneWayAt_iff N color hcolor F attach hlarge label hlabel i j hij (hInjective.ne hij)
      (G.Adj i i) (G.Adj j j) (hloop i) (hloop j)
    rw [hclass] at hFO
    have hFB:=bidiAt_iff N color hcolor F attach hlarge label hlabel i j hij (hInjective.ne hij)
      (G.Adj i i) (G.Adj j j) (hloop i) (hloop j)
    rw [hclass] at hFB
    have hGO:OneWayAt M Li Lj Ti (classOn (z1014 N color G))↔G.Adj i j∧¬G.Adj j i:=by
      rw [marked_as_weak]
      exact oneWayAt_iff N color hcolor G (fun i e=>i=e) (by omega) id
        (fun _ _=>⟨Eq.symm,Eq.symm⟩) i j hij hij (G.Adj i i) (G.Adj j j) Iff.rfl Iff.rfl
    have hGB:BidiAt M Li Lj (classOn (z1014 N color G))↔G.Adj i j∧G.Adj j i:=by
      rw [marked_as_weak]
      exact bidiAt_iff N color hcolor G (fun i e=>i=e) (by omega) id
        (fun _ _=>⟨Eq.symm,Eq.symm⟩) i j hij hij (G.Adj i i) (G.Adj j j) Iff.rfl Iff.rfl
    have hO:(F.Adj (label i) (label j)∧¬F.Adj (label j) (label i))↔(G.Adj i j∧¬G.Adj j i):=
      hFO.symm.trans ((oneWayAt_image φ M Li Lj Ti hm hi hj ht _).trans hGO)
    have hB:(F.Adj (label i) (label j)∧F.Adj (label j) (label i))↔(G.Adj i j∧G.Adj j i):=
      hFB.symm.trans ((bidiAt_image φ hf M Li Lj hm hi hj _).trans hGB)
    constructor
    · intro h
      by_cases hb:F.Adj (label j) (label i)
      · exact ((hB.mp ⟨h,hb⟩)).1
      · exact ((hO.mp ⟨h,hb⟩)).1
    · intro h
      by_cases hb:G.Adj j i
      · exact ((hB.mpr ⟨h,hb⟩)).1
      · exact ((hO.mpr ⟨h,hb⟩)).1
theorem weak_image_base_class [Nonempty E] (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (hN:1≤N) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I<N+2)
    (F:Digraph E) (attach:I→E→Prop) (hcard:Fintype.card E=Fintype.card I)
    (label:I→E) (hlabel:∀ i e,attach i e↔e=label i)
    (hloop:∀ i,F.Adj (label i) (label i)↔G.Adj i i)
    (hclass:classOn (z1004 N color F attach)=φ (classOn (z1014 N color G))):
    classOn F=classOn G:=by
  classical
  have hlarge:Fintype.card I+Fintype.card E<N+2:=by rw [hcard]; omega
  have hinj:=z1108 φ hf N color hcolor G hsize F attach label hlabel hloop hclass
  let e:I ≃ E:=Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card label).mpr ⟨hinj,hcard.symm⟩)
  have harcs:=weak_image_arcs φ hf N hN color hcolor G hsize F attach hlarge label hlabel hloop hclass
  exact (z1046 G F e (fun i j=>(harcs i j).symm)).symm
end WeakImageArcs
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section IsolatedStats
variable {V:Type} [Fintype V] [Nonempty V]
theorem addIsolated_one_isolate (G:Digraph V) (b:Prop)
    (hn:∀ v,∃ w,(support G).Adj v w):profileD 0 (classOn (z1009 G b))=1:=by
  classical
  rw [profile_classOn]
  change Fintype.card {v:Option V // (support (z1009 G b)).degree v=0}=1
  have hnone:(support (z1009 G b)).IsIsolated none:=by
    rintro (_|v) h
    · exact h.1 rfl
    · exact h.2.elim id id
  let z:{v:Option V // (support (z1009 G b)).degree v=0}:=⟨none,hnone.degree_eq_zero⟩
  letI:Unique {v:Option V // (support (z1009 G b)).degree v=0}:={
    default:=z
    uniq:=by
      intro v
      apply Subtype.ext
      cases hv:v.val with
      | none=>rfl
      | some a=>
        obtain ⟨w,hw⟩:=hn a
        have ha:(support (z1009 G b)).Adj (some a) (some w):=by
          refine ⟨fun h=>hw.1 (Option.some.inj h),hw.2⟩
        have hh:0 < (support (z1009 G b)).degree v.val:=by
          rw [hv]
          exact ha.degree_pos_left
        omega }
  exact Fintype.card_unique
end IsolatedStats
section MarkerStats
variable {I:Type} [Fintype I] [Nonempty I]
theorem marker_neighbors (N:ℕ) (color:I→Fin (N+1)) (hN:1≤N):
    ∀ v,∃ w,(support (z1006 N color)).Adj v w:=by
  rintro ⟨i,a⟩
  let c:Fin (N+1):=if a.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hac:a≠c:=by
    intro h
    have hc:c.val=(if a.val=0 then (1:ℕ) else 0):=by
      by_cases ha:a.val=0 <;> simp [c,ha]
    have hh:=congrArg Fin.val h
    rw [hc] at hh
    split_ifs at hh <;> omega
  refine ⟨(i,c),⟨fun h=>hac (congrArg Prod.snd h),?_⟩⟩
  have hne:a.val≠c.val:=fun h=>hac (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨rfl,Or.inl h⟩
  · exact Or.inr ⟨rfl,Or.inl h⟩
def z1036 (N:ℕ) (color:I→Fin (N+1)) (x:D):Prop:=
  x=classOn (z1009 (z1006 N color) False)∨
  x=classOn (z1009 (z1006 N color) True)
theorem goodMarkerExtra_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color) (x:D):
    z1036 N color (φ x)↔z1036 N color x:=by
  have h0:=marker_extra_image φ hf N color hcolor False
  have h1:=marker_extra_image φ hf N color hcolor True
  unfold z1036
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (φ.injective (h.trans h0.symm))
    · exact Or.inr (φ.injective (h.trans h1.symm))
  · intro h
    rcases h with rfl | rfl
    · exact Or.inl h0
    · exact Or.inr h1
theorem goodMarkerExtra_isolate (N:ℕ) (color:I→Fin (N+1)) (hN:1≤N)
    (x:D) (hx:z1036 N color x):profileD 0 x=1:=by
  rcases hx with rfl | rfl
  · exact addIsolated_one_isolate _ False (marker_neighbors N color hN)
  · exact addIsolated_one_isolate _ True (marker_neighbors N color hN)
end MarkerStats
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section SmallSource
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V]
theorem oneChain_into_small_source (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph V) (hsize:Fintype.card V < N+1)
    (i:I) (f:Fin (N+1)→(I × Fin (N+1)) ⊕ V) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val∨a=b∧a=color i)↔
      (U3DigraphCone.disjoint (z1006 N color) G).Adj (f a) (f b)):
    ∀ a,f a=Sum.inl (i,a):=by
  classical
  let z:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  have hzero:∀ a,a≠z→(U3DigraphCone.disjoint (z1006 N color) G).Adj (f z) (f a):=by
    intro a ha
    apply (he z a).mp
    left
    change 0 < a.val
    have hh:a.val≠0:=fun h=>ha (Fin.ext h)
    omega
  cases hz:f z with
  | inl p=>
    rcases p with ⟨j,v⟩
    have hleft:∀ a,∃ w:Fin (N+1),f a=Sum.inl (j,w):=by
      intro a
      by_cases ha:a=z
      · exact ⟨v,by rwa [ha]⟩
      have hadj:=hzero a ha
      cases hfa:f a with
      | inl p=>
        rcases p with ⟨k,w⟩
        have hjk:j=k:=by
          change (U3DigraphCone.disjoint (z1006 N color) G).Adj (f z) (f a) at hadj
          rw [hz,hfa] at hadj
          exact hadj.1
        exact ⟨w,by simpa only [hjk] using hfa⟩
      | inr w=>
        rw [hz,hfa] at hadj
        exact hadj.elim
    choose g hg using hleft
    have hgi:Function.Injective g:=by
      intro a b h
      apply hf
      rw [hg a,hg b,h]
    have hge:∀ a b,(a.val < b.val∨a=b∧a=color i)↔
        ((g a).val < (g b).val∨g a=g b∧g a=color j):=by
      intro a b
      have hh:=he a b
      rw [hg a,hg b] at hh
      simpa only [U3DigraphCone.disjoint,z1006,true_and] using hh
    have hc:color i=color j:=(z1146 _ _).mp
      (sub_equal_size (G:=oneChain N (color i)) (H:=oneChain N (color j)) ⟨g,hgi,hge⟩ rfl)
    have hij:i=j:=hcolor hc
    have hm:=z1051 (m:=N) (n:=N)
      (p:=fun a=>a=color i) (q:=fun a=>a=color j) g hgi hge
    intro a
    have hlo:=z1061 g hm a
    have hhi:=z1086 g hm a
    have ha:=a.isLt
    have hga:=(g a).isLt
    have hga':g a=a:=Fin.ext (by omega)
    rw [hg a,hga',← hij]
  | inr v=>
    have hright:∀ a,∃ w:V,f a=Sum.inr w:=by
      intro a
      by_cases ha:a=z
      · exact ⟨v,by rwa [ha]⟩
      have hadj:=hzero a ha
      cases hfa:f a with
      | inr w=>exact ⟨w,rfl⟩
      | inl w=>
        rw [hz,hfa] at hadj
        exact hadj.elim
    choose g hg using hright
    have hgi:Function.Injective g:=by
      intro a b h
      apply hf
      rw [hg a,hg b,h]
    have hb:=Fintype.card_le_of_injective g hgi
    simp only [Fintype.card_fin] at hb
    omega
theorem marker_into_small_source (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph V) (hsize:Fintype.card V < N+1)
    (f:I × Fin (N+1)→(I × Fin (N+1)) ⊕ V) (hf:Function.Injective f)
    (he:∀ a b,(z1006 N color).Adj a b↔
      (U3DigraphCone.disjoint (z1006 N color) G).Adj (f a) (f b)):
    ∀ a,f a=Sum.inl a:=by
  rintro ⟨i,a⟩
  apply oneChain_into_small_source N color hcolor G hsize i (fun b=>f (i,b))
  · intro u v h
    exact congrArg Prod.snd (hf h)
  · intro u v
    simpa only [z1006,true_and] using he (i,u) (i,v)
end SmallSource
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section SourceExt
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V]
theorem marker_source_ext_good (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph V) (hsize:Fintype.card V < N+1)
    (y:D) (hyr:rank y=rank (classOn (z1006 N color))+1)
    (hm:SubLE (classOn (z1006 N color)) y)
    (hy:SubLE y (classOn (U3DigraphCone.disjoint (z1006 N color) G))):
    z1036 N color y:=by
  classical
  let M:=z1006 N color
  let H:=U3DigraphCone.disjoint M G
  obtain ⟨Y,hY⟩:=z1019 y
  have hm':SubLE (classOn M) (classOn Y.2):=by rw [z1016,hY]; exact hm
  have hy':SubLE (classOn Y.2) (classOn H):=by rw [z1016,hY]; exact hy
  obtain ⟨a,hai,hae⟩:=(z1017 M Y.2).mp hm'
  obtain ⟨b,hbi,hbe⟩:=(z1017 Y.2 H).mp hy'
  have hba:∀ v,b (a v)=Sum.inl v:=
    marker_into_small_source N color hcolor G hsize (b ∘ a) (hbi.comp hai)
      (fun u v=>(hae u v).trans (hbe (a u) (a v)))
  have hx:∀ w,(∀ v,w≠a v)→∀ v,¬Y.2.Adj w (a v)∧¬Y.2.Adj (a v) w:=by
    intro w hw v
    obtain ⟨z,hz⟩:∃ z:V,b w=Sum.inr z:=by
      cases hbw:b w with
      | inl u=>
        have heq:w=a u:=hbi (hbw.trans (hba u).symm)
        exact (hw u heq).elim
      | inr z=>exact ⟨z,rfl⟩
    constructor
    · intro hh
      have h:=(hbe w (a v)).mp hh
      rw [hz,hba v] at h
      exact h
    · intro hh
      have h:=(hbe (a v) w).mp hh
      rw [hba v,hz] at h
      exact h
  have hcard:Fintype.card (Fin (Y.1+1))=Fintype.card (I × Fin (N+1))+1:=by
    rw [Fintype.card_fin]
    rw [← hY,z1120,z1028] at hyr
    exact hyr
  obtain ⟨c,hc⟩:=z1076 M Y.2 a hai hae hcard hx
  have hc':y=classOn (z1009 M c):=
    (hY.symm.trans (z1016 Y).symm).trans hc.symm
  by_cases hcc:c
  · right
    have hp:c=True:=propext ⟨fun _=>trivial,fun _=>hcc⟩
    simpa only [hp] using hc'
  · left
    have hp:c=False:=propext ⟨hcc,False.elim⟩
    simpa only [hp] using hc'
end SourceExt
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section CliqueFamilies
variable {I:Type} [Fintype I] [Nonempty I]
theorem marker_profile_zero (N:ℕ) (color:I→Fin (N+1)) (hN:1≤N):
    profileD 0 (classOn (z1006 N color))=0:=by
  classical
  rw [profile_classOn]
  change Fintype.card {v:I × Fin (N+1) // (support (z1006 N color)).degree v=0}=0
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨w,hw⟩:=marker_neighbors N color hN v
  have hp:=hw.degree_pos_left
  omega
theorem marker_source_family {V:Type} [Fintype V] (N:ℕ) (color:I→Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph V) (hsize:Fintype.card V < N+1):
    FamilyBy (z1036 N color) (classOn (z1006 N color))
      (classOn (U3DigraphCone.disjoint (z1006 N color) G)) (Fintype.card V):=by
  refine ⟨?_,?_,?_⟩
  · simp only [z1028,Fintype.card_sum]
  · exact z1021 (z1006 N color) _ Sum.inl (fun a b h=>Sum.inl.inj h) (fun _ _=>Iff.rfl)
  · exact marker_source_ext_good N color hcolor G hsize
theorem cone_resists_clique_markers (N:ℕ) (color:I→Fin (N+1)) (hN:1≤N) (x:D):
    ResistsBy (z1036 N color) (classOn (z1006 N color)) (coneClass x):=
  cone_resistsBy (z1036 N color) (goodMarkerExtra_isolate N color hN) _ x
    ((z1124 _).mpr (marker_noRecip N color)) (marker_profile_zero N color hN)
theorem marker_source_image_family {V:Type} [Fintype V]
    (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph V) (hsize:Fintype.card V < N+1):
    FamilyBy (z1036 N color) (classOn (z1006 N color))
      (φ (classOn (U3DigraphCone.disjoint (z1006 N color) G))) (Fintype.card V):=by
  have hh:=(familyBy_image φ (z1036 N color) (goodMarkerExtra_image φ hf N color hcolor)
    (classOn (z1006 N color)) (classOn (U3DigraphCone.disjoint (z1006 N color) G))
    (Fintype.card V)).mpr (marker_source_family N color hcolor G hsize)
  rwa [marker_image φ hf N color hcolor] at hh
theorem z1144 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color) (hN:1≤N) (x:D):
    ResistsBy (z1036 N color) (classOn (z1006 N color)) (φ (coneClass x)):=by
  have hh:=(resistsBy_image φ (z1036 N color) (goodMarkerExtra_image φ hf N color hcolor)
    (classOn (z1006 N color)) (coneClass x)).mpr (cone_resists_clique_markers N color hN x)
  rwa [marker_image φ hf N color hcolor] at hh
end CliqueFamilies
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem resists_embedding_disjoint (P:D→Prop) (R T G:FinDigraph)
    (hr:ResistsBy P (classOf R) (classOf T)) (hext:ExtBy P (classOf R) (classOf G))
    (f:Fin (R.1+1)→Fin (G.1+1)) (hf:Function.Injective f)
    (he:∀ a b,R.2.Adj a b↔G.2.Adj (f a) (f b))
    (g:Fin (T.1+1)→Fin (G.1+1)) (hg:Function.Injective g)
    (he':∀ a b,T.2.Adj a b↔G.2.Adj (g a) (g b)):
    Disjoint (Finset.univ.image f) (Finset.univ.image g):=by
  classical
  let s:=Finset.univ.image f
  let t:=Finset.univ.image g
  let u:=s ∪ t
  have hfmem:∀ a,f a ∈ u:=fun a=>Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have hgmem:∀ a,g a ∈ u:=fun a=>Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  letI:Nonempty u:=⟨⟨f 0,hfmem 0⟩⟩
  let Z:Digraph u:=⟨fun a b=>G.2.Adj a.val b.val⟩
  have hz:SubLE (classOn Z) (classOf G):=by
    rw [← z1016 G]
    exact z1021 Z G.2 Subtype.val Subtype.val_injective (fun _ _=>Iff.rfl)
  have hfZ:SubLE (classOf R) (classOn Z):=by
    rw [← z1016 R]
    exact z1021 R.2 Z (fun a=>⟨f a,hfmem a⟩)
      (fun a b h=>hf (congrArg Subtype.val h)) he
  have hgZ:SubLE (classOf T) (classOn Z):=by
    rw [← z1016 T]
    exact z1021 T.2 Z (fun a=>⟨g a,hgmem a⟩)
      (fun a b h=>hg (congrArg Subtype.val h)) he'
  have hb:=resistsBy_rank_lower hr (extBy_downward hext hz) hfZ hgZ
  have hb':(R.1+1)+(T.1+1)≤u.card:=by
    simpa only [z1120,z1028,Fintype.card_coe] using hb
  have hs:s.card=R.1+1:=by simpa [s] using Finset.card_image_of_injective Finset.univ hf
  have ht:t.card=T.1+1:=by simpa [t] using Finset.card_image_of_injective Finset.univ hg
  have hh:=Finset.card_union_add_card_inter s t
  have hi:(s ∩ t).card=0:=by dsimp [u] at hb'; omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
theorem iso_induced_image {R G:FinDigraph}
    (f:Fin (R.1+1)→Fin (G.1+1)) (hf:Function.Injective f)
    (he:∀ a b,R.2.Adj a b↔G.2.Adj (f a) (f b))
    (hs:(Finset.univ.image f).card=R.1+1):
    IsIsoRel R (induced G (Finset.univ.image f) R.1 hs):=by
  classical
  let s:=Finset.univ.image f
  let f':Fin (R.1+1)→s:=fun a=>⟨f a,by simp [s]⟩
  have hfb:Function.Bijective f':=by
    refine ⟨fun a b h=>hf (congrArg Subtype.val h),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hv
    exact ⟨a,Subtype.ext ha⟩
  let e:=(Equiv.ofBijective f' hfb).trans (s.equivFinOfCardEq hs)
  refine ⟨e,?_⟩
  intro a b
  change R.2.Adj a b↔G.2.Adj
    ((s.equivFinOfCardEq hs).symm (e a)).val ((s.equivFinOfCardEq hs).symm (e b)).val
  simpa [e,f'] using he a b
theorem family_splits (P:D→Prop) (hP:∀ x,P x→profileD 0 x=1)
    (R T G:FinDigraph) (hn:G.1+1=(R.1+1)+(T.1+1))
    (hni:profileD 0 (classOf R)=0)
    (hr:ResistsBy P (classOf R) (classOf T)) (hext:ExtBy P (classOf R) (classOf G))
    (f:Fin (R.1+1)→Fin (G.1+1)) (hf:Function.Injective f)
    (he:∀ a b,R.2.Adj a b↔G.2.Adj (f a) (f b))
    (g:Fin (T.1+1)→Fin (G.1+1)) (hg:Function.Injective g)
    (he':∀ a b,T.2.Adj a b↔G.2.Adj (g a) (g b)):
    classOf G=classOn (U3DigraphCone.disjoint R.2 T.2):=by
  classical
  have hd:=resists_embedding_disjoint P R T G hr hext f hf he g hg he'
  let s:=Finset.univ.image f
  have hs:s.card=R.1+1:=by simpa [s] using Finset.card_image_of_injective Finset.univ hf
  have hcopy:classOf R=classOf (induced G s R.1 hs):=
    (z1020 _ _).mpr (iso_induced_image f hf he hs)
  have hn':profileD 0 (classOf (induced G s R.1 hs))=0:=by rwa [← hcopy]
  have hext':ExtBy P (classOf (induced G s R.1 hs)) (classOf G):=by rwa [← hcopy]
  have hno:=no_cross_of_extBy P hP G s R.1 hs (noIsolates_on_subset G s R.1 hs hn') hext'
  have hfmem:∀ a,f a ∈ s:=fun a=>Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hgout:∀ b,g b ∉ s:=by
    intro b hb
    exact Finset.disjoint_left.mp hd hb (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)
  have hneq:∀ a b,f a≠g b:=by
    intro a b h
    exact hgout b (h ▸ hfmem a)
  let k:Fin (R.1+1) ⊕ Fin (T.1+1)→Fin (G.1+1):=Sum.elim f g
  have hki:Function.Injective k:=by
    intro a b h
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact congrArg Sum.inl (hf h)
      | inr b=>exact (hneq a b h).elim
    | inr a=>
      cases b with
      | inl b=>exact (hneq b a h.symm).elim
      | inr b=>exact congrArg Sum.inr (hg h)
  have hc:Fintype.card (Fin (R.1+1) ⊕ Fin (T.1+1))=Fintype.card (Fin (G.1+1)):=by
    simp only [Fintype.card_sum,Fintype.card_fin]
    exact hn.symm
  let e:=Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr ⟨hki,hc⟩)
  have heq:∀ a b,(U3DigraphCone.disjoint R.2 T.2).Adj a b↔G.2.Adj (e a) (e b):=by
    intro a b
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact he a b
      | inr b=>exact ⟨False.elim,fun h=>(hno (g b) (hgout b) (f a) (hfmem a)).2 h⟩
    | inr a=>
      cases b with
      | inl b=>exact ⟨False.elim,fun h=>(hno (g a) (hgout a) (f b) (hfmem b)).1 h⟩
      | inr b=>exact he' a b
  exact ((z1046 (U3DigraphCone.disjoint R.2 T.2) G.2 e heq).trans (z1016 G)).symm
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section Projection
variable {I:Type} [Fintype I] [Nonempty I]
theorem marker_source_cone_image_splits (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (N:ℕ) (color:I→Fin (N+1)) (hcolor:Function.Injective color) (hN:1≤N)
    (G:FinDigraph) (hsize:G.1+2 < N+1):
    ∃ T:FinDigraph,classOf T=φ (coneClass (classOf G))∧
      φ (classOn (U3DigraphCone.disjoint (z1006 N color) (coneFin G).2))=
      classOn (U3DigraphCone.disjoint (packaged (z1006 N color)).2 T.2):=by
  classical
  let M:=z1006 N color
  let S:=classOn (U3DigraphCone.disjoint M (coneFin G).2)
  let P:=z1036 N color
  let R:=packaged M
  have hsz:Fintype.card (Fin ((coneFin G).1+1)) < N+1:=
    (Fintype.card_fin ((coneFin G).1+1)).trans_lt hsize
  have hfamily:=marker_source_image_family φ hf N color hcolor (coneFin G).2 hsz
  obtain ⟨T,hT⟩:=z1019 (φ (coneClass (classOf G)))
  obtain ⟨B,hB⟩:=z1019 (φ S)
  have htcard:rank (classOf T)=Fintype.card (Fin ((coneFin G).1+1)):=by
    rw [hT,z1011]
    change (coneFin G).1+1=Fintype.card (Fin ((coneFin G).1+1))
    simp only [Fintype.card_fin]
  have hn:B.1+1=(R.1+1)+(T.1+1):=by
    have hh:=hfamily.1
    rw [← hB,← htcard] at hh
    exact hh
  have hni:profileD 0 (classOf R)=0:=marker_profile_zero N color hN
  have hr:ResistsBy P (classOf R) (classOf T):=by
    rw [hT]
    exact z1144 φ hf N color hcolor hN (classOf G)
  have hext:ExtBy P (classOf R) (classOf B):=by
    rw [hB]
    exact hfamily.2.2
  have hm:SubLE (classOf R) (classOf B):=by
    rw [hB]
    exact hfamily.2.1
  have hcsub:SubLE (coneClass (classOf G)) S:=by
    change SubLE (classOf (coneFin G)) S
    rw [← z1016 (coneFin G)]
    exact z1021 (coneFin G).2 (U3DigraphCone.disjoint M (coneFin G).2)
      Sum.inr (fun a b h=>Sum.inr.inj h) (fun _ _=>Iff.rfl)
  have ht:SubLE (classOf T) (classOf B):=by
    rw [hT,hB]
    exact φ.map_rel_iff.mpr hcsub
  obtain ⟨f,hfi,hfe⟩:=(sub_class R B).mp hm
  obtain ⟨g,hgi,hge⟩:=(sub_class T B).mp ht
  have heq:=family_splits P (goodMarkerExtra_isolate N color hN) R T B hn hni hr hext f hfi hfe g hgi hge
  exact ⟨T,hT,hB.symm.trans heq⟩
end Projection
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section WeakCoreProjection
variable {I E V:Type} [Fintype I] [Nonempty I] [Fintype E]
theorem clique_into_weak_component (N d:ℕ) (color:I→Fin (N+1))
    (G:Digraph E) (attach:I→E→Prop) (hsize:Fintype.card I+Fintype.card E<d)
    (f:Fin d→(I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (hc:∀ a b,a≠b→(z1004 N color G attach).Adj (f a) (f b)∨
      (z1004 N color G attach).Adj (f b) (f a)):
    ∃ j:I,∃ g:Fin d→Fin (N+2),Function.Injective g∧∀ a,f a=Sum.inl (j,g a):=by
  classical
  have hnonroot:∃ u j a,f u=Sum.inl (j,a)∧a.val≠0:=by
    by_contra h
    have hzero:∀ u j a,f u=Sum.inl (j,a)→a.val=0:=by
      intro u j a ha
      by_contra hn
      exact h ⟨u,j,a,ha,hn⟩
    let code:Fin d→I ⊕ E:=fun u=>match f u with
      | Sum.inl (j,_)=>Sum.inl j
      | Sum.inr j=>Sum.inr j
    have hci:Function.Injective code:=by
      intro u v hcode
      cases hu:f u with
      | inl x=>
        rcases x with ⟨j,a⟩
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          have hjk:j=k:=Sum.inl.inj hcode
          have hab:a=b:=Fin.ext ((hzero u j a hu).trans (hzero v k b hv).symm)
          apply hf
          rw [hu,hv,hjk,hab]
        | inr k=>
          simp only [code,hu,hv] at hcode
          cases hcode
      | inr j=>
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          cases hcode
        | inr k=>
          simp only [code,hu,hv] at hcode
          have hjk:j=k:=Sum.inr.inj hcode
          apply hf
          rw [hu,hv,hjk]
    have hh:=Fintype.card_le_of_injective code hci
    simp only [Fintype.card_fin,Fintype.card_sum] at hh
    omega
  obtain ⟨u0,j,a0,hu0,ha0⟩:=hnonroot
  have hpair:∀ a,a≠u0→(z1004 N color G attach).Adj (f u0) (f a)∨
      (z1004 N color G attach).Adj (f a) (f u0):=fun a ha=>hc u0 a (Ne.symm ha)
  have hleft:∀ a,∃ v:Fin (N+2),f a=Sum.inl (j,v):=by
    intro a
    by_cases ha:a=u0
    · exact ⟨a0,by rwa [ha]⟩
    have hadj:=hpair a ha
    cases hfa:f a with
    | inl p=>
      rcases p with ⟨k,v⟩
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact ⟨v,by simpa only [h.1] using hfa⟩
      · exact ⟨v,by simpa only [h.1] using hfa⟩
    | inr k=>
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact (ha0 h.2).elim
      · exact h.elim
  choose g hg using hleft
  have hgi:Function.Injective g:=by
    intro a b h
    apply hf
    rw [hg a,hg b,h]
  exact ⟨j,g,hgi,hg⟩
theorem disjoint_core_projects (N:ℕ) (color:I→Fin (N+1))
    (G:Digraph V) (F:Digraph E) (attach:I→E→Prop)
    (hsize:Fintype.card I+Fintype.card E<N+1)
    (f:(I × Fin (N+1)) ⊕ V→(I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (he:∀ u v,(U3DigraphCone.disjoint (z1006 N color) G).Adj u v↔
      (z1004 N color F attach).Adj (f u) (f v)):
    ∃ g:V→E,Function.Injective g∧∀ u v,G.Adj u v↔F.Adj (g u) (g v):=by
  classical
  have hparts:∀ i:I,∃ j:I,∃ g:Fin (N+1)→Fin (N+2),Function.Injective g∧
      ∀ a,f (Sum.inl (i,a))=Sum.inl (j,g a):=by
    intro i
    apply clique_into_weak_component N (N+1) color F attach hsize (fun a=>f (Sum.inl (i,a)))
    · intro a b h
      exact congrArg Prod.snd (Sum.inl.inj (hf h))
    · intro a b hab
      have hne:a.val≠b.val:=fun h=>hab (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact Or.inl ((he _ _).mp ⟨rfl,Or.inl h⟩)
      · exact Or.inr ((he _ _).mp ⟨rfl,Or.inl h⟩)
  choose comp coords hcoords hpoint using hparts
  have hcomp:Function.Injective comp:=by
    intro i j hc
    by_contra hij
    have hne:coords i 0≠coords j 0:=by
      intro h
      have hEq:f (Sum.inl (i,0))=f (Sum.inl (j,0)):=by rw [hpoint i 0,hpoint j 0,hc,h]
      have hh:=hf hEq
      exact hij (congrArg Prod.fst (Sum.inl.inj hh))
    have hval:(coords i 0).val≠(coords j 0).val:=fun h=>hne (Fin.ext h)
    have hno:¬(z1004 N color F attach).Adj (f (Sum.inl (i,0))) (f (Sum.inl (j,0))):=by
      intro h
      exact hij ((he _ _).mpr h).1
    have hno':¬(z1004 N color F attach).Adj (f (Sum.inl (j,0))) (f (Sum.inl (i,0))):=by
      intro h
      exact hij ((he _ _).mpr h).1.symm
    rcases Nat.lt_or_gt_of_ne hval with h | h
    · apply hno
      rw [hpoint i 0,hpoint j 0,hc]
      exact ⟨rfl,Or.inl h⟩
    · apply hno'
      rw [hpoint i 0,hpoint j 0,hc]
      exact ⟨rfl,Or.inl h⟩
  have hcompS:=((Fintype.bijective_iff_injective_and_card comp).mpr ⟨hcomp,rfl⟩).2
  have hright:∀ v:V,∃ e:E,f (Sum.inr v)=Sum.inr e:=by
    intro v
    cases hv:f (Sum.inr v) with
    | inr e=>exact ⟨e,rfl⟩
    | inl p=>
      rcases p with ⟨j,a⟩
      obtain ⟨i,hi⟩:=hcompS j
      let b:=coords i 0
      have hb:f (Sum.inl (i,0))=Sum.inl (j,b):=by rw [hpoint i 0,hi]
      have hne:a≠b:=by
        intro h
        have hh:(Sum.inr v:(I × Fin (N+1)) ⊕ V)=Sum.inl (i,0):=hf (by rw [hv,hb,h])
        cases hh
      have hval:a.val≠b.val:=fun h=>hne (Fin.ext h)
      have hno:¬(z1004 N color F attach).Adj (f (Sum.inr v)) (f (Sum.inl (i,0))):=by
        intro h
        exact (he _ _).mpr h
      have hno':¬(z1004 N color F attach).Adj (f (Sum.inl (i,0))) (f (Sum.inr v)):=by
        intro h
        exact (he _ _).mpr h
      rcases Nat.lt_or_gt_of_ne hval with h | h
      · apply (hno ?_).elim
        rw [hv,hb]
        exact ⟨rfl,Or.inl h⟩
      · apply (hno' ?_).elim
        rw [hv,hb]
        exact ⟨rfl,Or.inl h⟩
  choose g hg using hright
  refine ⟨g,?_,?_⟩
  · intro u v h
    have hEq:f (Sum.inr u)=f (Sum.inr v):=by rw [hg u,hg v,h]
    exact Sum.inr.inj (hf hEq)
  · intro u v
    have hh:=he (Sum.inr u) (Sum.inr v)
    rw [hg u,hg v] at hh
    exact hh
end WeakCoreProjection
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Foundation
section NormalizedKernel
theorem disjoint_pack_left_class {A B:Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G:Digraph A) (H:Digraph B):
    classOn (U3DigraphCone.disjoint G H)=classOn (U3DigraphCone.disjoint (packaged G).2 H):=by
  classical
  apply z1046 _ _ (Equiv.sumCongr (z1010 A) (Equiv.refl B))
  intro u v
  cases u with
  | inl u=>
    cases v with
    | inl v=>
      change G.Adj u v↔G.Adj ((z1010 A).symm ((z1010 A) u)) ((z1010 A).symm ((z1010 A) v))
      simp only [Equiv.symm_apply_apply]
    | inr v=>rfl
  | inr u=>cases v <;> rfl
theorem normalized_fixes_cone_rep (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x)
    (G0:FinDigraph):φ (coneClass (classOf G0))=coneClass (classOf G0):=by
  classical
  let I:=Fin (G0.1+2)
  let N:=4*(G0.1+2)+10
  let color:I→Fin (N+1):=fun i=>⟨i.val,by have:=i.isLt; dsimp [N]; omega⟩
  have hcolor:Function.Injective color:=by
    intro i j hij
    exact Fin.ext (congrArg (fun x:Fin (N+1)=>x.val) hij)
  let G:Digraph I:=(coneFin G0).2
  have hN:1≤N:=by dsimp [N]; omega
  have hsize:2*Fintype.card I<N+2:=by simp only [I,Fintype.card_fin]; dsimp [N]; omega
  obtain ⟨H,hH⟩:=z1019 (φ (classOn (z1014 N color G)))
  obtain ⟨f,hfi,hfe,hcard,hclass⟩:=image_weak_setup φ hf N hN color hcolor G hsize H hH
  let E:=Outside f
  let F:Digraph E:=splitExtra H.2 f
  let attach:I→E→Prop:=splitAttach N H.2 f
  obtain ⟨label,hlabel,hloop⟩:=weak_image_labels φ hf N hN color hcolor G hsize F attach hcard hclass
  letI:Nonempty E:=⟨label 0⟩
  have hbase:classOn F=classOn G:=
    weak_image_base_class φ hf N hN color hcolor G hsize F attach hcard label hlabel hloop hclass
  have hsz:G0.1+2<N+1:=by dsimp [N]; omega
  obtain ⟨T,hT,hSplit⟩:=marker_source_cone_image_splits φ hf N color hcolor hN G0 hsz
  have hpun:SubLE (classOn (U3DigraphCone.disjoint (z1006 N color) G))
      (classOn (z1014 N color G)):=punctured_source_sub_marked N color G
  have hsub:SubLE (classOn (U3DigraphCone.disjoint (z1006 N color) T.2))
      (classOn (z1004 N color F attach)):=by
    have hh:=φ.map_rel_iff.mpr hpun
    have hSplit':φ (classOn (U3DigraphCone.disjoint (z1006 N color) G))=
        classOn (U3DigraphCone.disjoint (packaged (z1006 N color)).2 T.2):=hSplit
    rw [hSplit'] at hh
    rw [disjoint_pack_left_class (z1006 N color) T.2,hclass]
    exact hh
  obtain ⟨e,hei,hee⟩:=(z1017 _ _).mp hsub
  have hlarge:Fintype.card I+Fintype.card E<N+1:=by
    change Fintype.card I+Fintype.card (Outside f)<N+1
    rw [hcard]
    simp only [I,Fintype.card_fin]
    dsimp [N]
    omega
  obtain ⟨g,hgi,hge⟩:=disjoint_core_projects N color T.2 F attach hlarge e hei hee
  have hTF:SubLE (classOf T) (classOn F):=by
    rw [← z1016 T]
    exact z1021 T.2 F g hgi hge
  have hFG:classOn G=coneClass (classOf G0):=z1016 (coneFin G0)
  have hle:SubLE (φ (coneClass (classOf G0))) (coneClass (classOf G0)):=by
    rw [← hT,← hFG,← hbase]
    exact hTF
  exact sub_rank_eq hle (z1011 φ _)
theorem normalized_rigid (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤3→φ x=x):φ=1:=by
  have hcone:∀ x,φ (coneClass x)=coneClass x:=by
    intro x
    induction x using Quot.inductionOn with
    | h G=>exact normalized_fixes_cone_rep φ hf G
  apply RelIso.ext
  intro x
  exact fixes_cones_rigid φ hcone x
end NormalizedKernel
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphLocal
def bit (m k:ℕ):ℕ:=m / 2^k % 2
def reindex (m n:ℕ) (p:List ℕ):ℕ:=
  ((List.range n).flatMap (fun i=>(List.range n).map (fun j=>
    bit m (i*n+j) * 2^(p[i]!*n+p[j]!)))).sum
def perms2:List (List ℕ):=[[0,1],[1,0]]
def perms3:List (List ℕ):=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def perms4:List (List ℕ):=[[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],[2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
def canonical2 (m:ℕ):ℕ:=(perms2.map (reindex m 2)).foldl min m
def z1013 (m:ℕ):ℕ:=(perms3.map (reindex m 3)).foldl min m
def canonical4 (m:ℕ):ℕ:=(perms4.map (reindex m 4)).foldl min m
def erase (m n v:ℕ):ℕ:=
  ((List.range (n-1)).flatMap (fun i=>(List.range (n-1)).map (fun j=>
    bit m ((if i<v then i else i+1)*n+(if j<v then j else j+1)) * 2^(i*(n-1)+j)))).sum
def extend (m n b:ℕ):ℕ:=
  ((List.range n).flatMap (fun i=>(List.range n).map (fun j=>
    bit m (i*n+j)*2^(i*(n+1)+j)))).sum +
  ((List.range n).map (fun i=>bit b i*2^(i*(n+1)+n))).sum +
  ((List.range n).map (fun i=>bit b (n+i)*2^(n*(n+1)+i))).sum +
  bit b (2*n)*2^((n+1)^2-1)
def baseComputed (m:ℕ):ℕ:=
  (((List.range 3).map (fun v=>canonical2 (erase m 3 v))).eraseDups.map (fun c=>2^c)).sum +
    (if z1013 m=6 then 65536 else 0) + (if z1013 m=279 then 131072 else 0)
def baseLookup (m:ℕ):ℕ:=
  match m/16 with
  | 0=>(#[1,3,5,11,5,11,65541,9,5,35,65,131,5,41,69,137]:Array ℕ)[m%16]?.getD 0
  | 1=>(#[3,514,35,2050,6,522,38,2058,11,2050,131,32770,14,2058,134,32778]:Array ℕ)[m%16]?.getD 0
  | 2=>(#[5,6,5,14,5,14,4,12,65541,38,69,134,4,44,68,140]:Array ℕ)[m%16]?.getD 0
  | 3=>(#[11,522,41,2058,14,520,44,2056,9,2058,137,32778,12,2056,140,32776]:Array ℕ)[m%16]?.getD 0
  | 4=>(#[5,35,5,41,65,131,69,137,5,33,69,161,69,161,65,129]:Array ℕ)[m%16]?.getD 0
  | 5=>(#[6,546,38,2082,66,642,98,2178,14,2082,134,32802,74,2178,194,32898]:Array ℕ)[m%16]?.getD 0
  | 6=>(#[5,38,4,44,69,134,68,140,4,36,68,164,68,164,68,132]:Array ℕ)[m%16]?.getD 0
  | 7=>(#[14,552,44,2088,74,648,104,2184,12,2088,140,32808,72,2184,200,32904]:Array ℕ)[m%16]?.getD 0
  | 8=>(#[5,6,5,14,5,14,4,12,5,38,69,134,4,44,68,140]:Array ℕ)[m%16]?.getD 0
  | 9=>(#[35,546,33,2082,38,552,36,2088,41,2082,161,32802,44,2088,164,32808]:Array ℕ)[m%16]?.getD 0
  | 10=>(#[65,66,69,74,69,74,68,72,69,98,65,194,68,104,68,200]:Array ℕ)[m%16]?.getD 0
  | 11=>(#[131,642,161,2178,134,648,164,2184,137,2178,129,32898,140,2184,132,32904]:Array ℕ)[m%16]?.getD 0
  | 12=>(#[65541,38,4,44,69,134,68,140,4,36,68,164,68,164,68,132]:Array ℕ)[m%16]?.getD 0
  | 13=>(#[38,544,36,2080,98,672,96,2208,44,2080,164,32800,104,2208,224,32928]:Array ℕ)[m%16]?.getD 0
  | 14=>(#[69,98,68,104,65,194,68,200,68,96,68,224,68,224,64,192]:Array ℕ)[m%16]?.getD 0
  | 15=>(#[134,672,164,2208,194,640,224,2176,140,2208,132,32928,200,2176,192,32896]:Array ℕ)[m%16]?.getD 0
  | 16=>(#[3,514,6,522,35,2050,38,2058,6,546,66,642,38,2082,98,2178]:Array ℕ)[m%16]?.getD 0
  | 17=>(#[514,512,546,2560,546,2560,544,133632,522,2560,642,33280,552,2560,672,35328]:Array ℕ)[m%16]?.getD 0
  | 18=>(#[35,546,38,552,33,2082,36,2088,38,544,98,672,36,2080,96,2208]:Array ℕ)[m%16]?.getD 0
  | 19=>(#[2050,2560,2082,2560,2082,2560,2080,2048,2058,133632,2178,35328,2088,2048,2208,34816]:Array ℕ)[m%16]?.getD 0
  | 20=>(#[11,2050,14,2058,131,32770,134,32778,14,2082,74,2178,134,32802,194,32898]:Array ℕ)[m%16]?.getD 0
  | 21=>(#[522,2560,552,2560,642,33280,672,35328,520,2560,648,35328,648,35328,640,33280]:Array ℕ)[m%16]?.getD 0
  | 22=>(#[41,2082,44,2088,161,32802,164,32808,44,2080,104,2208,164,32800,224,32928]:Array ℕ)[m%16]?.getD 0
  | 23=>(#[2058,2560,2088,2048,2178,35328,2208,34816,2056,2048,2184,34816,2184,34816,2176,34816]:Array ℕ)[m%16]?.getD 0
  | 24=>(#[11,522,14,520,41,2058,44,2056,14,552,74,648,44,2088,104,2184]:Array ℕ)[m%16]?.getD 0
  | 25=>(#[2050,2560,2082,2560,2082,2560,2080,2048,2058,2560,2178,35328,2088,2048,2208,34816]:Array ℕ)[m%16]?.getD 0
  | 26=>(#[131,642,134,648,161,2178,164,2184,134,672,194,640,164,2208,224,2176]:Array ℕ)[m%16]?.getD 0
  | 27=>(#[32770,33280,32802,35328,32802,35328,32800,34816,32778,35328,32898,33280,32808,34816,32928,34816]:Array ℕ)[m%16]?.getD 0
  | 28=>(#[9,2058,12,2056,137,32778,140,32776,12,2088,72,2184,140,32808,200,32904]:Array ℕ)[m%16]?.getD 0
  | 29=>(#[2058,133632,2088,2048,2178,35328,2208,34816,2056,2048,2184,34816,2184,34816,2176,34816]:Array ℕ)[m%16]?.getD 0
  | 30=>(#[137,2178,140,2184,129,32898,132,32904,140,2208,200,2176,132,32928,192,32896]:Array ℕ)[m%16]?.getD 0
  | 31=>(#[32778,35328,32808,34816,32898,33280,32928,34816,32776,34816,32904,34816,32904,34816,32896,32768]:Array ℕ)[m%16]?.getD 0
  | _=>0
def parentBase (m:ℕ):List ℕ:=(List.range 4).map (fun v=>baseLookup (erase m 4 v))
def sameSet (xs ys:List ℕ):Bool:=
  xs.all (fun x=>ys.contains x) && ys.all (fun y=>xs.contains y)
def hasFeature (m:ℕ) (f:List ℕ):Bool:=
  (List.range 128).any (fun b=>sameSet (parentBase (extend m 3 b)) f)
def decodeAbstract (base:ℕ) (has:List ℕ→Bool):ℕ:=
  match base with
  | 1=>0
  | 3=>1
  | 4=>(if has [4,65541] then 38 else 98)
  | 5=>(if has [1,5,65,69] then 2 else (if has [1,5,65541] then 12 else 36))
  | 6=>20
  | 9=>7
  | 11=>3
  | 12=>39
  | 14=>(if has [3,14,65541] then 28 else 37)
  | 33=>73
  | 35=>9
  | 36=>105
  | 38=>(if has [3,38,65541] then 22 else 82)
  | 41=>13
  | 44=>(if has [9,44,65541] then 45 else 99)
  | 64=>238
  | 65=>(if has [1,5,65,69] then 10 else 78)
  | 66=>84
  | 68=>(if has [4,68,69,65541] then (if has [5,65,68,65541] then 102 else 108) else (if has [4,5,68,69] then 46 else 110))
  | 69=>(if has [1,69,65541] then 14 else 74)
  | 72=>124
  | 74=>92
  | 96=>214
  | 98=>86
  | 104=>118
  | 129=>79
  | 131=>11
  | 132=>111
  | 134=>(if has [3,134,65541] then 30 else 90)
  | 137=>15
  | 140=>(if has [9,140,65541] then 47 else 103)
  | 161=>75
  | 164=>(if has [33,164,65541] then 107 else 109)
  | 192=>239
  | 194=>94
  | 200=>126
  | 224=>222
  | 512=>273
  | 514=>17
  | 520=>53
  | 522=>21
  | 544=>209
  | 546=>81
  | 552=>113
  | 640=>245
  | 642=>85
  | 648=>117
  | 672=>213
  | 2048=>(if has [2048,133632] then 311 else 371)
  | 2050=>19
  | 2056=>55
  | 2058=>(if has [514,2058,133632] then 23 else 29)
  | 2080=>211
  | 2082=>(if has [514,2082,133632] then 83 else 89)
  | 2088=>(if has [520,2088,133632] then 115 else 121)
  | 2176=>247
  | 2178=>(if has [514,2178,133632] then 87 else 93)
  | 2184=>(if has [520,2184,133632] then 119 else 125)
  | 2208=>(if has [544,2208,133632] then 215 else 221)
  | 2560=>(if has [512,2560,33280,35328] then 275 else (if has [512,2560,133632] then 285 else 309))
  | 32768=>511
  | 32770=>27
  | 32776=>63
  | 32778=>31
  | 32800=>219
  | 32802=>91
  | 32808=>123
  | 32896=>255
  | 32898=>95
  | 32904=>127
  | 32928=>223
  | 33280=>(if has [512,2560,33280,35328] then 283 else 351)
  | 34816=>(if has [2048,34816,35328,133632] then (if has [2560,33280,34816,133632] then 375 else 381) else (if has [2048,2560,34816,35328] then 319 else 383))
  | 35328=>(if has [512,35328,133632] then 287 else 347)
  | 65541=>6
  | 133632=>279
  | _=>0
def z1148 (m:ℕ):ℕ:=decodeAbstract (baseLookup m) (hasFeature m)
def decoded3 (m:ℕ):ℕ:=z1148 (z1013 m)
def reps3:Array ℕ:=#[0,1,2,3,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,27,28,29,30,31,36,37,38,39,45,46,47,53,55,63,73,74,75,78,79,81,82,83,84,85,86,87,89,90,91,92,93,94,95,98,99,102,103,105,107,108,109,110,111,113,115,117,118,119,121,123,124,125,126,127,209,211,213,214,215,219,221,222,223,238,239,245,247,255,273,275,279,283,285,287,309,311,319,347,351,371,375,381,383,511]
end U3DigraphLocal
namespace U3DigraphLocal
open scoped BigOperators
def z1025 (b:ℕ):(m:ℕ)→(Fin m→Fin b)→ℕ
  | 0,_=>0
  | m + 1,v=>(v 0).val + b * z1025 b m (Fin.tail v)
theorem z1139 (b m:ℕ) (hb:0 < b) (v:Fin m→Fin b):
    z1025 b m v < b ^ m:=by
  induction m with
  | zero=>simp [z1025]
  | succ m ih=>
    have h:=ih (Fin.tail v)
    have h0:=(v 0).isLt
    simp only [z1025,pow_succ]
    nlinarith
theorem z1054 (b m:ℕ) (hb:0 < b) (v:Fin m→Fin b) (i:Fin m):
    z1025 b m v / b ^ i.val % b=(v i).val:=by
  induction m with
  | zero=>exact Fin.elim0 i
  | succ m ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [z1025,Nat.mod_eq_of_lt (v 0).isLt,Nat.add_mod]
    · have hdiv:z1025 b (m+1) v / b=z1025 b m (Fin.tail v):=by
        simp [z1025,Nat.add_mul_div_left,Nat.div_eq_of_lt (v 0).isLt,hb]
      calc
        _=(z1025 b (m+1) v / b) / b ^ j.val % b:=by
          change z1025 b (m+1) v / b ^ (j.val+1) % b=_
          rw [Nat.div_div_eq_div_mul,pow_succ']
        _=_:=by rw [hdiv]; exact ih (Fin.tail v) j
theorem vectorCode_eq_sum (b m:ℕ) (v:Fin m→Fin b):
    z1025 b m v=∑ i:Fin m,(v i).val*b^i.val:=by
  induction m with
  | zero=>simp [z1025]
  | succ m ih=>
    rw [Fin.sum_univ_succ]
    simp only [z1025,Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    rw [ih,Finset.mul_sum]
    apply congrArg (fun x=>(v 0).val+x)
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Fin.tail,pow_succ]
    ring
noncomputable def z1040 {n:ℕ} (G:Digraph (Fin n)) (u v:Fin n):Fin 2:=by
  classical
  exact if G.Adj u v then 1 else 0
noncomputable def graphBits {n:ℕ} (G:Digraph (Fin n)):Fin (n*n)→Fin 2:=
  fun i=>z1040 G (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
noncomputable def graphCode {n:ℕ} (G:Digraph (Fin n)):ℕ:=z1025 2 (n*n) (graphBits G)
def codeGraph (n m:ℕ):Digraph (Fin n) where
  Adj u v:=bit m (u.val*n+v.val)=1
instance codeGraphDecidable (n m:ℕ):DecidableRel (codeGraph n m).Adj:=by
  intro u v
  change Decidable (bit m (u.val*n+v.val)=1)
  infer_instance
theorem graphCode_lt {n:ℕ} (G:Digraph (Fin n)):graphCode G<2^(n*n):=z1139 2 _ (by decide) _
theorem graphCode_digit {n:ℕ} (G:Digraph (Fin n)) (u v:Fin n):
    bit (graphCode G) (u.val*n+v.val)=(z1040 G u v).val:=by
  classical
  have hi:(finProdFinEquiv (u,v)).val=u.val*n+v.val:=by
    change v.val+n*u.val=u.val*n+v.val
    ac_rfl
  have hh:=z1054 2 (n*n) (by decide) (graphBits G) (finProdFinEquiv (u,v))
  rw [hi] at hh
  simpa only [bit,graphCode,graphBits,Equiv.symm_apply_apply] using hh
theorem z1057 {n:ℕ} (G:Digraph (Fin n)):codeGraph n (graphCode G)=G:=by
  classical
  ext u v
  change bit (graphCode G) (u.val*n+v.val)=1↔G.Adj u v
  rw [graphCode_digit]
  by_cases h:G.Adj u v <;> simp [z1040,h]
theorem bounded_code_ext (m a b:ℕ) (ha:a<2^m) (hb:b<2^m)
    (h:∀ i:Fin m,bit a i.val=bit b i.val):a=b:=by
  induction m generalizing a b with
  | zero=>simp only [pow_zero] at ha hb; omega
  | succ m ih=>
    have ha':a/2<2^m:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using ha)
    have hb':b/2<2^m:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hb)
    have hh:a/2=b/2:=ih _ _ ha' hb' (by
      intro i
      have hi:=h i.succ
      simpa only [bit,Fin.val_succ,pow_succ',Nat.div_div_eq_div_mul] using hi)
    have hz:=h 0
    simp only [bit,Fin.val_zero,pow_zero,Nat.div_one] at hz
    have haM:=Nat.mod_add_div a 2
    have hbM:=Nat.mod_add_div b 2
    omega
theorem z1145 (n m:ℕ) (hm:m<2^(n*n)):graphCode (codeGraph n m)=m:=by
  apply bounded_code_ext (n*n) _ _ (graphCode_lt _) hm
  intro i
  obtain ⟨⟨u,v⟩,hi⟩:=finProdFinEquiv.surjective i
  have hiv:i.val=u.val*n+v.val:=by rw [← hi]; change v.val+n*u.val=_; ac_rfl
  rw [hiv,graphCode_digit]
  have hlt:bit m (u.val*n+v.val)<2:=Nat.mod_lt _ (by decide)
  by_cases he:bit m (u.val*n+v.val)=1
  · simp [z1040,codeGraph,he]
  · have hz:bit m (u.val*n+v.val)=0:=by omega
    simp [z1040,codeGraph,hz]
end U3DigraphLocal
namespace U3DigraphLocal
open scoped BigOperators
theorem graphEntry_codeGraph (n m:ℕ) (u v:Fin n):
    (z1040 (codeGraph n m) u v).val=bit m (u.val*n+v.val):=by
  classical
  have hlt:bit m (u.val*n+v.val)<2:=Nat.mod_lt _ (by decide)
  by_cases he:bit m (u.val*n+v.val)=1
  · simp [z1040,codeGraph,he]
  · have hz:bit m (u.val*n+v.val)=0:=by omega
    simp [z1040,codeGraph,hz]
theorem graphCode_sum {n:ℕ} (G:Digraph (Fin n)):
    graphCode G=∑ u:Fin n,∑ v:Fin n,(z1040 G u v).val*2^(u.val*n+v.val):=by
  rw [graphCode,vectorCode_eq_sum,← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv finProdFinEquiv
  rintro ⟨u,v⟩
  simp only [graphBits,Equiv.symm_apply_apply]
  congr 2
  change u.val*n+v.val=v.val+n*u.val
  ac_rfl
def permList {n:ℕ} (e:Equiv.Perm (Fin n)):List ℕ:=List.ofFn (fun i=>(e i).val)
@[simp] theorem permList_get {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n):
    (permList e)[i.val]! = (e i).val:=by simp [permList]
theorem z1074 (n:ℕ) (f:ℕ→ℕ):((List.range n).map f).sum=∑ i:Fin n,f i.val:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    rw [ih,Fin.sum_univ_castSucc]
    rfl
theorem list_flatMap_sum (L:List ℕ) (f:ℕ→List ℕ):
    (L.flatMap f).sum=(L.map (fun i=>(f i).sum)).sum:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]
theorem reindex_sum (m n:ℕ) (e:Equiv.Perm (Fin n)):
    reindex m n (permList e)=∑ u:Fin n,∑ v:Fin n,
      bit m (u.val*n+v.val)*2^((e u).val*n+(e v).val):=by
  unfold reindex
  rw [list_flatMap_sum,z1074]
  apply Finset.sum_congr rfl
  intro u hu
  rw [z1074]
  simp only [permList_get]
def permGraph {n:ℕ} (G:Digraph (Fin n)) (e:Equiv.Perm (Fin n)):Digraph (Fin n):=
  ⟨fun u v=>G.Adj (e.symm u) (e.symm v)⟩
theorem graphEntry_perm {n:ℕ} (G:Digraph (Fin n)) (e:Equiv.Perm (Fin n)) (u v:Fin n):
    z1040 (permGraph G e) (e u) (e v)=z1040 G u v:=by
  classical
  simp only [z1040,permGraph,Equiv.symm_apply_apply]
theorem reindex_graphCode (m n:ℕ) (e:Equiv.Perm (Fin n)):
    reindex m n (permList e)=graphCode (permGraph (codeGraph n m) e):=by
  rw [reindex_sum,graphCode_sum]
  apply Fintype.sum_equiv e
  intro u
  apply Fintype.sum_equiv e
  intro v
  rw [graphEntry_perm,graphEntry_codeGraph]
theorem codeGraph_reindex (m n:ℕ) (e:Equiv.Perm (Fin n)):
    codeGraph n (reindex m n (permList e))=permGraph (codeGraph n m) e:=by
  rw [reindex_graphCode,z1057]
end U3DigraphLocal
namespace U3DigraphLocal
theorem ofFn_val_range (n:ℕ):List.ofFn (fun i:Fin n=>i.val)=List.range n:=by
  apply List.ext_getElem <;> simp
theorem permList_perm_range {n:ℕ} (e:Equiv.Perm (Fin n)):(permList e).Perm (List.range n):=by
  simpa only [permList,Function.comp_def,ofFn_val_range] using e.ofFn_comp_perm (fun i:Fin n=>i.val)
theorem perm_of_list {n:ℕ} (p:List ℕ) (hp:p.Perm (List.range n)):
    ∃ e:Equiv.Perm (Fin n),permList e=p:=by
  classical
  have hlen:p.length=n:=by simpa only [List.length_range] using hp.length_eq
  subst n
  have hnodup:p.Nodup:=hp.nodup_iff.mpr (List.nodup_range)
  let f:Fin p.length→Fin p.length:=fun i=>⟨p.get i,List.mem_range.mp (hp.mem_iff.mp (List.get_mem p i))⟩
  have hfi:Function.Injective f:=by
    intro i j h
    exact hnodup.injective_get (congrArg Fin.val h)
  let e:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,rfl⟩)
  refine ⟨e,?_⟩
  change List.ofFn p.get=p
  exact List.ofFn_get p
def z1012 (n:ℕ) (P:List (List ℕ)):Prop:=
  P.toFinset=(List.range n).permutations'.toFinset
theorem table_contains_perm {n:ℕ} {P:List (List ℕ)} (hP:z1012 n P)
    (e:Equiv.Perm (Fin n)):permList e ∈ P:=by
  have hh:permList e ∈ (List.range n).permutations':=List.mem_permutations'.mpr (permList_perm_range e)
  have ht:permList e ∈ P.toFinset:=by rw [hP]; exact List.mem_toFinset.mpr hh
  exact List.mem_toFinset.mp ht
theorem table_perm_of_mem {n:ℕ} {P:List (List ℕ)} (hP:z1012 n P)
    {p:List ℕ} (hp:p ∈ P):∃ e:Equiv.Perm (Fin n),permList e=p:=by
  have ht:p ∈ (List.range n).permutations'.toFinset:=by rw [← hP]; exact List.mem_toFinset.mpr hp
  exact perm_of_list p (List.mem_permutations'.mp (List.mem_toFinset.mp ht))
theorem bool_and_true (a b:Bool) (h:(a && b)=true):a=true∧b=true:=by
  cases a <;> cases b <;> simp_all
def natListEq:List ℕ→List ℕ→Bool
  | [],[]=>true
  | a::L,b::R=>decide (a=b) && natListEq L R
  | _,_=>false
theorem natListEq_sound (L R:List ℕ) (h:natListEq L R=true):L=R:=by
  induction L generalizing R with
  | nil=>cases R <;> simp_all [natListEq]
  | cons a L ih=>
    cases R with
    | nil=>simp [natListEq] at h
    | cons b R=>
      obtain ⟨hab,ht⟩:=bool_and_true _ _ h
      exact congrArg₂ List.cons (of_decide_eq_true hab) (ih R ht)
def rawContains (Q:List (List ℕ)) (p:List ℕ):Bool:=Q.any (natListEq p)
theorem rawContains_sound (Q:List (List ℕ)) (p:List ℕ) (h:rawContains Q p=true):p ∈ Q:=by
  obtain ⟨q,hq,he⟩:=List.any_eq_true.mp h
  rw [natListEq_sound p q he]
  exact hq
def samePermSet (P Q:List (List ℕ)):Bool:=
  P.all (rawContains Q) && Q.all (rawContains P)
theorem z1077 (n:ℕ) (P:List (List ℕ))
    (h:samePermSet P (List.range n).permutations'=true):z1012 n P:=by
  obtain ⟨hL,hR⟩:=bool_and_true _ _ h
  apply Finset.ext
  intro p
  simp only [List.mem_toFinset]
  constructor
  · intro hp
    exact rawContains_sound _ p (List.all_eq_true.mp hL p hp)
  · intro hp
    exact rawContains_sound _ p (List.all_eq_true.mp hR p hp)
def z1053:z1012 2 perms2:=z1077 2 perms2 (by decide +kernel)
def z1038:z1012 3 perms3:=z1077 3 perms3 (by decide +kernel)
def perms4_complete:z1012 4 perms4:=z1077 4 perms4 (by decide +kernel)
end U3DigraphLocal
namespace U3DigraphLocal
def GraphIso {n:ℕ} (G H:Digraph (Fin n)):Prop:=
  ∃ e:Equiv.Perm (Fin n),∀ u v,G.Adj u v↔H.Adj (e u) (e v)
theorem graphIso_refl {n:ℕ} (G:Digraph (Fin n)):GraphIso G G:=⟨Equiv.refl _,fun _ _=>Iff.rfl⟩
theorem graphIso_symm {n:ℕ} {G H:Digraph (Fin n)} (h:GraphIso G H):GraphIso H G:=by
  obtain ⟨e,he⟩:=h
  refine ⟨e.symm,?_⟩
  intro u v
  simpa only [Equiv.apply_symm_apply] using (he (e.symm u) (e.symm v)).symm
theorem graphIso_trans {n:ℕ} {G H K:Digraph (Fin n)} (h:GraphIso G H) (h':GraphIso H K):
    GraphIso G K:=by
  obtain ⟨e,he⟩:=h
  obtain ⟨f,hf⟩:=h'
  exact ⟨e.trans f,fun u v=>(he u v).trans (hf (e u) (e v))⟩
theorem code_iso_reindex (m n:ℕ) (e:Equiv.Perm (Fin n)):
    GraphIso (codeGraph n m) (codeGraph n (reindex m n (permList e))):=by
  refine ⟨e,?_⟩
  intro u v
  rw [codeGraph_reindex]
  simp only [permGraph,Equiv.symm_apply_apply]
theorem code_iso_reindex_eq (n m k:ℕ) (hk:k<2^(n*n))
    (e:Equiv.Perm (Fin n)) (he:∀ u v,(codeGraph n m).Adj u v↔(codeGraph n k).Adj (e u) (e v)):
    reindex m n (permList e)=k:=by
  have heq:permGraph (codeGraph n m) e=codeGraph n k:=by
    ext u v
    change (codeGraph n m).Adj (e.symm u) (e.symm v)↔(codeGraph n k).Adj u v
    simpa only [Equiv.apply_symm_apply] using he (e.symm u) (e.symm v)
  rw [reindex_graphCode,heq,z1145 n k hk]
def z1022 (n:ℕ) (P:List (List ℕ)) (m:ℕ):ℕ:=(P.map (reindex m n)).foldl min m
theorem fold_min_le_start (L:List ℕ) (a:ℕ):L.foldl min a≤a:=by
  induction L generalizing a with
  | nil=>exact le_rfl
  | cons b L ih=>exact (ih (min a b)).trans (min_le_left _ _)
theorem fold_min_le_mem (L:List ℕ) (a x:ℕ) (hx:x ∈ L):L.foldl min a≤x:=by
  induction L generalizing a with
  | nil=>cases hx
  | cons b L ih=>
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact (fold_min_le_start L (min a b)).trans (min_le_right _ _)
    · exact ih (min a b) h
theorem fold_min_member (L:List ℕ) (a:ℕ):L.foldl min a=a∨L.foldl min a ∈ L:=by
  induction L generalizing a with
  | nil=>exact Or.inl rfl
  | cons b L ih=>
    rcases ih (min a b) with h | h
    · rcases le_total a b with hab | hba
      · exact Or.inl (h.trans (min_eq_left hab))
      · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans (min_eq_right hba))))
    · exact Or.inr (List.mem_cons.mpr (Or.inr h))
theorem z1050 (n:ℕ) (P:List (List ℕ)) (m:ℕ) (hm:m<2^(n*n)):
    z1022 n P m<2^(n*n):=(fold_min_le_start _ _).trans_lt hm
theorem z1082 {n:ℕ} {P:List (List ℕ)} (hP:z1012 n P) (m:ℕ):
    GraphIso (codeGraph n m) (codeGraph n (z1022 n P m)):=by
  rcases fold_min_member (P.map (reindex m n)) m with hm | hp
  · rw [show z1022 n P m=m from hm]
    exact graphIso_refl _
  · obtain ⟨p,hp,hval⟩:=List.mem_map.mp hp
    obtain ⟨e,he⟩:=table_perm_of_mem hP hp
    have hc:z1022 n P m=reindex m n (permList e):=by rw [he]; exact hval.symm
    rw [hc]
    exact code_iso_reindex m n e
theorem z1133 {n:ℕ} {P:List (List ℕ)} (hP:z1012 n P)
    (m k:ℕ) (hk:k<2^(n*n)) (h:GraphIso (codeGraph n m) (codeGraph n k)):
    z1022 n P m≤k:=by
  obtain ⟨e,he⟩:=h
  exact fold_min_le_mem _ m k (List.mem_map.mpr ⟨permList e,table_contains_perm hP e,
    code_iso_reindex_eq n m k hk e he⟩)
theorem z1100 {n:ℕ} {P:List (List ℕ)} (hP:z1012 n P)
    (m k:ℕ) (hm:m<2^(n*n)) (hk:k<2^(n*n)) (h:GraphIso (codeGraph n m) (codeGraph n k)):
    z1022 n P m=z1022 n P k:=by
  apply Nat.le_antisymm
  · exact z1133 hP _ _ (z1050 n P k hk)
      (graphIso_trans h (z1082 hP k))
  · exact z1133 hP _ _ (z1050 n P m hm)
      (graphIso_trans (graphIso_symm h) (z1082 hP m))
theorem tableCanonical_complete {n:ℕ} {P:List (List ℕ)} (hP:z1012 n P)
    (m k:ℕ) (hm:m<2^(n*n)) (hk:k<2^(n*n)):
    GraphIso (codeGraph n m) (codeGraph n k)↔z1022 n P m=z1022 n P k:=by
  constructor
  · exact z1100 hP m k hm hk
  · intro h
    have hi:=z1082 hP m
    rw [h] at hi
    exact graphIso_trans hi (graphIso_symm (z1082 hP k))
end U3DigraphLocal
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphLocal
def z1005 (n m:ℕ):D:=classOf ⟨n,codeGraph (n+1) m⟩
theorem smallClass_rank (n m:ℕ):rank (z1005 n m)=n+1:=rfl
theorem z1117 {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+1) P)
    (m k:ℕ) (hm:m<2^((n+1)*(n+1))) (hk:k<2^((n+1)*(n+1))):
    z1005 n m=z1005 n k↔z1022 (n+1) P m=z1022 (n+1) P k:=by
  exact (z1020 (⟨n,codeGraph (n+1) m⟩:FinDigraph)
    (⟨n,codeGraph (n+1) k⟩:FinDigraph)).trans (tableCanonical_complete hP m k hm hk)
theorem z1024 {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+1) P) (m:ℕ):
    z1005 n m=z1005 n (z1022 (n+1) P m):=
  (z1020 _ _).mpr (z1082 hP m)
theorem z1073 (n:ℕ) (x:D) (hr:rank x=n+1):
    ∃ m:ℕ,m<2^((n+1)*(n+1))∧x=z1005 n m:=by
  induction x using Quot.inductionOn with
  | h G=>
    rcases G with ⟨k,G⟩
    have hk:k=n:=by change k+1=n+1 at hr; omega
    subst k
    refine ⟨graphCode G,graphCode_lt G,?_⟩
    exact congrArg classOf (congrArg (fun H:Digraph (Fin (n+1))=>(⟨n,H⟩:FinDigraph))
      (z1057 G).symm)
noncomputable def codeRaw (n:ℕ) (P:List (List ℕ)) (G:FinDigraph):ℕ:=
  if G.1=n then z1022 (G.1+1) P (graphCode G.2) else 0
theorem codeRaw_iso {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+1) P)
    (G H:FinDigraph) (h:IsIsoRel G H):codeRaw n P G=codeRaw n P H:=by
  obtain ⟨k,G⟩:=G
  obtain ⟨l,H⟩:=H
  have hkl:k=l:=by
    have hh:=iso_size h
    change k+1=l+1 at hh
    omega
  subst l
  by_cases hkn:k=n
  · subst k
    have hi:GraphIso (codeGraph (n+1) (graphCode G)) (codeGraph (n+1) (graphCode H)):=by
      rw [z1057,z1057]
      exact h
    simpa only [codeRaw,ite_true] using z1100 hP _ _ (graphCode_lt G) (graphCode_lt H) hi
  · simp only [codeRaw,if_neg hkn]
noncomputable def codeD (n:ℕ) (P:List (List ℕ)) (hP:z1012 (n+1) P):D→ℕ:=
  Quot.lift (codeRaw n P) (fun G H h=>codeRaw_iso hP G H h)
theorem z1084 {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+1) P)
    (m:ℕ) (hm:m<2^((n+1)*(n+1))):codeD n P hP (z1005 n m)=z1022 (n+1) P m:=by
  change (if n=n then z1022 (n+1) P (graphCode (codeGraph (n+1) m)) else 0)=_
  rw [if_pos rfl,z1145 (n+1) m hm]
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphLocal
open scoped BigOperators
def z1097 (n:ℕ) (v:Fin (n+1)) (i:Fin n):Fin (n+1):=
  ⟨if i.val<v.val then i.val else i.val+1,by have:=i.isLt; split_ifs <;> norm_num at * <;> omega⟩
theorem eraseIndex_injective (n:ℕ) (v:Fin (n+1)):Function.Injective (z1097 n v):=by
  intro i j hij
  have hh:=congrArg Fin.val hij
  change (if i.val<v.val then i.val else i.val+1)=(if j.val<v.val then j.val else j.val+1) at hh
  apply Fin.ext
  split_ifs at hh <;> omega
def erasedGraph (n m:ℕ) (v:Fin (n+1)):Digraph (Fin n):=
  ⟨fun u w=>(codeGraph (n+1) m).Adj (z1097 n v u) (z1097 n v w)⟩
theorem erase_graphCode (n m:ℕ) (v:Fin (n+1)):
    erase m (n+1) v.val=graphCode (erasedGraph n m v):=by
  unfold erase
  simp only [Nat.add_sub_cancel]
  rw [list_flatMap_sum,z1074,graphCode_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [z1074]
  apply Finset.sum_congr rfl
  intro w hw
  have hh:z1040 (erasedGraph n m v) u w=z1040 (codeGraph (n+1) m) (z1097 n v u) (z1097 n v w):=rfl
  rw [hh,graphEntry_codeGraph]
  rfl
theorem codeGraph_erase (n m:ℕ) (v:Fin (n+1)):
    codeGraph n (erase m (n+1) v.val)=erasedGraph n m v:=by
  rw [erase_graphCode,z1057]
def z1055 (n m b:ℕ):Digraph (Fin (n+1)) where
  Adj u v:=if u.val<n then
      (if v.val<n then bit m (u.val*n+v.val)=1 else bit b u.val=1)
    else (if v.val<n then bit b (n+v.val)=1 else bit b (2*n)=1)
theorem graphEntry_extension (n m b:ℕ) (u v:Fin (n+1)):
    (z1040 (z1055 n m b) u v).val=
      if u.val<n then (if v.val<n then bit m (u.val*n+v.val) else bit b u.val)
      else (if v.val<n then bit b (n+v.val) else bit b (2*n)):=by
  classical
  have key (k:ℕ):(if k%2=1 then (1:Fin 2) else 0).val=k%2:=by
    have:=Nat.mod_lt k (by decide:0<2)
    split_ifs <;> norm_num at * <;> omega
  by_cases hu:u.val<n <;> by_cases hv:v.val<n <;>
    simp only [z1040,z1055,hu,hv,ite_true,ite_false,bit] <;> apply key
theorem extend_graphCode (n m b:ℕ):extend m n b=graphCode (z1055 n m b):=by
  unfold extend
  rw [list_flatMap_sum,z1074,z1074,z1074,graphCode_sum]
  simp_rw [z1074,Fin.sum_univ_castSucc,graphEntry_extension,Fin.val_castSucc,Fin.val_last]
  simp only [Fin.isLt,ite_true,lt_self_iff_false,ite_false]
  rw [Finset.sum_add_distrib]
  have he:n*(n+1)+n=(n+1)^2-1:=by
    have hh:(n+1)^2=n*(n+1)+n+1:=by ring
    omega
  rw [he]
  omega
theorem codeGraph_extend (n m b:ℕ):codeGraph (n+1) (extend m n b)=z1055 n m b:=by
  rw [extend_graphCode,z1057]
theorem extend_lt (n m b:ℕ):extend m n b<2^((n+1)*(n+1)):=by
  rw [extend_graphCode]
  exact graphCode_lt _
end U3DigraphLocal
namespace U3DigraphLocal
@[simp] theorem z1129 {n:ℕ} (G:Digraph (Fin n)) (u v:Fin n):
    (z1040 G u v).val=1↔G.Adj u v:=by
  classical
  by_cases h:G.Adj u v <;> simp [z1040,h]
def initialGraph {n:ℕ} (H:Digraph (Fin (n+1))):Digraph (Fin n):=
  ⟨fun u v=>H.Adj u.castSucc v.castSucc⟩
noncomputable def borderBits {n:ℕ} (H:Digraph (Fin (n+1))):Fin (2*n+1)→Fin 2:=
  fun k=>if hk:k.val<n then z1040 H (⟨k.val,by omega⟩:Fin (n+1)) (Fin.last n)
    else if hl:k.val<2*n then z1040 H (Fin.last n) (⟨k.val-n,by omega⟩:Fin (n+1))
    else z1040 H (Fin.last n) (Fin.last n)
noncomputable def z1149 {n:ℕ} (H:Digraph (Fin (n+1))):ℕ:=
  z1025 2 (2*n+1) (borderBits H)
theorem borderCode_lt {n:ℕ} (H:Digraph (Fin (n+1))):z1149 H<2^(2*n+1):=
  z1139 2 _ (by decide) _
theorem borderCode_out {n:ℕ} (H:Digraph (Fin (n+1))) (u:Fin n):
    bit (z1149 H) u.val=(z1040 H u.castSucc (Fin.last n)).val:=by
  have hh:=z1054 2 (2*n+1) (by decide) (borderBits H) ⟨u.val,by have:=u.isLt; omega⟩
  simpa only [bit,z1149,borderBits,u.isLt,dite_true,Fin.castSucc,Fin.castAdd,Fin.castLE] using hh
theorem borderCode_in {n:ℕ} (H:Digraph (Fin (n+1))) (u:Fin n):
    bit (z1149 H) (n+u.val)=(z1040 H (Fin.last n) u.castSucc).val:=by
  have hl:n+u.val<2*n:=by have:=u.isLt; omega
  have hn:¬n+u.val<n:=by omega
  have hh:=z1054 2 (2*n+1) (by decide) (borderBits H) ⟨n+u.val,by omega⟩
  simpa only [bit,z1149,borderBits,hn,hl,dite_false,dite_true,Nat.add_sub_cancel_left,Fin.castSucc,Fin.castAdd,Fin.castLE] using hh
theorem borderCode_loop {n:ℕ} (H:Digraph (Fin (n+1))):
    bit (z1149 H) (2*n)=(z1040 H (Fin.last n) (Fin.last n)).val:=by
  have hn:¬2*n<n:=by omega
  have hh:=z1054 2 (2*n+1) (by decide) (borderBits H) ⟨2*n,by omega⟩
  simpa only [bit,z1149,borderBits,hn,lt_self_iff_false,dite_false] using hh
theorem extensionGraph_capture {n:ℕ} (H:Digraph (Fin (n+1))):
    z1055 n (graphCode (initialGraph H)) (z1149 H)=H:=by
  classical
  ext u v
  refine Fin.lastCases ?_ (fun u=>?_) u
  · refine Fin.lastCases ?_ (fun v=>?_) v
    · simpa only [z1055,Fin.val_last,lt_self_iff_false,ite_false,borderCode_loop] using
        z1129 H (Fin.last n) (Fin.last n)
    · simpa only [z1055,Fin.val_last,Fin.val_castSucc,lt_self_iff_false,Fin.isLt,ite_false,ite_true,borderCode_in] using
        z1129 H (Fin.last n) v.castSucc
  · refine Fin.lastCases ?_ (fun v=>?_) v
    · simpa only [z1055,Fin.val_last,Fin.val_castSucc,lt_self_iff_false,Fin.isLt,ite_false,ite_true,borderCode_out] using
        z1129 H u.castSucc (Fin.last n)
    · simpa only [z1055,Fin.val_castSucc,Fin.isLt,ite_true,graphCode_digit,initialGraph] using
        z1129 (initialGraph H) u v
theorem graph_is_extension {n:ℕ} (H:Digraph (Fin (n+1))):
    H=codeGraph (n+1) (extend (graphCode (initialGraph H)) n (z1149 H)):=by
  rw [codeGraph_extend,extensionGraph_capture]
end U3DigraphLocal
namespace U3DigraphLocal
theorem completeFinEmbedding (n:ℕ) (f:Fin n→Fin (n+1)) (hf:Function.Injective f):
    ∃ e:Equiv.Perm (Fin (n+1)),∀ i,e i.castSucc=f i:=by
  classical
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf (by simp)
  have hz:∀ i,z≠f i:=by
    intro i h
    exact hz0 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
  let k:Fin (n+1)→Fin (n+1):=Fin.lastCases z f
  have hki:Function.Injective k:=by
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun a=>?_) a
    · refine Fin.lastCases ?_ (fun b=>?_) b
      · exact fun _=>rfl
      · intro h
        exact (hz b (by simpa [k] using h)).elim
    · refine Fin.lastCases ?_ (fun b=>?_) b
      · intro h
        exact (hz a (by simpa [k] using h.symm)).elim
      · intro h
        exact congrArg Fin.castSucc (hf (by simpa [k] using h))
  let e:=Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr ⟨hki,rfl⟩)
  exact ⟨e,fun i=>by simp [e,k]⟩
theorem extension_of_embedding (n m:ℕ) (hm:m<2^(n*n))
    (H:Digraph (Fin (n+1))) (f:Fin n→Fin (n+1)) (hf:Function.Injective f)
    (he:∀ u v,(codeGraph n m).Adj u v↔H.Adj (f u) (f v)):
    ∃ b<2^(2*n+1),∃ e:Equiv.Perm (Fin (n+1)),
      ∀ u v,(codeGraph (n+1) (extend m n b)).Adj u v↔H.Adj (e u) (e v):=by
  classical
  obtain ⟨e,hec⟩:=completeFinEmbedding n f hf
  let K:Digraph (Fin (n+1)):=⟨fun u v=>H.Adj (e u) (e v)⟩
  have hold:initialGraph K=codeGraph n m:=by
    ext u v
    change H.Adj (e u.castSucc) (e v.castSucc)↔(codeGraph n m).Adj u v
    rw [hec u,hec v]
    exact (he u v).symm
  have hk:=graph_is_extension K
  rw [hold,z1145 n m hm] at hk
  refine ⟨z1149 K,borderCode_lt K,e,?_⟩
  intro u v
  rw [← hk]
theorem eraseIndex_succAbove (n:ℕ) (v:Fin (n+1)) (i:Fin n):z1097 n v i=v.succAbove i:=by
  apply Fin.ext
  by_cases hi:i.val<v.val
  · rw [Fin.succAbove_of_castSucc_lt v i hi]
    simp only [z1097,hi,ite_true,Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc v i (by exact Nat.le_of_not_gt hi)]
    simp only [z1097,hi,ite_false,Fin.val_succ]
theorem erased_of_embedding (n m:ℕ) (G:Digraph (Fin n))
    (f:Fin n→Fin (n+1)) (hf:Function.Injective f)
    (he:∀ u v,G.Adj u v↔(codeGraph (n+1) m).Adj (f u) (f v)):
    ∃ z:Fin (n+1),∃ e:Equiv.Perm (Fin n),
      ∀ u v,G.Adj u v↔(codeGraph n (erase m (n+1) z.val)).Adj (e u) (e v):=by
  classical
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf (by simp)
  have hz:∀ i,f i≠z:=by
    intro i h
    exact hz0 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  let e':Fin n→Fin n:=fun i=>(finSuccAboveEquiv z).symm ⟨f i,hz i⟩
  have her:∀ i,z1097 n z (e' i)=f i:=by
    intro i
    rw [eraseIndex_succAbove]
    have hh:=(finSuccAboveEquiv z).apply_symm_apply ⟨f i,hz i⟩
    exact congrArg Subtype.val hh
  have hei:Function.Injective e':=by
    intro i j h
    apply hf
    rw [← her i,← her j,h]
  let e:=Equiv.ofBijective e' ((Fintype.bijective_iff_injective_and_card e').mpr ⟨hei,rfl⟩)
  refine ⟨z,e,?_⟩
  intro u v
  rw [codeGraph_erase]
  change G.Adj u v↔(codeGraph (n+1) m).Adj (z1097 n z (e' u)) (z1097 n z (e' v))
  rw [her u,her v]
  exact he u v
end U3DigraphLocal
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphLocal
def Upper (r:ℕ) (x:D):={y:D // rank y=r∧SubLE x y}
noncomputable def upperImageEquiv (φ:SubLE ≃r SubLE) (r:ℕ) (x:D):Upper r x ≃ Upper r (φ x) where
  toFun y:=⟨φ y.val,by rw [z1011]; exact y.property.1,φ.map_rel_iff.mpr y.property.2⟩
  invFun y:=⟨φ.symm y.val,by rw [z1011]; exact y.property.1,by
    apply φ.map_rel_iff.mp
    simpa only [RelIso.apply_symm_apply] using y.property.2⟩
  left_inv y:=Subtype.ext (φ.symm_apply_apply y.val)
  right_inv y:=Subtype.ext (φ.apply_symm_apply y.val)
theorem z1066 (φ:SubLE ≃r SubLE) (r:ℕ) (x:D):
    Nat.card (Upper r (φ x))=Nat.card (Upper r x):=
  (Nat.card_congr (upperImageEquiv φ r x)).symm
noncomputable def z1115 (n:ℕ) (P:List (List ℕ)) (m:ℕ):Finset ℕ:=
  ((List.range (2^(2*(n+1)+1))).map (fun b=>z1022 (n+2) P (extend m (n+1) b))).toFinset
theorem extensionCodes_bound (n:ℕ) (P:List (List ℕ)) (m c:ℕ) (hc:c ∈ z1115 n P m):
    c<2^((n+2)*(n+2)):=by
  classical
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hc)
  exact z1050 _ _ _ (extend_lt _ _ _)
theorem extension_sub (n m b:ℕ):SubLE (z1005 n m) (z1005 (n+1) (extend m (n+1) b)):=by
  apply (sub_class (⟨n,codeGraph (n+1) m⟩:FinDigraph)
    (⟨n+1,codeGraph (n+2) (extend m (n+1) b)⟩:FinDigraph)).mpr
  refine ⟨Fin.castSucc,Fin.castSucc_injective (n+1),?_⟩
  intro u v
  rw [codeGraph_extend]
  simp only [codeGraph,z1055,Fin.val_castSucc,Fin.isLt,ite_true]
theorem upper_extension_rep {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+2) P)
    (m:ℕ) (hm:m<2^((n+1)*(n+1))) (y:D):
    (rank y=n+2∧SubLE (z1005 n m) y)↔
      ∃ c ∈ z1115 n P m,y=z1005 (n+1) c:=by
  classical
  constructor
  · rintro ⟨hyr,hsub⟩
    obtain ⟨k,hk,rfl⟩:=z1073 (n+1) y hyr
    obtain ⟨f,hfi,hfe⟩:=(sub_class (⟨n,codeGraph (n+1) m⟩:FinDigraph)
      (⟨n+1,codeGraph (n+2) k⟩:FinDigraph)).mp hsub
    obtain ⟨b,hb,e,he⟩:=extension_of_embedding (n+1) m hm (codeGraph (n+2) k) f hfi hfe
    let c:=z1022 (n+2) P (extend m (n+1) b)
    refine ⟨c,?_,?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩)
    · have hh:z1005 (n+1) (extend m (n+1) b)=z1005 (n+1) k:=
        (z1020 (⟨n+1,codeGraph (n+2) (extend m (n+1) b)⟩:FinDigraph)
          (⟨n+1,codeGraph (n+2) k⟩:FinDigraph)).mpr ⟨e,he⟩
      exact hh.symm.trans (z1024 hP _)
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨b,hb,hbc⟩:=List.mem_map.mp (List.mem_toFinset.mp hc)
    refine ⟨smallClass_rank _ _,?_⟩
    have hh:=extension_sub n m b
    have heq:z1005 (n+1) (extend m (n+1) b)=z1005 (n+1) c:=
      (z1024 hP _).trans (congrArg (z1005 (n+1)) hbc)
    exact (congrArg (SubLE (z1005 n m)) heq).mp hh
theorem z1137 {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+2) P)
    (m c:ℕ) (hc:c ∈ z1115 n P m):z1022 (n+2) P c=c:=by
  classical
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hc)
  have hh:=congrArg (codeD (n+1) P hP) (z1024 hP (extend m (n+1) b))
  rw [z1084 hP _ (extend_lt _ _ _),z1084 hP _ (z1050 _ _ _ (extend_lt _ _ _))] at hh
  exact hh.symm
noncomputable def extensionUpperEquiv {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+2) P)
    (m:ℕ) (hm:m<2^((n+1)*(n+1))):
    z1115 n P m ≃ Upper (n+2) (z1005 n m):=by
  classical
  let f:z1115 n P m→Upper (n+2) (z1005 n m):=fun c=>
    ⟨z1005 (n+1) c.val,(upper_extension_rep hP m hm _).mpr ⟨c.val,c.property,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d h
    have hh:=congrArg (fun y:Upper (n+2) (z1005 n m)=>codeD (n+1) P hP y.val) h
    change codeD (n+1) P hP (z1005 (n+1) c.val)=codeD (n+1) P hP (z1005 (n+1) d.val) at hh
    rw [z1084 hP _ (extensionCodes_bound _ _ _ _ c.property),
      z1084 hP _ (extensionCodes_bound _ _ _ _ d.property),
      z1137 hP _ _ c.property,z1137 hP _ _ d.property] at hh
    exact Subtype.ext hh
  · intro y
    obtain ⟨c,hc,he⟩:=(upper_extension_rep hP m hm y.val).mp y.property
    exact ⟨⟨c,hc⟩,Subtype.ext he.symm⟩
theorem z1116 {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+2) P)
    (m:ℕ) (hm:m<2^((n+1)*(n+1))):
    Nat.card (Upper (n+2) (z1005 n m))=(z1115 n P m).card:=by
  rw [← Nat.card_congr (extensionUpperEquiv hP m hm),Nat.card_eq_fintype_card,Fintype.card_coe]
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphLocal
def upperCount3 (m:ℕ):ℕ:=
  (((List.range 32).map (fun b=>z1013 (extend m 2 b))).eraseDups).length
end U3DigraphLocal
namespace U3DigraphLocal
theorem eraseDups_nodup (L:List ℕ):L.eraseDups.Nodup:=by
  cases L with
  | nil=>simp
  | cons a L=>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,eraseDups_nodup _⟩
    simp
termination_by L.length
decreasing_by simp_wf; exact List.length_filter_le _ _
theorem card_toFinset_eraseDups (L:List ℕ):L.toFinset.card=L.eraseDups.length:=by
  have ht:L.toFinset=L.eraseDups.toFinset:=by ext c; simp
  rw [ht,List.toFinset_card_of_nodup (eraseDups_nodup L)]
end U3DigraphLocal
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphLocal
theorem upper_card_three (m:ℕ) (hm:m<16):
    Nat.card (Upper 3 (z1005 1 m))=upperCount3 m:=by
  rw [z1116 z1038 m hm]
  exact card_toFinset_eraseDups _
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphLocal
theorem erase_lt (n m:ℕ) (v:Fin (n+1)):erase m (n+1) v.val<2^(n*n):=by
  rw [erase_graphCode]
  exact graphCode_lt _
end U3DigraphLocal
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphLocal
noncomputable def deletedCodes (n:ℕ) (P:List (List ℕ)) (m:ℕ):Finset ℕ:=
  ((List.range (n+2)).map (fun v=>z1022 (n+1) P (erase m (n+2) v))).toFinset
theorem deck_codeD_smallClass {n:ℕ} {P:List (List ℕ)} (hP:z1012 (n+1) P)
    (m:ℕ):deck n (codeD n P hP) (z1005 (n+1) m)=deletedCodes n P m:=by
  classical
  ext t
  rw [mem_deck]
  constructor
  · rintro ⟨y,hyr,hsub,hstat⟩
    obtain ⟨k,hk,rfl⟩:=z1073 n y hyr
    obtain ⟨f,hfi,hfe⟩:=(sub_class (⟨n,codeGraph (n+1) k⟩:FinDigraph)
      (⟨n+1,codeGraph (n+2) m⟩:FinDigraph)).mp hsub
    obtain ⟨v,e,he⟩:=erased_of_embedding (n+1) m (codeGraph (n+1) k) f hfi hfe
    have hy:z1005 n k=z1005 n (erase m (n+2) v.val):=
      (z1020 (⟨n,codeGraph (n+1) k⟩:FinDigraph)
        (⟨n,codeGraph (n+1) (erase m (n+2) v.val)⟩:FinDigraph)).mpr ⟨e,he⟩
    have hs:z1022 (n+1) P (erase m (n+2) v.val)=t:=by
      rw [hy,z1084 hP _ (erase_lt (n+1) m v)] at hstat
      exact hstat
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,hs⟩)
  · intro ht
    obtain ⟨v,hv,hvt⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    let z:Fin (n+2):=⟨v,List.mem_range.mp hv⟩
    refine ⟨z1005 n (erase m (n+2) v),smallClass_rank _ _,?_,?_⟩
    · apply (sub_class (⟨n,codeGraph (n+1) (erase m (n+2) v)⟩:FinDigraph)
        (⟨n+1,codeGraph (n+2) m⟩:FinDigraph)).mpr
      refine ⟨z1097 (n+1) z,eraseIndex_injective (n+1) z,?_⟩
      intro u w
      have hh:=codeGraph_erase (n+1) m z
      have hAdj:=congrArg (fun G:Digraph (Fin (n+1))=>G.Adj u w) hh
      exact Iff.of_eq hAdj
    · exact (z1084 hP _ (erase_lt (n+1) m z)).trans hvt
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Action
abbrev C2:=Multiplicative (ZMod 2)
def flipPair:Equiv.Perm (Fin 4):=Equiv.swap 1 2
def bitSwap (a b:Fin 4):C2→* Equiv.Perm (Fin 4) where
  toFun g:=if Multiplicative.toAdd g=0 then 1 else Equiv.swap a b
  map_one':=by simp
  map_mul' g h:=by
    have key:∀ x y:ZMod 2,
        (if x+y=0 then (1:Equiv.Perm (Fin 4)) else Equiv.swap a b)=
        (if x=0 then 1 else Equiv.swap a b)*(if y=0 then 1 else Equiv.swap a b):=by
      intro x y
      fin_cases x <;> fin_cases y <;> simp <;> rfl
    exact key (Multiplicative.toAdd g) (Multiplicative.toAdd h)
def homPair (x y:C2):Equiv.Perm (Fin 4):=bitSwap 0 3 x * bitSwap 1 2 y
theorem homPair_mul (x y z w:C2):homPair (x*z) (y*w)=homPair x y*homPair z w:=by
  have key:∀ a b c d:ZMod 2,∀ t:Fin 4,
      homPair (Multiplicative.ofAdd (a+c)) (Multiplicative.ofAdd (b+d)) t=
        homPair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
          (homPair (Multiplicative.ofAdd c) (Multiplicative.ofAdd d) t):=by
    decide +kernel
  exact Equiv.ext (fun t=>key (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    (Multiplicative.toAdd z) (Multiplicative.toAdd w) t)
theorem homPair_flip (x y:C2):homPair x y*flipPair=flipPair*homPair x y:=by
  have key:∀ a b:ZMod 2,∀ t:Fin 4,
      homPair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) (flipPair t)=
        flipPair (homPair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) t):=by
    decide +kernel
  exact Equiv.ext (fun t=>key (Multiplicative.toAdd x) (Multiplicative.toAdd y) t)
def localPerm (n:N) (a b:Bool):Equiv.Perm (Fin 4):=
  if a=b then if a then homPair (n.1 1) (n.1 3) else homPair (n.1 0) (n.1 2)
  else if a then flipPair*n.2*flipPair else n.2
theorem localPerm_one (a b:Bool):localPerm 1 a b=1:=by
  have hh:homPair (1:C2) 1=1:=by decide +kernel
  cases a <;> cases b <;> simp [localPerm,hh,flipPair]
theorem localPerm_mul (n m:N) (a b:Bool):localPerm (n*m) a b=localPerm n a b*localPerm m a b:=by
  cases a <;> cases b
  · exact homPair_mul _ _ _ _
  · rfl
  · simp [localPerm,mul_assoc,flipPair,Equiv.swap_mul_self]
  · exact homPair_mul _ _ _ _
theorem localPerm_transpose (n:N) (a b:Bool) (t:Fin 4):
    localPerm n b a (flipPair t)=flipPair (localPerm n a b t):=by
  cases a <;> cases b
  · exact congrArg (fun e:Equiv.Perm (Fin 4)=>e t) (homPair_flip _ _)
  · simp [localPerm,flipPair,Equiv.Perm.mul_apply]
  · simp [localPerm,flipPair,Equiv.Perm.mul_apply]
  · exact congrArg (fun e:Equiv.Perm (Fin 4)=>e t) (homPair_flip _ _)
theorem localPerm_alphaOne (n:N) (a b:Bool):
    localPerm (alphaOne n) (!a) (!b)=localPerm n a b:=by
  have hc0:coordSwap 0=1:=rfl
  have hc1:coordSwap 1=0:=rfl
  have hc2:coordSwap 2=3:=rfl
  have hc3:coordSwap 3=2:=rfl
  cases a <;> cases b <;> simp [localPerm,alphaOne,hc0,hc1,hc2,hc3,flipPair,Equiv.Perm.mul_apply,mul_assoc]
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
section ActionGraphs
variable {V:Type}
def Fwd (t:Fin 4):Prop:=t=1∨t=3
def Bwd (t:Fin 4):Prop:=t=2∨t=3
theorem fwd_flip (t:Fin 4):Fwd (flipPair t)↔Bwd t:=by
  unfold Fwd Bwd
  fin_cases t <;> decide
noncomputable def loopBool (G:Digraph V) (u:V):Bool:=by
  classical
  exact decide (G.Adj u u)
noncomputable def pairType (G:Digraph V) (u v:V):Fin 4:=by
  classical
  exact if G.Adj u v then if G.Adj v u then 3 else 1 else if G.Adj v u then 2 else 0
theorem z1121 (G:Digraph V) (u v:V) (t:Fin 4):
    pairType G u v=t↔(G.Adj u v↔Fwd t)∧(G.Adj v u↔Bwd t):=by
  classical
  by_cases h:G.Adj u v <;> by_cases h':G.Adj v u <;> fin_cases t <;>
    simp [pairType,h,h',Fwd,Bwd]
theorem pairType_fwd (G:Digraph V) (u v:V):Fwd (pairType G u v)↔G.Adj u v:=
  ((z1121 G u v _).mp rfl).1.symm
theorem pairType_transpose (G:Digraph V) (u v:V):pairType G v u=flipPair (pairType G u v):=by
  classical
  by_cases h:G.Adj u v <;> by_cases h':G.Adj v u <;>
    simp [pairType,h,h',flipPair] <;> rfl
noncomputable def actGraph (n:N) (G:Digraph V):Digraph V:=by
  classical
  exact ⟨fun u v=>if u=v then G.Adj u u else
    Fwd (localPerm n (loopBool G u) (loopBool G v) (pairType G u v))⟩
theorem z1058 (n:N) (G:Digraph V) (u:V):(actGraph n G).Adj u u↔G.Adj u u:=by
  classical
  simp [actGraph]
theorem z1126 (n:N) (G:Digraph V) (u:V):loopBool (actGraph n G) u=loopBool G u:=by
  classical
  simp only [loopBool,actGraph,ite_true]
theorem z1072 (n:N) (G:Digraph V) {u v:V} (h:u≠v):
    (actGraph n G).Adj u v↔Fwd (localPerm n (loopBool G u) (loopBool G v) (pairType G u v)):=by
  classical
  simp only [actGraph,if_neg h]
theorem pairType_actGraph (n:N) (G:Digraph V) {u v:V} (h:u≠v):
    pairType (actGraph n G) u v=localPerm n (loopBool G u) (loopBool G v) (pairType G u v):=by
  apply (z1121 _ _ _ _).mpr
  constructor
  · exact z1072 n G h
  · rw [z1072 n G h.symm,pairType_transpose G u v,localPerm_transpose,fwd_flip]
theorem actGraph_one (G:Digraph V):actGraph 1 G=G:=by
  classical
  ext u v
  by_cases h:u=v
  · subst v
    exact z1058 1 G u
  · rw [z1072 1 G h,localPerm_one]
    exact pairType_fwd G u v
theorem actGraph_mul (n m:N) (G:Digraph V):actGraph (n*m) G=actGraph n (actGraph m G):=by
  classical
  ext u v
  by_cases h:u=v
  · subst v
    rw [z1058,z1058,z1058]
  · rw [z1072 _ _ h,z1072 _ _ h,z1126,z1126,
      pairType_actGraph _ _ h,localPerm_mul]
    rfl
end ActionGraphs
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
section ActionStrong
variable {V W:Type}
theorem loopBool_strong (G:Digraph V) (H:Digraph W) (f:V→W)
    (he:∀ u v,G.Adj u v↔H.Adj (f u) (f v)) (u:V):loopBool G u=loopBool H (f u):=by
  classical
  unfold loopBool
  rw [propext (he u u)]
theorem pairType_strong (G:Digraph V) (H:Digraph W) (f:V→W)
    (he:∀ u v,G.Adj u v↔H.Adj (f u) (f v)) (u v:V):pairType G u v=pairType H (f u) (f v):=by
  classical
  simp only [pairType,propext (he u v),propext (he v u)]
theorem actGraph_strong (n:N) (G:Digraph V) (H:Digraph W) (f:V→W)
    (hf:Function.Injective f) (he:∀ u v,G.Adj u v↔H.Adj (f u) (f v)):
    ∀ u v,(actGraph n G).Adj u v↔(actGraph n H).Adj (f u) (f v):=by
  intro u v
  by_cases h:u=v
  · subst v
    rw [z1058,z1058]
    exact he u u
  · rw [z1072 _ _ h,z1072 _ _ (hf.ne h),
      loopBool_strong G H f he u,loopBool_strong G H f he v,pairType_strong G H f he u v]
end ActionStrong
noncomputable def actFin (n:N) (G:FinDigraph):FinDigraph:=⟨G.1,actGraph n G.2⟩
theorem actFin_iso (n:N) (G H:FinDigraph) (h:IsIsoRel G H):IsIsoRel (actFin n G) (actFin n H):=by
  obtain ⟨e,he⟩:=h
  exact ⟨e,actGraph_strong n G.2 H.2 e e.injective he⟩
theorem actFin_sub (n:N) (G H:FinDigraph) (h:IsSubstructure G H):IsSubstructure (actFin n G) (actFin n H):=by
  obtain ⟨f,hf,he⟩:=h
  exact ⟨f,hf,actGraph_strong n G.2 H.2 f hf he⟩
theorem actFin_one (G:FinDigraph):actFin 1 G=G:=by
  rcases G with ⟨m,G⟩
  exact congrArg (fun K:Digraph (Fin (m+1))=>(⟨m,K⟩:FinDigraph)) (actGraph_one G)
theorem actFin_mul (n m:N) (G:FinDigraph):actFin (n*m) G=actFin n (actFin m G):=by
  rcases G with ⟨s,G⟩
  exact congrArg (fun K:Digraph (Fin (s+1))=>(⟨s,K⟩:FinDigraph)) (actGraph_mul n m G)
noncomputable def actD (n:N):D→D:=Quot.lift (fun G=>classOf (actFin n G))
  (fun G H h=>Quot.sound (actFin_iso n G H h))
theorem actD_class (n:N) (G:FinDigraph):actD n (classOf G)=classOf (actFin n G):=rfl
theorem actD_one (x:D):actD 1 x=x:=by
  induction x using Quot.inductionOn with
  | h G=>rw [actD_class,actFin_one]
theorem actD_mul (n m:N) (x:D):actD (n*m) x=actD n (actD m x):=by
  induction x using Quot.inductionOn with
  | h G=>simp only [actD_class,actFin_mul]
theorem actD_sub (n:N) {x y:D} (h:SubLE x y):SubLE (actD n x) (actD n y):=by
  obtain ⟨G,H,hG,hH,he⟩:=h
  exact ⟨actFin n G,actFin n H,congrArg (actD n) hG,congrArg (actD n) hH,actFin_sub n G H he⟩
noncomputable def actRelIso (n:N):SubLE ≃r SubLE where
  toFun:=actD n
  invFun:=actD n⁻¹
  left_inv x:=by rw [← actD_mul,inv_mul_cancel,actD_one]
  right_inv x:=by rw [← actD_mul,mul_inv_cancel,actD_one]
  map_rel_iff':=by
    intro x y
    change SubLE (actD n x) (actD n y)↔SubLE x y
    constructor
    · intro h
      have hh:=actD_sub n⁻¹ h
      simpa only [← actD_mul,inv_mul_cancel,actD_one] using hh
    · exact actD_sub n
noncomputable def actHom:N→* (SubLE ≃r SubLE) where
  toFun:=actRelIso
  map_one':=RelIso.ext actD_one
  map_mul' n m:=RelIso.ext (actD_mul n m)
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
section FlipGraphs
variable {V W:Type}
noncomputable def flipGraph (G:Digraph V):Digraph V:=by
  classical
  exact ⟨fun u v=>if u=v then ¬G.Adj u u else G.Adj u v⟩
theorem z1114 (G:Digraph V) (u:V):(flipGraph G).Adj u u↔¬G.Adj u u:=by
  classical
  simp only [flipGraph,ite_true]
theorem flipGraph_adj (G:Digraph V) {u v:V} (h:u≠v):(flipGraph G).Adj u v↔G.Adj u v:=by
  classical
  simp only [flipGraph,if_neg h]
theorem flipGraph_sq (G:Digraph V):flipGraph (flipGraph G)=G:=by
  classical
  ext u v
  by_cases h:u=v
  · subst v
    simp only [z1114,not_not]
  · rw [flipGraph_adj _ h,flipGraph_adj _ h]
theorem loopBool_flipGraph (G:Digraph V) (u:V):loopBool (flipGraph G) u= !(loopBool G u):=by
  classical
  by_cases h:G.Adj u u <;> simp [loopBool,flipGraph,h]
theorem pairType_flipGraph (G:Digraph V) {u v:V} (h:u≠v):pairType (flipGraph G) u v=pairType G u v:=by
  classical
  simp only [pairType,flipGraph,if_neg h,if_neg h.symm]
theorem flipGraph_actGraph (n:N) (G:Digraph V):flipGraph (actGraph n G)=actGraph (alphaOne n) (flipGraph G):=by
  classical
  ext u v
  by_cases h:u=v
  · subst v
    rw [z1114,z1058,z1058,z1114]
  · rw [flipGraph_adj _ h,z1072 _ _ h,z1072 _ _ h,
      loopBool_flipGraph,loopBool_flipGraph,pairType_flipGraph _ h,localPerm_alphaOne]
theorem flipGraph_strong (G:Digraph V) (H:Digraph W) (f:V→W)
    (hf:Function.Injective f) (he:∀ u v,G.Adj u v↔H.Adj (f u) (f v)):
    ∀ u v,(flipGraph G).Adj u v↔(flipGraph H).Adj (f u) (f v):=by
  intro u v
  by_cases h:u=v
  · subst v
    rw [z1114,z1114]
    exact not_congr (he u u)
  · rw [flipGraph_adj _ h,flipGraph_adj _ (hf.ne h)]
    exact he u v
end FlipGraphs
noncomputable def flipFin (G:FinDigraph):FinDigraph:=⟨G.1,flipGraph G.2⟩
theorem flipFin_iso (G H:FinDigraph) (h:IsIsoRel G H):IsIsoRel (flipFin G) (flipFin H):=by
  obtain ⟨e,he⟩:=h
  exact ⟨e,flipGraph_strong G.2 H.2 e e.injective he⟩
theorem flipFin_sub (G H:FinDigraph) (h:IsSubstructure G H):IsSubstructure (flipFin G) (flipFin H):=by
  obtain ⟨f,hf,he⟩:=h
  exact ⟨f,hf,flipGraph_strong G.2 H.2 f hf he⟩
theorem flipFin_sq (G:FinDigraph):flipFin (flipFin G)=G:=by
  rcases G with ⟨s,G⟩
  exact congrArg (fun K:Digraph (Fin (s+1))=>(⟨s,K⟩:FinDigraph)) (flipGraph_sq G)
theorem flipFin_actFin (n:N) (G:FinDigraph):flipFin (actFin n G)=actFin (alphaOne n) (flipFin G):=by
  rcases G with ⟨s,G⟩
  exact congrArg (fun K:Digraph (Fin (s+1))=>(⟨s,K⟩:FinDigraph)) (flipGraph_actGraph n G)
noncomputable def flipD:D→D:=Quot.lift (fun G=>classOf (flipFin G))
  (fun G H h=>Quot.sound (flipFin_iso G H h))
theorem flipD_class (G:FinDigraph):flipD (classOf G)=classOf (flipFin G):=rfl
theorem flipD_sq (x:D):flipD (flipD x)=x:=by
  induction x using Quot.inductionOn with
  | h G=>rw [flipD_class,flipD_class,flipFin_sq]
theorem flipD_actD (n:N) (x:D):flipD (actD n x)=actD (alphaOne n) (flipD x):=by
  induction x using Quot.inductionOn with
  | h G=>simp only [flipD_class,actD_class,flipFin_actFin]
theorem flipD_sub {x y:D} (h:SubLE x y):SubLE (flipD x) (flipD y):=by
  obtain ⟨G,H,hG,hH,he⟩:=h
  exact ⟨flipFin G,flipFin H,congrArg flipD hG,congrArg flipD hH,flipFin_sub G H he⟩
noncomputable def z1087:SubLE ≃r SubLE where
  toFun:=flipD
  invFun:=flipD
  left_inv:=flipD_sq
  right_inv:=flipD_sq
  map_rel_iff':=by
    intro x y
    change SubLE (flipD x) (flipD y)↔SubLE x y
    constructor
    · intro h
      simpa only [flipD_sq] using flipD_sub h
    · exact flipD_sub
theorem flipRelIso_sq:z1087*z1087=1:=RelIso.ext flipD_sq
theorem flipRelIso_mul_act (n:N):z1087*actRelIso n=actRelIso (alphaOne n)*z1087:=
  RelIso.ext (flipD_actD n)
noncomputable def flipHom:C2→* (SubLE ≃r SubLE) where
  toFun g:=if Multiplicative.toAdd g=0 then 1 else z1087
  map_one':=by simp
  map_mul' g h:=by
    have key:∀ a b:ZMod 2,
        (if a+b=0 then (1:SubLE ≃r SubLE) else z1087)=
        (if a=0 then 1 else z1087)*(if b=0 then 1 else z1087):=by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [flipRelIso_sq] <;> rfl
    exact key (Multiplicative.toAdd g) (Multiplicative.toAdd h)
theorem action_conj (g:C2):actHom.comp (alpha g).toMonoidHom=
    (MulAut.conj (flipHom g)).toMonoidHom.comp actHom:=by
  apply MonoidHom.ext
  intro n
  change actRelIso ((alpha g) n)=(flipHom g)*actRelIso n*(flipHom g)⁻¹
  by_cases hg:Multiplicative.toAdd g=0
  · have ha:alpha g=1:=by
      change (if Multiplicative.toAdd g=0 then (1:MulAut N) else alphaOne)=1
      exact if_pos hg
    have hf:flipHom g=1:=by
      change (if Multiplicative.toAdd g=0 then (1:SubLE ≃r SubLE) else z1087)=1
      exact if_pos hg
    rw [ha,hf]
    simp
  · have ha:alpha g=alphaOne:=by
      change (if Multiplicative.toAdd g=0 then (1:MulAut N) else alphaOne)=alphaOne
      exact if_neg hg
    have hf:flipHom g=z1087:=by
      change (if Multiplicative.toAdd g=0 then (1:SubLE ≃r SubLE) else z1087)=z1087
      exact if_neg hg
    rw [ha,hf]
    have hh:=congrArg (fun e:SubLE ≃r SubLE=>e*z1087⁻¹) (flipRelIso_mul_act n).symm
    simpa only [mul_assoc,mul_inv_cancel,mul_one] using hh
noncomputable def z1041:N ⋊[alpha] C2→* (SubLE ≃r SubLE):=
  SemidirectProduct.lift actHom flipHom action_conj
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
def z1015 (a b:Bool) (t:Fin 4):Digraph (Fin 2) where
  Adj u v:=if u=v then (if u=0 then a=true else b=true) else if u=0 then Fwd t else Bwd t
def pairGraph (a b:Bool) (t:Fin 4):FinDigraph:=⟨1,z1015 a b t⟩
theorem z1062 (a b:Bool) (t:Fin 4):loopBool (z1015 a b t) 0=a:=by
  classical
  cases a <;> cases b <;> simp [loopBool,z1015]
theorem z1070 (a b:Bool) (t:Fin 4):loopBool (z1015 a b t) 1=b:=by
  classical
  cases a <;> cases b <;> simp [loopBool,z1015]
theorem pairGraph_pairType (a b:Bool) (t:Fin 4):pairType (z1015 a b t) 0 1=t:=by
  apply (z1121 _ _ _ _).mpr
  simp [z1015]
theorem pairGraph_normal (G:Digraph (Fin 2)) (a b:Bool) (t:Fin 4)
    (h0:loopBool G 0=a) (h1:loopBool G 1=b) (ht:pairType G 0 1=t):G=z1015 a b t:=by
  classical
  have hh0:G.Adj 0 0↔a=true:=by
    calc
      G.Adj 0 0↔loopBool G 0=true:=by simp [loopBool]
      _↔a=true:=by rw [h0]
  have hh1:G.Adj 1 1↔b=true:=by
    calc
      G.Adj 1 1↔loopBool G 1=true:=by simp [loopBool]
      _↔b=true:=by rw [h1]
  have hpair:=(z1121 G 0 1 t).mp ht
  ext u v
  fin_cases u <;> fin_cases v
  · simpa [z1015] using hh0
  · simpa [z1015] using hpair.1
  · simpa [z1015] using hpair.2
  · simpa [z1015] using hh1
theorem actGraph_pairGraph (n:N) (a b:Bool) (t:Fin 4):
    actGraph n (z1015 a b t)=z1015 a b (localPerm n a b t):=by
  apply pairGraph_normal
  · rw [z1126,z1062]
  · rw [z1126,z1070]
  · rw [pairType_actGraph _ _ (by decide),z1062,z1070,pairGraph_pairType]
theorem actFin_pairGraph (n:N) (a b:Bool) (t:Fin 4):
    actFin n (pairGraph a b t)=pairGraph a b (localPerm n a b t):=
  congrArg (fun K:Digraph (Fin 2)=>(⟨1,K⟩:FinDigraph)) (actGraph_pairGraph n a b t)
theorem pair_bits_injective (s t:Fin 4) (hF:Fwd s↔Fwd t) (hB:Bwd s↔Bwd t):s=t:=by
  have key:∀ s t:Fin 4,(Fwd s↔Fwd t)→(Bwd s↔Bwd t)→s=t:=by
    unfold Fwd Bwd
    decide +kernel
  exact key s t hF hB
theorem mixed_pair_iso (s t:Fin 4) (h:IsIsoRel (pairGraph false true s) (pairGraph false true t)):s=t:=by
  change (∃ e:Fin 2 ≃ Fin 2,∀ u v:Fin 2,
    (z1015 false true s).Adj u v↔(z1015 false true t).Adj (e u) (e v)) at h
  obtain ⟨e,he⟩:=h
  have hloop:∀ v:Fin 2,(z1015 false true t).Adj v v→v=1:=by
    intro v
    fin_cases v <;> simp [z1015]
  have h1:e 1=1:=hloop (e 1) ((he 1 1).mp (by simp [pairGraph,z1015]))
  have h0:e 0=0:=by
    have hn:e 0≠1:=fun h=>(by decide:(0:Fin 2)≠1) (e.injective (h.trans h1.symm))
    have hn':(e 0).val≠1:=fun h=>hn (Fin.ext h)
    apply Fin.ext
    have hlt:=(e 0).isLt
    change (e 0).val=0
    omega
  apply pair_bits_injective s t
  · simpa [pairGraph,z1015,h0,h1] using he 0 1
  · simpa [pairGraph,z1015,h0,h1] using he 1 0
theorem pair_zero_noEdge (b:Bool) (u v:Fin 2) (huv:u≠v):
    ¬(z1015 b b 0).Adj u v:=by
  fin_cases u <;> fin_cases v <;> simp_all [z1015,Fwd,Bwd]
theorem z1107 (b:Bool) (s:Fin 4)
    (h:IsIsoRel (pairGraph b b s) (pairGraph b b 0)):s=0:=by
  change (∃ e:Fin 2 ≃ Fin 2,∀ u v:Fin 2,
    (z1015 b b s).Adj u v↔(z1015 b b 0).Adj (e u) (e v)) at h
  obtain ⟨e,he⟩:=h
  have hn01:=pair_zero_noEdge b (e 0) (e 1) (e.injective.ne (by decide))
  have hn10:=pair_zero_noEdge b (e 1) (e 0) (e.injective.ne (by decide))
  have hF:¬Fwd s:=by intro hF; exact hn01 ((he 0 1).mp (by simpa [pairGraph,z1015] using hF))
  have hB:¬Bwd s:=by intro hB; exact hn10 ((he 1 0).mp (by simpa [pairGraph,z1015] using hB))
  apply pair_bits_injective s 0 <;> simp_all [Fwd,Bwd]
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
theorem c2_nonone (x:C2) (hx:x≠1):x=Multiplicative.ofAdd (1:ZMod 2):=by
  have key:∀ a:ZMod 2,Multiplicative.ofAdd a≠(1:C2)→
      Multiplicative.ofAdd a=Multiplicative.ofAdd (1:ZMod 2):=by decide +kernel
  exact key (Multiplicative.toAdd x) hx
theorem homPair_zero (x y:C2) (h:homPair x y 0=0):x=1:=by
  have key:∀ a b:ZMod 2,homPair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) 0=0→
      Multiplicative.ofAdd a=(1:C2):=by decide +kernel
  exact key (Multiplicative.toAdd x) (Multiplicative.toAdd y) h
def sameP (n:N) (b:Bool):C2:=n.1 (if b then 1 else 0)
def sameQ (n:N) (b:Bool):C2:=n.1 (if b then 3 else 2)
def z1032 (b rev:Bool):Digraph (Fin 3) where
  Adj u v:=if u=v then b=true else if rev then u≠0∧v=0 else u=0∧v≠0
def forkGraph (b rev:Bool):FinDigraph:=⟨2,z1032 b rev⟩
theorem fork_loopBool (b rev:Bool) (u:Fin 3):loopBool (z1032 b rev) u=b:=by
  classical
  cases b <;> simp [loopBool,z1032]
theorem pairType_bwd {V:Type} (G:Digraph V) (u v:V):Bwd (pairType G u v)↔G.Adj v u:=
  ((z1121 G u v _).mp rfl).2.symm
theorem fork_transpose (b:Bool) (u v:Fin 3):
    (z1032 b false).Adj v u↔(z1032 b true).Adj u v:=by
  classical
  by_cases h:u=v
  · subst v
    simp [z1032]
  · have hvu:v≠u:=fun hh=>h hh.symm
    simp [z1032,h,hvu,and_comm]
theorem actGraph_fork_reversal (n:N) (b:Bool) (hp:sameP n b=1)
    (hq:sameQ n b=Multiplicative.ofAdd (1:ZMod 2)):
    actGraph n (z1032 b false)=z1032 b true:=by
  classical
  have hlocal:localPerm n b b=flipPair:=by
    have hh:localPerm n b b=homPair (sameP n b) (sameQ n b):=by cases b <;> rfl
    rw [hh,hp,hq]
    decide +kernel
  ext u v
  by_cases h:u=v
  · subst v
    rw [z1058]
    simp [z1032]
  · rw [z1072 _ _ h,fork_loopBool,fork_loopBool,hlocal,fwd_flip]
    exact (pairType_bwd _ u v).trans (fork_transpose b u v)
theorem fork_out_ne_in (b:Bool):¬IsIsoRel (forkGraph b false) (forkGraph b true):=by
  intro h
  change (∃ e:Fin 3 ≃ Fin 3,∀ u v:Fin 3,
    (z1032 b false).Adj u v↔(z1032 b true).Adj (e u) (e v)) at h
  obtain ⟨e,he⟩:=h
  have htarget (u v:Fin 3) (hne:u≠v) (h:(z1032 b true).Adj u v):v=0:=by
    have hh:u≠0∧v=0:=by simpa only [z1032,if_neg hne,ite_true] using h
    exact hh.2
  have h1:e 1=0:=htarget _ _ (e.injective.ne (by decide)) ((he 0 1).mp (by simp [forkGraph,z1032]))
  have h2:e 2=0:=htarget _ _ (e.injective.ne (by decide)) ((he 0 2).mp (by simp [forkGraph,z1032]))
  exact (by decide:(1:Fin 3)≠2) (e.injective (h1.trans h2.symm))
theorem act_small_faithful (n:N) (hfix:∀ x:D,rank x≤3→actD n x=x):n=1:=by
  have hpair (a b:Bool) (t:Fin 4):
      IsIsoRel (pairGraph a b (localPerm n a b t)) (pairGraph a b t):=by
    apply (z1020 _ _).mp
    have hh:=hfix (classOf (pairGraph a b t)) (by change 2≤3; omega)
    rw [actD_class,actFin_pairGraph] at hh
    exact hh
  have hperm:n.2=1:=Equiv.ext (fun t=>mixed_pair_iso _ _ (hpair false true t))
  have hp0:n.1 0=1:=homPair_zero _ _ (z1107 false _ (hpair false false 0))
  have hp1:n.1 1=1:=homPair_zero _ _ (z1107 true _ (hpair true true 0))
  have hq (b:Bool):sameQ n b=1:=by
    by_contra hn
    have hp:sameP n b=1:=by cases b <;> assumption
    have hrev:=actGraph_fork_reversal n b hp (c2_nonone _ hn)
    have hfin:actFin n (forkGraph b false)=forkGraph b true:=
      congrArg (fun K:Digraph (Fin 3)=>(⟨2,K⟩:FinDigraph)) hrev
    have hh:=hfix (classOf (forkGraph b false)) (by change 3≤3; omega)
    rw [actD_class,hfin] at hh
    exact fork_out_ne_in b ((z1020 _ _).mp hh.symm)
  apply Prod.ext
  · funext i
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hq false
    · exact hq true
  · exact hperm
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
def z1043 (b:Bool):Digraph (Fin 1):=⟨fun _ _=>b=true⟩
def z1023 (b:Bool):FinDigraph:=⟨0,z1043 b⟩
theorem actFin_point (n:N) (b:Bool):actFin n (z1023 b)=z1023 b:=by
  have hh:actGraph n (z1043 b)=z1043 b:=by
    ext u v
    have huv:u=v:=Subsingleton.elim _ _
    subst v
    exact z1058 n _ u
  exact congrArg (fun K:Digraph (Fin 1)=>(⟨0,K⟩:FinDigraph)) hh
theorem flipFin_point (b:Bool):flipFin (z1023 b)=z1023 (!b):=by
  have hh:flipGraph (z1043 b)=z1043 (!b):=by
    ext u v
    have huv:u=v:=Subsingleton.elim _ _
    subst v
    rw [z1114]
    cases b <;> simp [z1043]
  exact congrArg (fun K:Digraph (Fin 1)=>(⟨0,K⟩:FinDigraph)) hh
theorem actD_point (n:N) (b:Bool):actD n (classOf (z1023 b))=classOf (z1023 b):=by
  rw [actD_class,actFin_point]
theorem flipD_point (b:Bool):flipD (classOf (z1023 b))=classOf (z1023 (!b)):=by
  rw [flipD_class,flipFin_point]
theorem point_false_ne_true:classOf (z1023 false)≠classOf (z1023 true):=by
  intro h
  have hi:=(z1020 _ _).mp h
  change (∃ e:Fin 1 ≃ Fin 1,∀ u v:Fin 1,(false=true↔true=true)) at hi
  obtain ⟨e,he⟩:=hi
  have hh:=(he 0 0).mpr rfl
  cases hh
theorem z1147 (n:N) (g:C2) (x:D):
    z1041 ⟨n,g⟩ x=actD n (if Multiplicative.toAdd g=0 then x else flipD x):=by
  change actD n ((if Multiplicative.toAdd g=0 then (1:SubLE ≃r SubLE) else z1087) x)=_
  by_cases h:Multiplicative.toAdd g=0
  · rw [if_pos h,if_pos h]
    rfl
  · rw [if_neg h,if_neg h]
    rfl
theorem fullAction_eq_one (z:N ⋊[alpha] C2) (hz:z1041 z=1):z=1:=by
  rcases z with ⟨n,g⟩
  by_cases hg:Multiplicative.toAdd g=0
  · have hg1:g=1:=hg
    subst g
    have hn:n=1:=act_small_faithful n (by
      intro x hx
      have hh:=congrArg (fun f:SubLE ≃r SubLE=>f x) hz
      change z1041 ⟨n,1⟩ x=x at hh
      rw [z1147] at hh
      simpa only [show Multiplicative.toAdd (1:C2)=0 from rfl,ite_true] using hh)
    subst n
    rfl
  · have hh:=congrArg (fun f:SubLE ≃r SubLE=>f (classOf (z1023 false))) hz
    change z1041 ⟨n,g⟩ (classOf (z1023 false))=classOf (z1023 false) at hh
    rw [z1147,if_neg hg,flipD_point,actD_point] at hh
    exact (point_false_ne_true hh.symm).elim
theorem fullAction_injective:Function.Injective z1041:=by
  intro x y hxy
  have hh:z1041 (x*y⁻¹)=1:=by rw [map_mul,map_inv,hxy,mul_inv_cancel]
  exact mul_inv_eq_one.mp (fullAction_eq_one _ hh)
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
theorem z1111 (x:D) (hx:rank x=1):∃ b:Bool,x=classOf (z1023 b):=by
  obtain ⟨G,hG⟩:=Quot.exists_rep x
  rcases G with ⟨n,G⟩
  have hn:n=0:=by rw [← hG] at hx; change n+1=1 at hx; omega
  subst n
  classical
  by_cases h:G.Adj 0 0
  · have hg:G=z1043 true:=by
      ext u v
      have hu:u=0:=by apply Fin.ext; have hh:=u.isLt; change u.val<1 at hh; change u.val=0; omega
      have hv:v=0:=by apply Fin.ext; have hh:=v.isLt; change v.val<1 at hh; change v.val=0; omega
      simp [hu,hv,z1043,h]
    exact ⟨true,hG.symm.trans (congrArg classOf (congrArg (fun K:Digraph (Fin 1)=>(⟨0,K⟩:FinDigraph)) hg))⟩
  · have hg:G=z1043 false:=by
      ext u v
      have hu:u=0:=by apply Fin.ext; have hh:=u.isLt; change u.val<1 at hh; change u.val=0; omega
      have hv:v=0:=by apply Fin.ext; have hh:=v.isLt; change v.val<1 at hh; change v.val=0; omega
      simp [hu,hv,z1043,h]
    exact ⟨false,hG.symm.trans (congrArg classOf (congrArg (fun K:Digraph (Fin 1)=>(⟨0,K⟩:FinDigraph)) hg))⟩
theorem point_image_cases (φ:SubLE ≃r SubLE):
    (∀ b,φ (classOf (z1023 b))=classOf (z1023 b))∨
    (∀ b,φ (classOf (z1023 b))=classOf (z1023 (!b))):=by
  obtain ⟨b,hb⟩:=z1111 (φ (classOf (z1023 false))) (z1011 φ _)
  obtain ⟨c,hc⟩:=z1111 (φ (classOf (z1023 true))) (z1011 φ _)
  have hbc:b≠c:=by
    intro h
    exact point_false_ne_true (φ.injective (hb.trans ((congrArg (fun b=>classOf (z1023 b)) h).trans hc.symm)))
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact Or.inl (fun b=>by cases b <;> assumption)
  · exact Or.inr (fun b=>by cases b <;> assumption)
  · exact (hbc rfl).elim
theorem normalize_points (φ:SubLE ≃r SubLE):
    ∃ s:N ⋊[alpha] C2,∀ x,rank x=1→((z1041 s)⁻¹*φ) x=x:=by
  rcases point_image_cases φ with hf | hf
  · refine ⟨1,?_⟩
    intro x hx
    obtain ⟨b,rfl⟩:=z1111 x hx
    simpa only [map_one,inv_one,one_mul] using hf b
  · let τ:C2:=Multiplicative.ofAdd (1:ZMod 2)
    let s:N ⋊[alpha] C2:=⟨1,τ⟩
    refine ⟨s,?_⟩
    intro x hx
    obtain ⟨b,rfl⟩:=z1111 x hx
    have hs:z1041 s (classOf (z1023 b))=classOf (z1023 (!b)):=by
      rw [z1147]
      change actD 1 (if (1:ZMod 2)=0 then _ else _)=_
      rw [if_neg (by decide),flipD_point]
      exact actD_one _
    change (z1041 s)⁻¹ (φ (classOf (z1023 b)))=classOf (z1023 b)
    rw [hf b,← hs]
    exact RelIso.inv_apply_self _ _
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
theorem point_sub_iff (b:Bool) (G:FinDigraph):
    SubLE (classOf (z1023 b)) (classOf G)↔∃ v,loopBool G.2 v=b:=by
  classical
  constructor
  · intro h
    have hhsub:=(sub_class (z1023 b) G).mp h
    change (∃ f:Fin 1→Fin (G.1+1),Function.Injective f∧
      ∀ u v:Fin 1,(z1043 b).Adj u v↔G.2.Adj (f u) (f v)) at hhsub
    obtain ⟨f,hfi,hfe⟩:=hhsub
    refine ⟨f 0,?_⟩
    have hh:=loopBool_strong (z1043 b) G.2 f hfe 0
    cases b <;> simpa [loopBool,z1043] using hh.symm
  · rintro ⟨v,hv⟩
    apply (sub_class (z1023 b) G).mpr
    change ∃ f:Fin 1→Fin (G.1+1),Function.Injective f∧
      ∀ u v:Fin 1,(z1043 b).Adj u v↔G.2.Adj (f u) (f v)
    refine ⟨fun _=>v,(by
      intro u w _
      apply Fin.ext
      have hu:=u.isLt
      have hw:=w.isLt
      change u.val<1 at hu
      change w.val<1 at hw
      omega),?_⟩
    intro u w
    change (b=true↔G.2.Adj v v)
    by_cases h:G.2.Adj v v
    · have hb:b=true:=hv.symm.trans (by simp [loopBool,h])
      simp [hb,h]
    · have hb:b=false:=hv.symm.trans (by simp [loopBool,h])
      simp [hb,h]
theorem point_sub_pair (c a b:Bool) (t:Fin 4):
    SubLE (classOf (z1023 c)) (classOf (pairGraph a b t))↔c=a∨c=b:=by
  rw [point_sub_iff]
  constructor
  · rintro ⟨v,hv⟩
    change loopBool (z1015 a b t) v=c at hv
    fin_cases v
    · left; exact hv.symm.trans (z1062 a b t)
    · right; exact hv.symm.trans (z1070 a b t)
  · rintro (h|h)
    · exact ⟨0,(z1062 a b t).trans h.symm⟩
    · exact ⟨1,(z1070 a b t).trans h.symm⟩
theorem rank_two_pair (x:D) (hx:rank x=2):
    ∃ a b:Bool,∃ t:Fin 4,x=classOf (pairGraph a b t):=by
  obtain ⟨G,hG⟩:=Quot.exists_rep x
  rcases G with ⟨n,G⟩
  have hn:n=1:=by rw [← hG] at hx; change n+1=2 at hx; omega
  subst n
  let a:=loopBool G 0
  let b:=loopBool G 1
  let t:=pairType G 0 1
  have hraw:=pairGraph_normal G a b t rfl rfl rfl
  refine ⟨a,b,t,hG.symm.trans ?_⟩
  exact congrArg classOf (congrArg (fun K:Digraph (Fin 2)=>(⟨1,K⟩:FinDigraph)) hraw)
theorem z1095 (a b:Bool) (t:Fin 4):
    classOf (pairGraph a b t)=classOf (pairGraph b a (flipPair t)):=by
  apply (z1020 _ _).mpr
  refine ⟨Equiv.swap 0 1,?_⟩
  have key:∀ a b:Bool,∀ t:Fin 4,∀ u v:Fin 2,
      (z1015 a b t).Adj u v↔
        (z1015 b a (flipPair t)).Adj ((Equiv.swap 0 1) u) ((Equiv.swap 0 1) v):=by
    unfold z1015 Fwd Bwd flipPair
    decide +kernel
  exact key a b t
theorem pair_image_pattern (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x)
    (a b:Bool) (t:Fin 4):
    ∃ c d:Bool,∃ s:Fin 4,φ (classOf (pairGraph a b t))=classOf (pairGraph c d s)∧
      ∀ e:Bool,(e=c∨e=d)↔(e=a∨e=b):=by
  obtain ⟨c,d,s,hs⟩:=rank_two_pair (φ (classOf (pairGraph a b t))) (z1011 φ _)
  refine ⟨c,d,s,hs,?_⟩
  intro e
  rw [← point_sub_pair e c d s,← hs,← hf (classOf (z1023 e)) rfl,φ.map_rel_iff,point_sub_pair]
theorem z1101 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x)
    (a:Bool) (t:Fin 4):∃ s:Fin 4,
    φ (classOf (pairGraph a a t))=classOf (pairGraph a a s):=by
  obtain ⟨c,d,s,hs,hpat⟩:=pair_image_pattern φ hf a a t
  have hc:c=a:=((hpat c).mp (Or.inl rfl)).elim id id
  have hd:d=a:=((hpat d).mp (Or.inr rfl)).elim id id
  exact ⟨s,by simpa only [hc,hd] using hs⟩
theorem mixed_image_pair (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x)
    (t:Fin 4):∃ s:Fin 4,
    φ (classOf (pairGraph false true t))=classOf (pairGraph false true s):=by
  obtain ⟨c,d,s,hs,hpat⟩:=pair_image_pattern φ hf false true t
  cases c <;> cases d
  · have hh:=(hpat true).mpr (Or.inr rfl); cases hh <;> contradiction
  · exact ⟨s,hs⟩
  · exact ⟨flipPair s,hs.trans (z1095 true false s)⟩
  · have hh:=(hpat false).mpr (Or.inl rfl); cases hh <;> contradiction
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation U3DigraphLocal
def pairCode (a b:Bool) (t:Fin 4):ℕ:=
  (if a then 1 else 0)+(if b then 8 else 0)+(if t=1∨t=3 then 2 else 0)+(if t=2∨t=3 then 4 else 0)
theorem pairGraph_code (a b:Bool) (t:Fin 4):classOf (pairGraph a b t)=z1005 1 (pairCode a b t):=by
  have key:∀ a b:Bool,∀ t:Fin 4,∀ u v:Fin 2,
      (z1015 a b t).Adj u v↔(codeGraph 2 (pairCode a b t)).Adj u v:=by
    unfold z1015 pairCode codeGraph bit Fwd Bwd
    decide +kernel
  apply (z1020 _ _).mpr
  exact ⟨Equiv.refl _,key a b t⟩
theorem pairCode_bound (a b:Bool) (t:Fin 4):pairCode a b t<16:=by
  unfold pairCode
  cases a <;> cases b <;> split_ifs <;> omega
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def pairCode_upperCount3:∀ a b:Bool,∀ t:Fin 4,
    upperCount3 (pairCode a b t)=(if a=b then if t=1∨t=2 then 28 else 19 else 30):=by
  unfold upperCount3 pairCode z1013 reindex extend bit perms3
  decide +kernel
theorem z1094 (a b:Bool) (t:Fin 4):
    Nat.card (Upper 3 (classOf (pairGraph a b t)))=
      (if a=b then if t=1∨t=2 then 28 else 19 else 30):=by
  rw [pairGraph_code,upper_card_three _ (pairCode_bound _ _ _),pairCode_upperCount3]
theorem z1128 (b:Bool):
    classOf (pairGraph b b 2)=classOf (pairGraph b b 1):=z1095 b b 2
theorem homogeneous_arc_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x) (b:Bool):
    φ (classOf (pairGraph b b 1))=classOf (pairGraph b b 1):=by
  obtain ⟨s,hs⟩:=z1101 φ hf b 1
  have hh:=z1066 φ 3 (classOf (pairGraph b b 1))
  rw [hs,z1094,z1094] at hh
  simp only [ite_true,true_or] at hh
  fin_cases s
  · norm_num [Fin.ext_iff] at hh
  · exact hs
  · exact hs.trans (z1128 b)
  · norm_num [Fin.ext_iff] at hh
theorem homogeneous_empty_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x) (b:Bool):
    ∃ swap:Bool,φ (classOf (pairGraph b b 0))=classOf (pairGraph b b (if swap then 3 else 0)):=by
  obtain ⟨s,hs⟩:=z1101 φ hf b 0
  have hh:=z1066 φ 3 (classOf (pairGraph b b 0))
  rw [hs,z1094,z1094] at hh
  simp only [ite_true] at hh
  fin_cases s
  · exact ⟨false,hs⟩
  · norm_num [Fin.ext_iff] at hh
  · norm_num [Fin.ext_iff] at hh
  · exact ⟨true,hs⟩
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
def boolC2 (b:Bool):C2:=if b then Multiplicative.ofAdd (1:ZMod 2) else 1
theorem pair_empty_ne_reciprocal (b:Bool):
    classOf (pairGraph b b 0)≠classOf (pairGraph b b 3):=by
  intro h
  have hh:=z1107 b 3 ((z1020 _ _).mp h.symm)
  norm_num [Fin.ext_iff] at hh
theorem homogeneous_reciprocal_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x)
    (b swap:Bool) (hEmpty:φ (classOf (pairGraph b b 0))=classOf (pairGraph b b (if swap then 3 else 0))):
    φ (classOf (pairGraph b b 3))=classOf (pairGraph b b (if swap then 0 else 3)):=by
  obtain ⟨s,hs⟩:=z1101 φ hf b 3
  have hh:=z1066 φ 3 (classOf (pairGraph b b 3))
  rw [hs,z1094,z1094] at hh
  simp only [ite_true] at hh
  have hne:φ (classOf (pairGraph b b 0))≠φ (classOf (pairGraph b b 3)):=
    fun h=>pair_empty_ne_reciprocal b (φ.injective h)
  cases swap
  · simp only [Bool.false_eq_true,ite_false] at hEmpty ⊢
    fin_cases s
    · exact (hne (hEmpty.trans hs.symm)).elim
    · norm_num [Fin.ext_iff] at hh
    · norm_num [Fin.ext_iff] at hh
    · exact hs
  · simp only [ite_true] at hEmpty ⊢
    fin_cases s
    · exact hs
    · norm_num [Fin.ext_iff] at hh
    · norm_num [Fin.ext_iff] at hh
    · exact (hne (hEmpty.trans hs.symm)).elim
theorem homPair_boolC2 (b:Bool) (t:Fin 4):
    homPair (boolC2 b) 1 t=(if t=0 then (if b then 3 else 0) else if t=3 then (if b then 0 else 3) else t):=by
  have key:∀ b:Bool,∀ t:Fin 4,
      homPair (boolC2 b) 1 t=(if t=0 then (if b then 3 else 0) else if t=3 then (if b then 0 else 3) else t):=by
    unfold homPair boolC2 bitSwap
    decide +kernel
  exact key b t
theorem homogeneous_all_images (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x)
    (b swap:Bool) (hEmpty:φ (classOf (pairGraph b b 0))=classOf (pairGraph b b (if swap then 3 else 0))):
    ∀ t,φ (classOf (pairGraph b b t))=classOf (pairGraph b b (homPair (boolC2 swap) 1 t)):=by
  intro t
  rw [homPair_boolC2]
  have key:∀ t:Fin 4,t=0∨t=1∨t=2∨t=3:=by decide +kernel
  rcases key t with rfl | rfl | rfl | rfl
  · simpa only [ite_true] using hEmpty
  · simpa only [show (1:Fin 4)≠0 from by decide,show (1:Fin 4)≠3 from by decide,ite_false] using homogeneous_arc_image φ hf b
  · simp only [show (2:Fin 4)≠0 from by decide,show (2:Fin 4)≠3 from by decide,ite_false]
    rw [z1128 b,homogeneous_arc_image φ hf b]
  · simpa only [show (3:Fin 4)≠0 from by decide,ite_false,ite_true] using homogeneous_reciprocal_image φ hf b swap hEmpty
noncomputable def mixedImage (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x) (t:Fin 4):Fin 4:=
  Classical.choose (mixed_image_pair φ hf t)
theorem mixedImage_spec (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x) (t:Fin 4):
    φ (classOf (pairGraph false true t))=classOf (pairGraph false true (mixedImage φ hf t)):=
  Classical.choose_spec (mixed_image_pair φ hf t)
theorem mixedImage_injective (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x):Function.Injective (mixedImage φ hf):=by
  intro t u htu
  have h:φ (classOf (pairGraph false true t))=φ (classOf (pairGraph false true u)):=by
    rw [mixedImage_spec φ hf t,mixedImage_spec φ hf u,htu]
  exact mixed_pair_iso t u ((z1020 _ _).mp (φ.injective h))
noncomputable def mixedPerm (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x):Equiv.Perm (Fin 4):=
  Equiv.ofBijective (mixedImage φ hf) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mixedImage_injective φ hf,rfl⟩)
theorem normalize_pairs_exists (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x):
    ∃ n:N,∀ a b:Bool,∀ t:Fin 4,
      φ (classOf (pairGraph a b t))=actD n (classOf (pairGraph a b t)):=by
  classical
  obtain ⟨swap0,h0⟩:=homogeneous_empty_image φ hf false
  obtain ⟨swap1,h1⟩:=homogeneous_empty_image φ hf true
  let bits:Fin 4→C2:=![boolC2 swap0,boolC2 swap1,1,1]
  let n:N:=(bits,mixedPerm φ hf)
  refine ⟨n,?_⟩
  intro a b t
  rw [actD_class,actFin_pairGraph]
  cases a <;> cases b
  · exact homogeneous_all_images φ hf false swap0 h0 t
  · exact mixedImage_spec φ hf t
  · have heq:=z1095 true false t
    have hh:=mixedImage_spec φ hf (flipPair t)
    have hs:=z1095 false true (mixedImage φ hf (flipPair t))
    have hloc:localPerm n true false t=flipPair (mixedImage φ hf (flipPair t)):=rfl
    rw [hloc]
    exact (congrArg φ heq).trans (hh.trans hs)
  · exact homogeneous_all_images φ hf true swap1 h1 t
theorem normalize_two (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=1→φ x=x):
    ∃ n:N,∀ x,rank x≤2→((actRelIso n)⁻¹*φ) x=x:=by
  obtain ⟨n,hn⟩:=normalize_pairs_exists φ hf
  refine ⟨n,?_⟩
  intro x hx
  have hpos:=rank_pos x
  by_cases h1:rank x=1
  · obtain ⟨b,rfl⟩:=z1111 x h1
    have hact:=actD_point n b
    change (actRelIso n)⁻¹ (φ (classOf (z1023 b)))=classOf (z1023 b)
    have hh:φ (classOf (z1023 b))=actD n (classOf (z1023 b)):=(hf _ rfl).trans hact.symm
    rw [hh]
    change (actRelIso n)⁻¹ ((actRelIso n) (classOf (z1023 b)))=classOf (z1023 b)
    exact RelIso.inv_apply_self (actRelIso n) _
  · have h2:rank x=2:=by omega
    obtain ⟨a,b,t,rfl⟩:=rank_two_pair x h2
    change (actRelIso n)⁻¹ (φ (classOf (pairGraph a b t)))=classOf (pairGraph a b t)
    rw [hn a b t]
    change (actRelIso n)⁻¹ ((actRelIso n) (classOf (pairGraph a b t)))=classOf (pairGraph a b t)
    exact RelIso.inv_apply_self (actRelIso n) _
end OMA.S_arxiv_1806_09209.U3Action
namespace U3DigraphLocal
open scoped BigOperators
theorem sum_toFinset_eraseDups (L:List ℕ) (f:ℕ→ℕ):
    (∑ c ∈ L.toFinset,f c)=(L.eraseDups.map f).sum:=by
  have ht:L.toFinset=L.eraseDups.toFinset:=by ext c; simp
  rw [ht]
  exact List.sum_toFinset f (eraseDups_nodup L)
end U3DigraphLocal
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphLocal
noncomputable def baseD (x:D):ℕ:=by
  classical
  exact deckKey 1 (codeD 1 perms2 z1053) x +
    (if x=z1005 2 6 then 65536 else 0)+(if x=z1005 2 279 then 131072 else 0)
theorem baseD_smallClass (m:ℕ) (hm:m<512):baseD (z1005 2 m)=baseComputed m:=by
  classical
  have h6:(z1005 2 m=z1005 2 6)↔z1013 m=6:=by
    have hh:=z1117 z1038 m 6 hm (by decide)
    exact hh.trans (by change (z1013 m=z1013 6↔z1013 m=6); rw [show z1013 6=6 from by decide +kernel])
  have h279:(z1005 2 m=z1005 2 279)↔z1013 m=279:=by
    have hh:=z1117 z1038 m 279 hm (by decide)
    exact hh.trans (by change (z1013 m=z1013 279↔z1013 m=279); rw [show z1013 279=279 from by decide +kernel])
  let L:=(List.range 3).map (fun v=>canonical2 (erase m 3 v))
  have hdeck:deck 1 (codeD 1 perms2 z1053) (z1005 2 m)=L.toFinset:=
    deck_codeD_smallClass z1053 m
  have hsum:deckKey 1 (codeD 1 perms2 z1053) (z1005 2 m)=
      (L.eraseDups.map (fun c=>2^c)).sum:=by
    unfold deckKey
    rw [hdeck]
    exact sum_toFinset_eraseDups _ _
  have hf6:(if z1005 2 m=z1005 2 6 then (65536:ℕ) else 0)=
      (if z1013 m=6 then 65536 else 0):=by
    by_cases h:z1013 m=6
    · rw [if_pos (h6.mpr h),if_pos h]
    · rw [if_neg (fun hh=>h (h6.mp hh)),if_neg h]
  have hf279:(if z1005 2 m=z1005 2 279 then (131072:ℕ) else 0)=
      (if z1013 m=279 then 131072 else 0):=by
    by_cases h:z1013 m=279
    · rw [if_pos (h279.mpr h),if_pos h]
    · rw [if_neg (fun hh=>h (h279.mp hh)),if_neg h]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add hsum hf6) hf279
theorem baseD_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=2→φ x=x)
    (h6:φ (z1005 2 6)=z1005 2 6) (h279:φ (z1005 2 279)=z1005 2 279) (x:D):
    baseD (φ x)=baseD x:=by
  classical
  have hflag (a:D) (ha:φ a=a):(φ x=a)↔x=a:=by
    constructor
    · intro h
      exact φ.injective (h.trans ha.symm)
    · rintro rfl
      exact ha
  unfold baseD
  rw [deckKey_image φ 1 (codeD 1 perms2 z1053) (fun y hy=>by rw [hf y hy]) x,
    hflag _ h6,hflag _ h279]
theorem deck_stat_smallClass (n:ℕ) (stat:D→ℕ) (m:ℕ):
    deck n stat (z1005 (n+1) m)=
      ((List.range (n+2)).map (fun v=>stat (z1005 n (erase m (n+2) v)))).toFinset:=by
  classical
  ext t
  rw [mem_deck]
  constructor
  · rintro ⟨y,hyr,hsub,hstat⟩
    obtain ⟨k,hk,rfl⟩:=z1073 n y hyr
    obtain ⟨f,hfi,hfe⟩:=(sub_class (⟨n,codeGraph (n+1) k⟩:FinDigraph)
      (⟨n+1,codeGraph (n+2) m⟩:FinDigraph)).mp hsub
    obtain ⟨v,e,he⟩:=erased_of_embedding (n+1) m (codeGraph (n+1) k) f hfi hfe
    have hy:z1005 n k=z1005 n (erase m (n+2) v.val):=
      (z1020 (⟨n,codeGraph (n+1) k⟩:FinDigraph)
        (⟨n,codeGraph (n+1) (erase m (n+2) v.val)⟩:FinDigraph)).mpr ⟨e,he⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,(congrArg stat hy).symm.trans hstat⟩)
  · intro ht
    obtain ⟨v,hv,hvt⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    let z:Fin (n+2):=⟨v,List.mem_range.mp hv⟩
    refine ⟨z1005 n (erase m (n+2) v),smallClass_rank _ _,?_,hvt⟩
    apply (sub_class (⟨n,codeGraph (n+1) (erase m (n+2) v)⟩:FinDigraph)
        (⟨n+1,codeGraph (n+2) m⟩:FinDigraph)).mpr
    refine ⟨z1097 (n+1) z,eraseIndex_injective (n+1) z,?_⟩
    intro u w
    exact Iff.of_eq (congrArg (fun G:Digraph (Fin (n+1))=>G.Adj u w) (codeGraph_erase (n+1) m z))
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphLocal
def baseBlock (p:ℕ):Bool:=
  (List.range 64).all (fun q=>decide (baseLookup (64*p+q)=baseComputed (64*p+q)))
def z1008 (p:ℕ):Bool:=
  (List.range 2).all (fun q=>decide (z1148 (reps3[2*p+q]?.getD 0)=reps3[2*p+q]?.getD 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def base_checked_0:baseBlock 0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def base_checked_1:baseBlock 1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def base_checked_2:baseBlock 2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def base_checked_3:baseBlock 3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def base_checked_4:baseBlock 4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def base_checked_5:baseBlock 5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def base_checked_6:baseBlock 6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def base_checked_7:baseBlock 7=true:=by decide +kernel
def base_checked (p:Fin 8):baseBlock p.val=true:=by
  fin_cases p
  · exact base_checked_0
  · exact base_checked_1
  · exact base_checked_2
  · exact base_checked_3
  · exact base_checked_4
  · exact base_checked_5
  · exact base_checked_6
  · exact base_checked_7
theorem base_all (m:ℕ) (hm:m<512):
    baseLookup m=baseComputed m:=by
  let p:Fin 8:=⟨m/64,by omega⟩
  have hp:=base_checked p
  have hq:=List.all_eq_true.mp hp (m%64) (List.mem_range.mpr (Nat.mod_lt m (by decide)))
  have he:64*(m/64)+m%64=m:=by omega
  have hq':=of_decide_eq_true hq
  simpa only [p,he] using hq'
def z1064 (p:ℕ):Bool:=
  (List.range 64).all (fun q=>reps3.toList.contains (z1013 (64*p+q)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def canonical_checked_0:z1064 0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def canonical_checked_1:z1064 1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def canonical_checked_2:z1064 2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def canonical_checked_3:z1064 3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def canonical_checked_4:z1064 4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def canonical_checked_5:z1064 5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def canonical_checked_6:z1064 6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def canonical_checked_7:z1064 7=true:=by decide +kernel
def canonical_checked (p:Fin 8):z1064 p.val=true:=by
  fin_cases p
  · exact canonical_checked_0
  · exact canonical_checked_1
  · exact canonical_checked_2
  · exact canonical_checked_3
  · exact canonical_checked_4
  · exact canonical_checked_5
  · exact canonical_checked_6
  · exact canonical_checked_7
theorem canonical_mem (m:ℕ) (hm:m<512):z1013 m ∈ reps3.toList:=by
  let p:Fin 8:=⟨m/64,by omega⟩
  have hp:=canonical_checked p
  have hq:=List.all_eq_true.mp hp (m%64) (List.mem_range.mpr (Nat.mod_lt m (by decide)))
  have he:64*(m/64)+m%64=m:=by omega
  have hq':=List.contains_iff.mp hq
  simpa only [p,he] using hq'
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_0:z1008 0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_1:z1008 1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_2:z1008 2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_3:z1008 3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_4:z1008 4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_5:z1008 5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_6:z1008 6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_7:z1008 7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_8:z1008 8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_9:z1008 9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_10:z1008 10=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_11:z1008 11=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_12:z1008 12=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_13:z1008 13=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_14:z1008 14=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_15:z1008 15=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_16:z1008 16=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_17:z1008 17=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_18:z1008 18=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_19:z1008 19=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_20:z1008 20=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_21:z1008 21=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_22:z1008 22=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_23:z1008 23=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_24:z1008 24=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_25:z1008 25=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_26:z1008 26=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_27:z1008 27=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_28:z1008 28=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_29:z1008 29=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_30:z1008 30=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_31:z1008 31=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_32:z1008 32=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_33:z1008 33=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_34:z1008 34=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_35:z1008 35=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_36:z1008 36=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_37:z1008 37=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_38:z1008 38=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_39:z1008 39=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_40:z1008 40=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_41:z1008 41=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_42:z1008 42=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_43:z1008 43=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_44:z1008 44=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_45:z1008 45=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_46:z1008 46=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_47:z1008 47=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_48:z1008 48=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_49:z1008 49=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_50:z1008 50=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def decode_checked_51:z1008 51=true:=by decide +kernel
def decode_checked (p:Fin 52):z1008 p.val=true:=by
  fin_cases p
  · exact decode_checked_0
  · exact decode_checked_1
  · exact decode_checked_2
  · exact decode_checked_3
  · exact decode_checked_4
  · exact decode_checked_5
  · exact decode_checked_6
  · exact decode_checked_7
  · exact decode_checked_8
  · exact decode_checked_9
  · exact decode_checked_10
  · exact decode_checked_11
  · exact decode_checked_12
  · exact decode_checked_13
  · exact decode_checked_14
  · exact decode_checked_15
  · exact decode_checked_16
  · exact decode_checked_17
  · exact decode_checked_18
  · exact decode_checked_19
  · exact decode_checked_20
  · exact decode_checked_21
  · exact decode_checked_22
  · exact decode_checked_23
  · exact decode_checked_24
  · exact decode_checked_25
  · exact decode_checked_26
  · exact decode_checked_27
  · exact decode_checked_28
  · exact decode_checked_29
  · exact decode_checked_30
  · exact decode_checked_31
  · exact decode_checked_32
  · exact decode_checked_33
  · exact decode_checked_34
  · exact decode_checked_35
  · exact decode_checked_36
  · exact decode_checked_37
  · exact decode_checked_38
  · exact decode_checked_39
  · exact decode_checked_40
  · exact decode_checked_41
  · exact decode_checked_42
  · exact decode_checked_43
  · exact decode_checked_44
  · exact decode_checked_45
  · exact decode_checked_46
  · exact decode_checked_47
  · exact decode_checked_48
  · exact decode_checked_49
  · exact decode_checked_50
  · exact decode_checked_51
theorem decode_canonical_all (m:ℕ) (hm:m ∈ reps3.toList):z1148 m=m:=by
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem hm
  let p:Fin 52:=⟨i/2,by have hs:reps3.toList.length=104:=rfl; omega⟩
  have hp:=decode_checked p
  have hq:=List.all_eq_true.mp hp (i%2) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  have hdecomp:2*(i/2)+i%2=i:=by omega
  have hi':i < reps3.size:=hi
  have hq':=of_decide_eq_true hq
  have he':reps3[i]?.getD 0=m:=by simp only [Array.getElem?_eq_getElem hi',Option.getD_some]; exact he
  simpa only [p,hdecomp,he'] using hq'
theorem decode_all (m:ℕ) (hm:m<512):decoded3 m=z1013 m:=
  decode_canonical_all (z1013 m) (canonical_mem m hm)
def upperCount4 (m:ℕ):ℕ:=
  (((List.range 128).map (fun b=>canonical4 (extend m 3 b))).eraseDups).length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def upperCount_2:upperCount4 2=118:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def upperCount_6:upperCount4 6=78:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def upperCount_12:upperCount4 12=121:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def upperCount_275:upperCount4 275=118:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def upperCount_279:upperCount4 279=78:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def upperCount_285:upperCount4 285=121:=by decide +kernel
end U3DigraphLocal
namespace U3DigraphLocal
theorem sameSet_iff (xs ys:List ℕ):sameSet xs ys=true↔xs.toFinset=ys.toFinset:=by
  unfold sameSet
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hxy,hyx⟩
    ext a
    constructor
    · intro h
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hxy a (List.mem_toFinset.mp h)))
    · intro h
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hyx a (List.mem_toFinset.mp h)))
  · intro h
    constructor
    · apply List.all_eq_true.mpr
      intro a ha
      exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr ha))
    · apply List.all_eq_true.mpr
      intro a ha
      exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr ha))
end U3DigraphLocal
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphLocal
noncomputable def featureD (x:D) (f:List ℕ):Prop:=
  ∃ y:D,rank y=4∧SubLE x y∧deck 2 baseD y=f.toFinset
theorem featureD_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=2→φ x=x)
    (h6:φ (z1005 2 6)=z1005 2 6) (h279:φ (z1005 2 279)=z1005 2 279)
    (x:D) (f:List ℕ):featureD (φ x) f↔featureD x f:=by
  have hd (y:D):deck 2 baseD (φ y)=deck 2 baseD y:=
    deck_image φ 2 baseD (fun z _=>baseD_image φ hf h6 h279 z) y
  constructor
  · rintro ⟨y,hyr,hsub,hdeck⟩
    refine ⟨φ.symm y,(z1011 φ.symm y).trans hyr,?_,?_⟩
    · apply φ.map_rel_iff.mp
      simpa only [RelIso.apply_symm_apply] using hsub
    · have hh:=hd (φ.symm y)
      simpa only [RelIso.apply_symm_apply,hdeck] using hh.symm
  · rintro ⟨y,hyr,hsub,hdeck⟩
    exact ⟨φ y,(z1011 φ y).trans hyr,φ.map_rel_iff.mpr hsub,(hd y).trans hdeck⟩
theorem parentBase_deck (k:ℕ):deck 2 baseD (z1005 3 k)=(parentBase k).toFinset:=by
  rw [deck_stat_smallClass]
  apply congrArg List.toFinset
  apply List.map_congr_left
  intro v hv
  have hl:erase k 4 v<512:=erase_lt 3 k ⟨v,List.mem_range.mp hv⟩
  exact (baseD_smallClass _ hl).trans (base_all _ hl).symm
theorem upper_extension_raw_rep (n m:ℕ) (hm:m<2^((n+1)*(n+1))) (y:D):
    (rank y=n+2∧SubLE (z1005 n m) y)↔
      ∃ b<2^(2*(n+1)+1),y=z1005 (n+1) (extend m (n+1) b):=by
  constructor
  · rintro ⟨hyr,hsub⟩
    obtain ⟨k,hk,rfl⟩:=z1073 (n+1) y hyr
    obtain ⟨f,hfi,hfe⟩:=(sub_class (⟨n,codeGraph (n+1) m⟩:FinDigraph)
      (⟨n+1,codeGraph (n+2) k⟩:FinDigraph)).mp hsub
    obtain ⟨b,hb,e,he⟩:=extension_of_embedding (n+1) m hm (codeGraph (n+2) k) f hfi hfe
    refine ⟨b,hb,?_⟩
    exact ((z1020 (⟨n+1,codeGraph (n+2) (extend m (n+1) b)⟩:FinDigraph)
      (⟨n+1,codeGraph (n+2) k⟩:FinDigraph)).mpr ⟨e,he⟩).symm
  · rintro ⟨b,hb,rfl⟩
    exact ⟨smallClass_rank _ _,extension_sub n m b⟩
theorem hasFeature_iff (m:ℕ) (hm:m<512) (f:List ℕ):
    hasFeature m f=true↔featureD (z1005 2 m) f:=by
  unfold hasFeature
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b,hb,hset⟩
    refine ⟨z1005 3 (extend m 3 b),rfl,extension_sub 2 m b,?_⟩
    exact (parentBase_deck _).trans ((sameSet_iff _ _).mp hset)
  · rintro ⟨y,hyr,hsub,hdeck⟩
    obtain ⟨b,hb,rfl⟩:=(upper_extension_raw_rep 2 m hm y).mp ⟨hyr,hsub⟩
    exact ⟨b,List.mem_range.mpr hb,(sameSet_iff _ _).mpr ((parentBase_deck _).symm.trans hdeck)⟩
noncomputable def localDecodedD (x:D):ℕ:=by
  classical
  exact decodeAbstract (baseD x) (fun f=>decide (featureD x f))
theorem localDecodedD_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=2→φ x=x)
    (h6:φ (z1005 2 6)=z1005 2 6) (h279:φ (z1005 2 279)=z1005 2 279) (x:D):
    localDecodedD (φ x)=localDecodedD x:=by
  classical
  unfold localDecodedD
  rw [baseD_image φ hf h6 h279 x]
  apply congrArg (decodeAbstract (baseD x))
  funext f
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact featureD_image φ hf h6 h279 x f)
theorem localDecodedD_canonical (m:ℕ) (hm:m<512) (hc:z1013 m=m):
    localDecodedD (z1005 2 m)=m:=by
  classical
  have hb:baseD (z1005 2 m)=baseLookup m:=(baseD_smallClass m hm).trans (base_all m hm).symm
  have hf:(fun f=>decide (featureD (z1005 2 m) f))=hasFeature m:=by
    funext f
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact (hasFeature_iff m hm f).symm)
  unfold localDecodedD
  rw [hb,hf]
  have hd:=decode_all m hm
  simpa only [decoded3,z1148,hc] using hd
theorem normalized_fixes_three (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=2→φ x=x)
    (h6:φ (z1005 2 6)=z1005 2 6) (h279:φ (z1005 2 279)=z1005 2 279)
    (x:D) (hx:rank x=3):φ x=x:=by
  obtain ⟨m,hm,hxm⟩:=z1073 2 x hx
  obtain ⟨k,hk,hy⟩:=z1073 2 (φ x) ((z1011 φ x).trans hx)
  let a:=z1013 m
  let b:=z1013 k
  have ha:a<512:=z1050 3 perms3 m hm
  have hb:b<512:=z1050 3 perms3 k hk
  have hxa:x=z1005 2 a:=hxm.trans (z1024 z1038 m)
  have hyb:φ x=z1005 2 b:=hy.trans (z1024 z1038 k)
  have hca:z1013 a=a:=by
    have hh:=(z1117 z1038 m a hm ha).mp (z1024 z1038 m)
    exact hh.symm
  have hcb:z1013 b=b:=by
    have hh:=(z1117 z1038 k b hk hb).mp (z1024 z1038 k)
    exact hh.symm
  have hd:=localDecodedD_image φ hf h6 h279 x
  rw [hyb,hxa,localDecodedD_canonical a ha hca,localDecodedD_canonical b hb hcb] at hd
  exact hyb.trans ((congrArg (z1005 2) hd).trans hxa.symm)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace U3DigraphLocal
def z1141 (m:ℕ):ℕ:=
  (((List.range 3).map (fun v=>canonical2 (erase m 3 v))).eraseDups.map (fun c=>2^c)).sum
def forkDeckTest (m:ℕ):Bool:=
  decide ((z1141 m=5→z1013 m=2∨z1013 m=6∨z1013 m=12∨z1013 m=36)∧
    (z1141 m=2560→z1013 m=275∨z1013 m=279∨z1013 m=285∨z1013 m=309))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def forkDeck_checked:(List.range 512).all forkDeckTest=true:=by decide +kernel
theorem forkDeck_candidates (m:ℕ) (hm:m<512):
    (z1141 m=5→z1013 m=2∨z1013 m=6∨z1013 m=12∨z1013 m=36)∧
    (z1141 m=2560→z1013 m=275∨z1013 m=279∨z1013 m=285∨z1013 m=309):=by
  exact of_decide_eq_true (List.all_eq_true.mp forkDeck_checked m (List.mem_range.mpr hm))
def forkDeck_values:z1141 6=5∧z1141 279=2560:=by decide +kernel
end U3DigraphLocal
namespace OMA.S_arxiv_1806_09209.U3Foundation
open U3DigraphLocal
theorem z1060 (m:ℕ) (hm:m<512):
    Nat.card (Upper 4 (z1005 2 m))=upperCount4 m:=by
  rw [z1116 perms4_complete m hm]
  exact card_toFinset_eraseDups _
theorem z1063 (m:ℕ):
    deckKey 1 (codeD 1 perms2 z1053) (z1005 2 m)=z1141 m:=by
  unfold deckKey
  rw [deck_codeD_smallClass z1053 m]
  exact sum_toFinset_eraseDups _ _
theorem normalized_fork_zero (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=2→φ x=x):
    φ (z1005 2 6)=z1005 2 6∨φ (z1005 2 6)=z1005 2 36:=by
  obtain ⟨m,hm,hY⟩:=z1073 2 (φ (z1005 2 6)) (z1011 φ _)
  have hd:=deckKey_image φ 1 (codeD 1 perms2 z1053) (fun x hx=>by rw [hf x hx]) (z1005 2 6)
  rw [hY,z1063,z1063,forkDeck_values.1] at hd
  have hcan:=(forkDeck_candidates m hm).1 hd
  have hYcan:φ (z1005 2 6)=z1005 2 (z1013 m):=hY.trans (z1024 z1038 m)
  rcases hcan with h | h | h | h
  · have hh:=z1066 φ 4 (z1005 2 6)
    rw [hYcan,h,z1060 2 (by decide),z1060 6 (by decide),upperCount_2,upperCount_6] at hh
    omega
  · exact Or.inl (by rwa [h] at hYcan)
  · have hh:=z1066 φ 4 (z1005 2 6)
    rw [hYcan,h,z1060 12 (by decide),z1060 6 (by decide),upperCount_12,upperCount_6] at hh
    omega
  · exact Or.inr (by rwa [h] at hYcan)
theorem normalized_fork_one (φ:SubLE ≃r SubLE) (hf:∀ x,rank x=2→φ x=x):
    φ (z1005 2 279)=z1005 2 279∨φ (z1005 2 279)=z1005 2 309:=by
  obtain ⟨m,hm,hY⟩:=z1073 2 (φ (z1005 2 279)) (z1011 φ _)
  have hd:=deckKey_image φ 1 (codeD 1 perms2 z1053) (fun x hx=>by rw [hf x hx]) (z1005 2 279)
  rw [hY,z1063,z1063,forkDeck_values.2] at hd
  have hcan:=(forkDeck_candidates m hm).2 hd
  have hYcan:φ (z1005 2 279)=z1005 2 (z1013 m):=hY.trans (z1024 z1038 m)
  rcases hcan with h | h | h | h
  · have hh:=z1066 φ 4 (z1005 2 279)
    rw [hYcan,h,z1060 275 (by decide),z1060 279 (by decide),upperCount_275,upperCount_279] at hh
    omega
  · exact Or.inl (by rwa [h] at hYcan)
  · have hh:=z1066 φ 4 (z1005 2 279)
    rw [hYcan,h,z1060 285 (by decide),z1060 279 (by decide),upperCount_285,upperCount_279] at hh
    omega
  · exact Or.inr (by rwa [h] at hYcan)
end OMA.S_arxiv_1806_09209.U3Foundation
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
def reversalN (r0 r1:Bool):N:=(![1,1,boolC2 r0,boolC2 r1],1)
theorem actGraph_fork_bool (n:N) (b rev:Bool) (hp:sameP n b=1) (hq:sameQ n b=boolC2 rev):
    actGraph n (z1032 b false)=z1032 b rev:=by
  cases rev
  · have hlocal:localPerm n b b=1:=by
      have hh:localPerm n b b=homPair (sameP n b) (sameQ n b):=by cases b <;> rfl
      rw [hh,hp,hq]
      decide +kernel
    ext u v
    by_cases h:u=v
    · subst v
      exact z1058 n _ u
    · rw [z1072 n _ h,fork_loopBool,fork_loopBool,hlocal]
      exact pairType_fwd _ u v
  · exact actGraph_fork_reversal n b hp hq
theorem reversalN_local (r0 r1 a b:Bool) (t:Fin 4):
    localPerm (reversalN r0 r1) a b t=(if a=b then if (if a then r1 else r0) then flipPair t else t else t):=by
  have key:∀ r0 r1 a b:Bool,∀ t:Fin 4,
      localPerm (reversalN r0 r1) a b t=(if a=b then if (if a then r1 else r0) then flipPair t else t else t):=by
    unfold localPerm reversalN homPair bitSwap boolC2 flipPair
    decide +kernel
  exact key r0 r1 a b t
theorem reversalN_pair (r0 r1 a b:Bool) (t:Fin 4):
    actD (reversalN r0 r1) (classOf (pairGraph a b t))=classOf (pairGraph a b t):=by
  rw [actD_class,actFin_pairGraph,reversalN_local]
  cases a <;> cases b
  · cases r0
    · rfl
    · exact (z1095 false false t).symm
  · rfl
  · rfl
  · cases r1
    · rfl
    · exact (z1095 true true t).symm
theorem reversalN_fixes_two (r0 r1:Bool) (x:D) (hx:rank x≤2):
    actD (reversalN r0 r1) x=x:=by
  by_cases h1:rank x=1
  · obtain ⟨b,rfl⟩:=z1111 x h1
    exact actD_point _ _
  · have hp:=rank_pos x
    obtain ⟨a,b,t,rfl⟩:=rank_two_pair x (by omega)
    exact reversalN_pair r0 r1 a b t
theorem reversalN_fork (r0 r1 b:Bool):
    actD (reversalN r0 r1) (classOf (forkGraph b false))=
      classOf (forkGraph b (if b then r1 else r0)):=by
  rw [actD_class]
  have hh:=actGraph_fork_bool (reversalN r0 r1) b (if b then r1 else r0)
    (by cases b <;> rfl) (by cases b <;> rfl)
  exact congrArg classOf (congrArg (fun K:Digraph (Fin 3)=>(⟨2,K⟩:FinDigraph)) hh)
open U3DigraphLocal
def forkCode (b rev:Bool):ℕ:=if b then if rev then 309 else 279 else if rev then 36 else 6
def forkRawCode (b rev:Bool):ℕ:=if b then if rev then 345 else 279 else if rev then 72 else 6
theorem forkGraph_code (b rev:Bool):classOf (forkGraph b rev)=z1005 2 (forkCode b rev):=by
  have key:∀ b rev:Bool,∀ u v:Fin 3,
      (z1032 b rev).Adj u v↔(codeGraph 3 (forkRawCode b rev)).Adj u v:=by
    unfold z1032 forkRawCode codeGraph bit
    decide +kernel
  have hraw:classOf (forkGraph b rev)=z1005 2 (forkRawCode b rev):=
    (z1020 _ _).mpr ⟨Equiv.refl _,key b rev⟩
  have hcanon:∀ b rev:Bool,z1013 (forkRawCode b rev)=forkCode b rev:=by
    unfold z1013 reindex bit forkRawCode forkCode perms3
    decide +kernel
  exact hraw.trans ((z1024 z1038 _).trans
    (congrArg (z1005 2) (hcanon b rev)))
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
theorem normalize_forks (φ:SubLE ≃r SubLE) (hf:∀ x,rank x≤2→φ x=x):
    ∃ n:N,(∀ x,rank x≤2→((actRelIso n)⁻¹*φ) x=x)∧
      ((actRelIso n)⁻¹*φ) (z1005 2 6)=z1005 2 6∧
      ((actRelIso n)⁻¹*φ) (z1005 2 279)=z1005 2 279:=by
  have hf2:∀ x,rank x=2→φ x=x:=fun x hx=>hf x (by omega)
  obtain ⟨r0,h0⟩:∃ r:Bool,φ (z1005 2 6)=z1005 2 (forkCode false r):=by
    rcases normalized_fork_zero φ hf2 with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨r1,h1⟩:∃ r:Bool,φ (z1005 2 279)=z1005 2 (forkCode true r):=by
    rcases normalized_fork_one φ hf2 with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let n:=reversalN r0 r1
  have ha0:actD n (z1005 2 6)=φ (z1005 2 6):=by
    calc
      _=actD n (classOf (forkGraph false false)):=congrArg (actD n) (forkGraph_code false false).symm
      _=classOf (forkGraph false r0):=reversalN_fork r0 r1 false
      _=z1005 2 (forkCode false r0):=forkGraph_code false r0
      _=_:=h0.symm
  have ha1:actD n (z1005 2 279)=φ (z1005 2 279):=by
    calc
      _=actD n (classOf (forkGraph true false)):=congrArg (actD n) (forkGraph_code true false).symm
      _=classOf (forkGraph true r1):=reversalN_fork r0 r1 true
      _=z1005 2 (forkCode true r1):=forkGraph_code true r1
      _=_:=h1.symm
  refine ⟨n,?_,?_,?_⟩
  · intro x hx
    have hh:φ x=actD n x:=(hf x hx).trans (reversalN_fixes_two r0 r1 x hx).symm
    change (actRelIso n)⁻¹ (φ x)=x
    rw [hh]
    change (actRelIso n)⁻¹ ((actRelIso n) x)=x
    exact RelIso.inv_apply_self _ _
  · change (actRelIso n)⁻¹ (φ (z1005 2 6))=z1005 2 6
    rw [← ha0]
    change (actRelIso n)⁻¹ ((actRelIso n) (z1005 2 6))=z1005 2 6
    exact RelIso.inv_apply_self _ _
  · change (actRelIso n)⁻¹ (φ (z1005 2 279))=z1005 2 279
    rw [← ha1]
    change (actRelIso n)⁻¹ ((actRelIso n) (z1005 2 279))=z1005 2 279
    exact RelIso.inv_apply_self _ _
theorem fullAction_inN (n:N):z1041 (⟨n,1⟩:N ⋊[alpha] C2)=actRelIso n:=by
  apply RelIso.ext
  intro x
  rw [z1147]
  change actD n (if (0:ZMod 2)=0 then x else flipD x)=actD n x
  rw [if_pos rfl]
theorem small_normalizer:∀ φ:SubLE ≃r SubLE,
    ∃ g:N ⋊[alpha] C2,∀ x:D,rank x≤3→φ x=z1041 g x:=by
  intro φ
  obtain ⟨s,hs⟩:=normalize_points φ
  let ψ0:SubLE ≃r SubLE:=(z1041 s)⁻¹*φ
  obtain ⟨n0,hn0⟩:=normalize_two ψ0 hs
  let ψ1:SubLE ≃r SubLE:=(actRelIso n0)⁻¹*ψ0
  obtain ⟨n1,hn1,h6,h279⟩:=normalize_forks ψ1 hn0
  let ψ2:SubLE ≃r SubLE:=(actRelIso n1)⁻¹*ψ1
  have hsmall:∀ x:D,rank x≤3→ψ2 x=x:=by
    intro x hx
    by_cases htwo:rank x≤2
    · exact hn1 x htwo
    · exact normalized_fixes_three ψ2 (fun y hy=>hn1 y (by omega)) h6 h279 x (by omega)
  let g:N ⋊[alpha] C2:=s*(⟨n0,1⟩:N ⋊[alpha] C2)*(⟨n1,1⟩:N ⋊[alpha] C2)
  refine ⟨g,?_⟩
  intro x hx
  have hh:=hsmall x hx
  change (actRelIso n1)⁻¹ ((actRelIso n0)⁻¹ ((z1041 s)⁻¹ (φ x)))=x at hh
  have hh':=congrArg (fun y=>z1041 s ((actRelIso n0) ((actRelIso n1) y))) hh
  have hφ:φ x=z1041 s ((actRelIso n0) ((actRelIso n1) x)):=by
    simpa only [RelIso.apply_inv_self] using hh'
  have hg:z1041 g=z1041 s*actRelIso n0*actRelIso n1:=by
    rw [show g=s*(⟨n0,1⟩:N ⋊[alpha] C2)*(⟨n1,1⟩:N ⋊[alpha] C2) from rfl,map_mul,map_mul,fullAction_inN,fullAction_inN]
  rw [hg]
  exact hφ
end OMA.S_arxiv_1806_09209.U3Action
namespace OMA.S_arxiv_1806_09209.U3Action
open U3Foundation
def SmallNormalizer:Prop:=∀ φ:SubLE ≃r SubLE,
  ∃ g:N ⋊[alpha] C2,∀ x:D,rank x≤3→φ x=z1041 g x
def KernelRigidity:Prop:=∀ φ:SubLE ≃r SubLE,
  (∀ x:D,rank x≤3→φ x=x)→φ=1
theorem z1102 (hsmall:SmallNormalizer) (hkernel:KernelRigidity):
    Function.Surjective z1041:=by
  intro φ
  obtain ⟨g,hg⟩:=hsmall φ
  let ψ:SubLE ≃r SubLE:=(z1041 g)⁻¹*φ
  have hfix:∀ x:D,rank x≤3→ψ x=x:=by
    intro x hx
    change (z1041 g)⁻¹ (φ x)=x
    rw [hg x hx]
    exact RelIso.inv_apply_self _ _
  have hψ:ψ=1:=hkernel ψ hfix
  have hh:=congrArg (fun e:SubLE ≃r SubLE=>z1041 g*e) hψ
  have hφ:φ=z1041 g:=by simpa only [ψ,mul_assoc,mul_inv_cancel_left,mul_one] using hh
  exact ⟨g,hφ.symm⟩
theorem root_of_normalization_and_kernel (hsmall:SmallNormalizer) (hkernel:KernelRigidity):
    Nonempty ((SubLE ≃r SubLE) ≃* (N ⋊[alpha] C2)):=
  ⟨(MulEquiv.ofBijective z1041 ⟨fullAction_injective,
    z1102 hsmall hkernel⟩).symm⟩
end OMA.S_arxiv_1806_09209.U3Action
open OMA.S_arxiv_1806_09209
theorem OMA.solution:type_of% @OMA.S_arxiv_1806_09209.main:=by
  exact U3Action.root_of_normalization_and_kernel U3Action.small_normalizer U3Foundation.normalized_rigid
