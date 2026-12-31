import Rank2.OnlineFrame.Desk
import Rank2.OnlineFrame.Exchange

/-! Materialize the three variable-length ranges of a nonempty panel.
The old owner bit decides survival, including the case of a new pivot
carried by a vertex outside its donor. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

variable [Address I] [Address J] [Address T]

structure Offices (s : Turn I J T) where
  all : Desk s.Next
  added : Desk s.Added
  fresh : Desk s.Fresh

def added (s : Turn I J T) (i : J) := s.old i = false ∧ s.now i = true
def fresh (s : Turn I J T) (i : s.Next) := i ∉ Set.range s.keep

instance : DecidablePred (fresh s) := fun i =>
  decidable_of_iff (fromOld s i ≠ true) (not_congr (old_iff s i).symm)
instance : DecidablePred (added s) := fun i => by
  unfold added
  infer_instance

variable [Listing I] [Listing J] [Listing T]

def offices (q : Range s.Next) : Run (Offices s) :=
  let d := identify q
  let a := typed (added s)
  letI := q.listing
  let v := typed (fresh s)
  .step ⟨d.val,a.val,v.val⟩ (d.work+a.work+v.work+32)

variable [Fintype I] [Fintype J] [Fintype T]

omit [Listing I] [Listing T] in
theorem offices_cost (q : Range s.Next) (n : ℕ)
    (hf : Listing.fee J ≤ 40) (hn : Fintype.card s.Next ≤ n) (hs : Address.span s.Next ≤ n)
    (hj : Fintype.card J ≤ n) (ht : Address.span J ≤ n) :
    (offices s q).work ≤ 45000*limit n*(n+1) ∧ (offices s q).peak = 0 := by
  let _ := q.listing
  have hu := identify_cost q
  have hx := (typed_cost (added s) hf hj ht).1
  have hv := (typed_cost (fresh s) (show 1 ≤ 40 by decide) hn hs).1
  have h₀ := Nat.mul_le_mul_right (n+1) (show 1 ≤ limit n by unfold limit;omega)
  refine ⟨?_,rfl⟩
  change (identify q).work+(typed (added s)).work+(typed (fresh s)).work+32 ≤ _
  rw [Nat.mul_assoc] at hx hv ⊢
  omega
end Rank2.OnlineFrame
