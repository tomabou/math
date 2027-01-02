import NR15.Flag.Weave
/-! Old closed labels do not reappear. A future preloaded label
is disjoint from all preceding writes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Weave
open NR53 NR15.Run NR15.Flag.Numerical NR15.Flag.Ordered Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Crossing NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)} {X : Mem Bundle.Packet} {z w : Mem ℕ}


def closed (X : Mem Bundle.Packet) (c : Bool) (t : ℕ) :=
  support (X t) c \ support (X (t+1)) c

def fresh (X : Mem Bundle.Packet) (c : Bool) (t : ℕ) :=
  support (X (t+1)) c \ support (X t) c

variable (a : Track d c n X z w)
include a
namespace Track

theorem prior (h : i < n) (m : j ∈ support (X (i+1)) c) (l : j < z i) :
    j ∈ support (X i) c := (a.step i h).pass.before _ ((a.step i h).pass.retain _ m l)

theorem before (h : i ≤ k) (e : k ≤ n) (m : j ∈ support (X k) c) (l : j < z i) :
    j ∈ support (X i) c := by
  induction k, h using Nat.le_induction with
  | base => exact m
  | succ k h ih =>
    exact ih (by omega) (a.prior e m (l.trans_le (a.rising h (by omega))))

theorem spent (h : i < k) (e : k ≤ n) :
    Disjoint (support (X k) c) (closed X c i) := by
  refine Set.disjoint_left.mpr ?_
  intro j b m
  have l := a.old _ (show i ≤ n by omega) j m.1
  exact m.2 (a.before h e b (l.trans_le (a.up _ (by omega))))

theorem reserved (h : i ≤ k) (e : k < n) :
    Disjoint (support (X i) c) (fresh X c k) := by
  refine Set.disjoint_left.mpr ?_
  intro j b m
  have l := a.old _ (show i ≤ n by omega) j b
  exact m.2 (a.prior e m.1 (l.trans_le (a.rising h e.le)))

theorem initial_count (h : i ≤ k) (e : k ≤ n) :
    #(pool (X k) c) ≤ limit X c w i (k-i) := by
  induction k, h using Nat.le_induction with
  | base => simp [limit]
  | succ k h ih =>
    have l : pool (X (k+1)) c ⊆ pool (X k) c ∪ Bundle.fresh (X (k+1)) c (z k) := by
      intro j m
      by_cases t : j < z k
      · exact mem_union_left _ (a.prior e m t)
      exact mem_union_right _ (mem_filter.mpr ⟨m,le_of_not_gt t⟩)
    rw [limit,show k+1-i=k-i+1 by omega,sum_range_succ,← add_assoc,Nat.add_sub_of_le h]
    exact (card_le_card l).trans ((card_union_le ..).trans
      (Nat.add_le_add (ih (by omega)) (a.step _ e).bill.made))

end Track
end NR15.Flag.Aux.Weave

