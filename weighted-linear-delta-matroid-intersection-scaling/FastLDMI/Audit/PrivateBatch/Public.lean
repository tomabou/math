import FastLDMI.Audit.PrivateBatch.Compiled
import FastLDMI.Audit.PrivateBatch.Gain
import FastLDMI.Audit.PrivateBatch.OnTape

/-! # Exact accounting for every installed marked batch -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.PrivateBatch
open Global Global.Concrete Numeric Numeric.Dynamic CellOrigin Subcalls
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500

open Reduction.Physical (labels Costs)
open Blocking.Tree.BandInput.Swift (Reader)
variable {ω : Reader} {q : TS2.Plant.Code} {valid : q.Valid} (a : Settings ω q valid)
    (K : Type) [Field K] [DecidableEq K] (n x y : ℕ)


abbrev axis (n x y : ℕ) := both (rows (labels n x y)) (labels n x y)

def issued := worker (K:=K) (a.val.fill ω q valid)
    (shape _ (prepareDims_chosen a.property.positive n x y))
    (largeLimit (size (labels n x y)))

def previous := original (K:=K) (handler (a.val.fill ω q valid)
    (shape _ (prepareDims_chosen a.property.positive n x y))
    (largeLimit (size (labels n x y))))

/-- The recorded blocks do not overlap, even for repeated identical requests. -/
theorem layout {w : Costs n x y} {p r : Main n x y K}
    {j : List (Call n x y K)} {l : Tape} (z : execute a K n x y w p r j l) :
    Layout (issued a K n x y) j l :=
  batch_layout _ a.property _ _ _ z

theorem prices (z : Call n x y K) :
    let d := axis n x y
    let u := issued a K n x y z
    let p := previous a K n x y z
    let δ := difference a K n x y z
    u.val = p.val ∧ u.time + δ = p.time ∧
      29 ≤ δ ∧ ∃ (s : Site _ K) (l r : List Isolated.Piece),
        u.items = l ++ (s.segment d).items ++ r ∧
        δ + (8*d.len + 3) = 4*d.len^2 + 5*apart d (s.rowMap d) := by
  have ok : Found (axis n x y) K (issued a K n x y z) (previous a K n x y z) := by
    unfold issued worker previous original handler Summit.handler
    exact at_pivot _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have e := ok.disclose (Isolated.dimension _ _ le_rfl)
  have t : (issued a K n x y z).time < (previous a K n x y z).time :=
    Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le (by decide : 0 < 29) e.1)
  exact ⟨ok.1,Nat.add_sub_of_le t.le,e⟩

theorem lower (j : List (Call n x y K)) :
    29*j.length ≤ saved (difference a K n x y) j := by
  induction j with
  | nil => simp [saved]
  | cons z j ih =>
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact Nat.add_le_add (prices a K n x y z).2.2.1 ih

/-- Expose the exact contiguous sweep and its two copy loops in the full
batch tape, with the difference formula computed for that very sweep. -/
theorem occurrence {w : Costs n x y} {p r : Main n x y K}
    {j : List (Call n x y K)} {l : Tape} (z : execute a K n x y w p r j l)
    {o : Call n x y K} (mem : o ∈ j) :
    let d := axis n x y
    ∃ (s : Site _ K) (u v : Tape),
      l = u ++ (s.segment d).items.map item ++ v ∧
      difference a K n x y o + (8*d.len+3) = 4*d.len^2 + 5*apart d (s.rowMap d) := by
  obtain ⟨L,R,t⟩ := (layout a K n x y z).interval mem
  obtain ⟨s,L',R',e,g⟩ := (prices a K n x y o).2.2.2
  refine ⟨s,L ++ L'.map item,R'.map item ++ R,?_,g⟩
  rw [t,e]
  simp only [List.map_append,List.append_assoc]

/-- Every successful call of the installed procedure admits a single
realization with private scratch. Its true tape already covers every
physical exchange, while the retained difference accounts for all savings. -/
theorem realized {w : Costs n x y} {p r : Main n x y K} {t : ℕ}
    (z : ((compiled a).selected K n x y).high.batch w p r t) :
    ∃ j l, execute a K n x y w p r j l ∧
      Layout (issued a K n x y) j l ∧
      (j.map fun i => (issued a K n x y i).time).sum ≤ elapsed l ∧
      elapsed l + saved (difference a K n x y) j = t ∧ elapsed l + 29*j.length ≤ t ∧
      ∀ r' j' l', execute a K n x y w p r' j' l' → r' = r ∧ j' = j ∧ l' = l := by
  obtain ⟨j,l,u,h⟩ := (exact_clock a K n x y w p r t).mp z
  have b := layout a K n x y u
  exact ⟨j,l,u,b,b.covered,h,(Nat.add_le_add_left (lower a K n x y j) _).trans_eq h,
    fun _ _ _ e => determined a K n x y w e u⟩


end
end FastLDMI.Audit.PrivateBatch
