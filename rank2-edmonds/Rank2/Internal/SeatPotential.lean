import Rank2.Internal.SeatLevels

/-! Computing the exact potential used in the promote-or-replace
branch. Tree indices are enumerated in any order. The contribution of the number of trees
is accumulated by counting the tree indices once each. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History.Meter
open Internal Forest
open scoped Classical
variable {m p b k i w : ℕ} {I : Type} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {W : Wire} {x : W K}

def twice (p : Code W Index) := Code.plus p p

theorem twice_ok {p : Code W Index} (hp : Cost g p x i w 0) :
    Cost g (twice p) x (2*i) (2*w+1) 0 := by
  rw [two_mul,twice]
  exact (hp.plus hp).weaken (by omega) le_rfl

def missing (a : Support m) : Code W Index := .minus (.number m) (tally a)

theorem missing_ok (g : Gauge K) (x : W K) (a : Support m) :
    Cost g (missing a) x (m-count a) (4*m+3) 0 :=
  ((Cost.number _ _ _).minus (count_ok g x a)).weaken (by omega) le_rfl

def trees (Y : Memory m p) : Code W Index :=
  total fun _ : Y.nodes => .number 1

theorem trees_ok (g : Gauge K) (x : W K) (Y : Memory m p) :
    Cost g (trees Y) x (Fintype.card Y.nodes) (2*Fintype.card Y.nodes+1) 0 := by
  have ht := total_ok (r:=fun _ : Y.nodes => 1)
    (fun _ : Y.nodes => Cost.number g x 1)
  simpa [trees,mul_comm] using ht

def primary (Y : Memory m p) : Code W Index :=
  .plus (.plus (.plus (twice (twice (missing Y.forest.active)))
    (twice (trees Y))) (tally Y.forest.selected))
    (missing Y.frozen)

theorem primary_ok (g : Gauge K) (x : W K) (Y : Memory m p) :
    Cost g (primary Y) x (Charge.potential (Y.cover.counts Y.frozen)) (28*m+25) 0 := by
  have ha := twice_ok (twice_ok (missing_ok g x Y.forest.active))
  rw [← mul_assoc,show (2:ℕ)*2 = 4 by decide] at ha
  have ht := twice_ok (trees_ok g x Y)
  have hc := tally_ok g x Y.forest.selected
  have hf := missing_ok g x Y.frozen
  have hn := Y.cover.bound.trans (Charge.count_le _)
  exact (((ha.plus ht).plus hc).plus hf).weaken (by omega) le_rfl

def potential (Y : Memory m p) : Code W Index := .plus (primary Y) (layers Y)

def bill (m : ℕ) := 10*m^2 + 32*m + 29

theorem potential_ok (g : Gauge K) (x : W K) (Y : Memory m p) :
    Cost g (potential Y) x Y.potential (bill m) 0 :=
  ((primary_ok g x Y).plus (layers_ok g x Y)).weaken (by unfold bill;omega) le_rfl

end Rank2.Local.History.Meter
