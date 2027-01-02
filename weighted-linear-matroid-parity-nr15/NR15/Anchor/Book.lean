import NR15.Anchor.Seat
import NR15.Flag.GangView
import NR15.Tier.KuDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks


open NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Root.Solo.Direct NR15.Stairs.Gangway
variable {x out : Storage F}

def storage (y : Bunch F) (b : Port.Book F) : Storage F := (y,b.1.1,b.2.2)
def recover (t : Stage F) (b : Port.Book F) (x : Storage F) : Port.Book F :=
  rebook t.rows x.1 b x.2.1 x.2.2.1 x.2.2.2

def panel (V : t.Snapshot) (J : Selection t.pairs) (S : Selection t.rows)
    (Z : Selection t.pairs) : t.Snapshot := { V with chosen := J, live := S, marks := Z }


variable [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}

theorem refresh (v : Crew h i clocks task A (markedCost t.charge Z)
      (Port.view t b).dual J S x.1 x.2.2.2)
    (s : S ⊆ (Port.view t b).live) (u : (Port.view t b).live ⊆ S₀)
    (j : oldMark t.pairs x.2.1 = J) (e : oldMark t.pairs x.2.2.1 = Z) :
    Port.view t (recover t b x) = panel (t:=t) (Port.view t b) J S Z :=
  rebook_correct (L:=b) (X:=panel (t:=t) (Port.view t b) J S Z) v s u j e rfl rfl

theorem install (v : Settled h i clocks task A (markedCost t.charge Z)
      (Port.view t b).dual J S x.1 x.2.2.2
      (Nested.account (markedCost t.charge Z) (Port.view t b).dual K S 0))
    (e : Port.view t (recover t b x) = panel (t:=t) (Port.view t b) J S Z) :
    Seat t h i clocks task x.1 (recover t b x) K := by
  unfold Seat
  rw [e]
  exact v


end NR15.Anchor
