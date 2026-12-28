import GMP.Near.Tier.Support
import GMP.Console.Focus
import GMP.Console.Thick
import GMP.Panels.Thick.Signed
import GMP.Panels.Thick.Transparent
import GMP.Quick.Fast

/-!
# Shared data for the non-tiny direct queries

The dynamic coordinates and current rank reader are each accessed through
an ownership-preserving focus. A scalar register supplies the two upper
faces of the current query. The guard is fixed throughout an epoch and
need only cover the still pending rows.
-/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


structure Inputs (E : Type) {W Z : Type} (F : Thick.Device W Z) where
  day : Focus E (ShelfDay W F.D F.Y)
  quick : Focus E Tour.Quick.State
  source : E → ℕ × Plugs.Record
  source_ok : View Bit source
  issue : E → Tier.Request
  issue_ok : View Bit issue
  guard : E × ℕ → Bool
  guardCode : Formula Bit guard

structure Present (i : Inputs E F) (Q : Bins.Snapshot E) (n m : ℕ) (R : Record)
    (z : ShelfDay W F.D F.Y) (q : Tour.Quick.State) (g : ℕ → Bool) : Prop where
  source : ∀ e, Q.valid e → i.source e = (n,R)
  day : ∀ e, Q.valid e → (i.day.split e).2 = z
  quick : ∀ e, Q.valid e → (i.quick.split e).2 = q
  guard : ∀ e, Q.valid e → ∀ j < numRows n m, i.guard (e,j) = g j

end GMP.Near.Vista
