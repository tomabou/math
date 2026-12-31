import NR53.RivalWalk
import NR53.SoloBill

/-! Smallest endpoint bound sufficient for every ledger witness of the actual
run. The bound is used only in the proof and never passed to the algorithm. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Route
open Finset
variable {F : Type} [Field F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*} {f : Service F}

def FitsRun (f : Service F) (x : Input F) (u : Answer) (L R : ℕ) : Prop :=
  let z := path f x u L x.rows
  ∀ q t, Stage (f.capacity x.rows) x u L x.rows z q t →
    Tour x.matrix (pairsAt x u) R (f.capacity x.rows) (pairsAt x u) (unitsAt x u)
      (pairsAt x z.2.1) (unitsAt x z.2.1) q t

def reachBill (f : Service F) (x : Input F) (u : Answer) (L : ℕ) :=
  sInf {R | FitsRun f x u L R}

theorem fits_given (f : Service F) (x : Input F) (u : Answer) (L : ℕ) :
    FitsRun f x u L L := fun _ _ h => h.tour

theorem fits_min (f : Service F) (x : Input F) (u : Answer) (L : ℕ) :
    FitsRun f x u L (reachBill f x u L) :=
  Nat.sInf_mem (s:={R | FitsRun f x u L R}) ⟨_,fits_given f x u L⟩

theorem reach_le (f : Service F) (x : Input F) (u : Answer) (L : ℕ) :
    reachBill f x u L ≤ L :=
  Nat.sInf_le (s:={R | FitsRun f x u L R}) (fits_given f x u L)

end NR53.Ordinary.Route
