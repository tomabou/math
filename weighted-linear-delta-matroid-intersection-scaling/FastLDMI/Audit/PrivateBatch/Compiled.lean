import FastLDMI.Audit.PrivateBatch.Mounted
import FastLDMI.Execution.Subcall.Book

/-! # Public parameters and the actual recursive source -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.PrivateBatch
open Global Numeric Numeric.Dynamic CellOrigin
noncomputable section

set_option maxHeartbeats 500000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
section Internal
variable {I K : Type} {m i n N u b : ℕ} [Field K] [DecidableEq K]
  {data : Label m i}

open Concrete Tier.Emit


variable {g : Hardware} (v : g.Valid) (h : Geometry m i N u data) (α : Fin i → ℤ)

def recursive : Finder.Tied.Source K :=
  source v (N:=N) (fun n _ => Concrete.build v K n)

omit [Field K] [DecidableEq K] in
private theorem reclaim (r : Batch m i K) (δ : Offers m i K → ℕ)
    {p q : Bank m i K} (eq : p = q) {e : Subcalls.Book p = Subcalls.Book q}
    {b : Subcalls.Book q}
    (t : Aligned δ r (b.upper.batch α).code.run) :
    Aligned δ r ((e.mpr b).upper.batch α).code.run := by
  subst q
  exact t

theorem installed (P : Global.Program) (z : Margin.Settings) :
    Aligned (margin g h (largeLimit N)) (batch g v h (recursive (K:=K) (N:=N) v) α)
      ((Subcalls.Book.installed (K:=K) v P h z).upper.batch α).code.run := by
  unfold Subcalls.Book.installed
  refine reclaim α _ _ ?_ (reclaim α _ _ ?_ ?_)
  · rw [Concrete.build]
  · rw [Nat.strongRecOn_eq]
  · exact batch_correct g v h (recursive (K:=K) (N:=N) v) α

end Internal
open Concrete
open Reduction.Physical (labels Costs)
open Blocking.Tree.BandInput.Swift (Reader)
variable {ω : Reader} {q : TS2.Plant.Code} {valid : q.Valid} (a : Settings ω q valid)
    (K : Type) [Field K] [DecidableEq K] (n x y : ℕ)

abbrev Main (n x y : ℕ) (K : Type) :=
  Bundle (rows (labels n x y)) (labels n x y) K

abbrev Call (n x y : ℕ) (K : Type) :=
  Offers (rows (labels n x y)) (labels n x y) K

def execute (w : Costs n x y) : Program (Call n x y K) (Main n x y K) (Main n x y K) :=
  let z := a.val.fill ω q valid
  let b := shape _ (prepareDims_chosen a.property.positive n x y)
  batch z a.property b (recursive (K:=K) (N:=size (labels n x y)) a.property) w

/-- A proof-side difference between two fixed implementations.
The executable relation above is independent of it. -/
def difference : Call n x y K → ℕ :=
  margin (a.val.fill ω q valid) (shape _ (prepareDims_chosen a.property.positive n x y))
    (largeLimit (size (labels n x y)))

theorem aligned (w : Costs n x y) :
    Aligned (difference a K n x y) (execute a K n x y w)
      ((Subcalls.Book.compiledBook a K n x y).upper.batch w).code.run :=
  installed a.property _ w (compiled a) _

theorem exact_clock (w : Costs n x y) (p r : Main n x y K) (t : ℕ) :
    ((compiled a).selected K n x y).high.batch w p r t ↔
      ∃ j l, execute a K n x y w p r j l ∧
        Subcalls.elapsed l + saved (difference a K n x y) j = t :=
  (aligned a K n x y w).exact ((Subcalls.Book.compiledBook a K n x y).upper.batch w).correct
    p r t

/-- The request list and the tape cannot vary while retaining the same input. -/
theorem determined (w : Costs n x y) :
    Single (execute a K n x y w) :=
  (aligned a K n x y w).single


end
end FastLDMI.Audit.PrivateBatch
