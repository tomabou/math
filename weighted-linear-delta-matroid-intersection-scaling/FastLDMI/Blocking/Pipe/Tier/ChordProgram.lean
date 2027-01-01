import FastLDMI.Blocking.Pipe.Tier.ChordRestore

/-! # A physical decoder for sparse bands -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift
open Scalar.Lite

set_option synthInstance.maxSize 2500

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K} {b : Plot d D K}
    {out : z.Log y.live}


/-- Access to the next path vector can always use the original
factor list and the row and column ports. -/
theorem read_raw (z : BandInput d V W D K) (j i : Index d) :
    Chord.inspect z.table.pending.length (z.raw j) i =
      Chord.delayed z.table z.lens.rows (z.lens.cols j) i :=
  Chord.inspect_delayed ..

def recoverChart (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (z : BandInput d V W D K) (y : Prepared d D K) (b : Plot d D K) :
    Result (Display d D K) :=
  let p := lengthRun z.table.pending
  let q := Chord.reconstruct (rowRoom h short) p.value z.raw y.ordinary y.color b
  ⟨⟨q.value.1,q.value.2⟩,fields 10 + fields 7 + fields 3 + callWith 1 +
    p.cost + callWith 6 + q.cost + fields 2 + produce 2⟩

/-- The shape proofs are compile-time conditions on the address space.
For each shape and input the result is exactly that of the single
recursive evaluation above. -/
def decoder : Decoder where
  run {d} {_} {_} {_} {_} _ _ z y b u := ∃ (h : Curve.Balanced d) (l : d.levels*d.levels ≤ d.side),
    u = recoverChart h l z y b

theorem decoder_unique {u v : Result (Display d D K)}
    (e : decoder.run z y b u) (f : decoder.run z y b v) : u = v := by
  obtain ⟨_,_,rfl⟩ := e
  obtain ⟨_,_,rfl⟩ := f
  rfl

end BandInput.Swift

end
end FastLDMI.Blocking.Tree
