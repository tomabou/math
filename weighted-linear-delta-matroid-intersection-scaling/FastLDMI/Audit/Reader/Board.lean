import FastLDMI.Audit.Reader.Trial

/-! The command arguments for the chart pass. The two orders denote
bounded index loops with the lengths in the header. Copies, serial and
stamp are accessors, not newly materialized arrays. Copying the entry
point and its argument references is charged here. Calls of those
accessors belong to the measured chart operation. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift.Wrapper
open Lite Wire.Tagged

set_option synthInstance.maxSize 2600

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}
    {v : Face d D K} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}

abbrev Board (d : Curve.Sizes) (K : Type) [Field K] := Scalar.Zone (Index d) (Label d) K

def board (v : Face d D K) (k : Loaded d K) : Straight (Board d K) :=
  let a := relay .rowOrder (numericOrder d.capacity)
  let b := relay .slotOrder (Bank.order (Fintype.card (Index d)) (Fuel.store d.capacity))
  let c := relay .empty (∅ : SetOf d)
  let f := relay .color v.color
  let r := relay .ord k.ord
  let w := relay .machine (Machine.mk a.val b.val c.val f.val r.val)
  let t := read .codes k.codes
  let cp := relay .copies (fun i => (t.val i).2.1)
  let sn := relay .numbers (Bank.numbers (Fintype.card (Index d)) (Fuel.store d.capacity))
  let p := relay .ports (Ports.mk cp.val sn.val)
  let j := relay .stamp (Bank.stampAt (Fintype.card (Index d)) (Fuel.store d.capacity))
  let live := relay .live v.live
  let src := relay .source v.sources
  let cold := relay .empty (∅ : SetOf d)
  let z := relay .zeros (0 : Index d → Index d → K)
  let y := relay .resident (Scalar.Backend.resident (A:=z.val))
  let g := relay .flag true
  let o : Board d K := ⟨w.val,live.val,src.val,cold.val,z.val,y.val,g.val,p.val,j.val,
    serial_stable _ _,stamp_stable _ _⟩
  ⟨o,a.text ++ b.text ++ c.text ++ f.text ++ r.text ++ w.text ++ t.text ++
    cp.text ++ sn.text ++ p.text ++ j.text ++ live.text ++ src.text ++
    cold.text ++ z.text ++ y.text ++ g.text ++ [.put .zone]⟩

omit [DecidableEq K] in
theorem board_value (v : Face d D K) (k : Loaded d K) :
    (board v k).val = v.entry k := rfl

omit [DecidableEq K] in
theorem board_time (v : Face d D K) (k : Loaded d K) (b : Stage → ℕ) :
    clock b (board v k).text = 34 := by
  simp [board,read,relay,clock,actual]

omit [DecidableEq K] in
theorem board_calls (v : Face d D K) (k : Loaded d K) :
    calls (board v k).text = [] := by
  simp [board,read,relay,calls]

def tags (d : Curve.Sizes) (K : Type) [Field K] :
    Straight (Rows (Index d) (Address (Index d) K)) :=
  let z := relay .blank (addresses (Index d) K).zero
  let a := relay .delayed (addresses (Index d) K).matrix
  ⟨⟨z.val,a.val⟩,z.text ++ a.text ++ [.put .tags]⟩

omit [DecidableEq K] in
theorem tags_value (d : Curve.Sizes) :
    (tags d K).val = addresses (Index d) K := rfl

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
