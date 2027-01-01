import FastLDMI.Audit.OverlaySteps.Passing
import FastLDMI.HI.Code.Initial

/-! Construct the initial physical table from scalar reads of the
input. The stamp array shares the already paid initial zero vector. -/
namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Format
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
local notation "W" => V T I R
local notation "U" => Axes T I
local notation "J" => Mat U K
set_option maxHeartbeats 500000

namespace Realize

def physical : Realize (direct W) (direct (Option U)) (physicalIndex z K) := by
  let x := input z K (direct W)
  let root := (right z K (direct W) (direct T)).inL (I ⊕ I)
  let pair := direct ((I ⊕ R) ⊕ (I ⊕ R))
  let ix := right z K (direct W) pair
  let half := right z K ((direct W).pair pair) (direct (I ⊕ R))
  let a := ((direct W).pair pair).pair (direct (I ⊕ R))
  let i := right z K a (direct I)
  let l := ((i.inL I).inR T).someOf
  let r := ((i.inR I).inR T).someOf
  let empty := noneOf z K (a.pair (direct R)) U
  let choice := ix.sumCases (half.sumCases l empty) (half.sumCases r empty)
  let out := x.sumCases root.someOf choice
  exact (out.cap (m := 100) (of_decide_eq_true rfl)).cast (u := HI.forget)
    (by rintro (_|((_|_)|(_|_))) <;> rfl)

def first {A B : Type} {a : Format A} {b : Format B} {n : ℕ} {f : A → B}
    {e : Cell z K f n} (P : Realize a b e) (C : Type) :
    Realize (a.pair (direct C)) b (e.first C) := (left z K a (direct C)).seq P

def load : Realize (((direct J).pair (direct W)).pair (direct W)) (direct K)
    (loadEntry z K) := by
  let base := ((direct J).pair (direct W)).pair (direct W)
  let p := input z K base
  let x := p.fst.snd.seq (physical z K)
  let y := p.snd.seq (physical z K)
  let i := right z K base (direct U)
  let j := right z K (base.pair (direct U)) (direct U)
  let arg := (first z K (first z K p.fst.fst U) U).pair ((first z K i U).pair j)
  let read : Realize ((direct J).pair ((direct U).pair (direct U))) (direct K)
      (Cell.op (z := z) (K := K) .physical) :=
    ⟨fun s => ⟨(s.1 s.2.1) s.2.2,[.read,.read]⟩,fun _ => rfl,fun _ => rfl⟩
  let body := (first z K y U).opts (zero z K (base.pair (direct U))) (arg.seq read)
  exact ((x.opts (zero z K base) body).cap (m := 400) (of_decide_eq_true rfl)).cast
    (u := fun p : (J × W) × W => initializeTable p.1.1 p.1.2 p.2)
    (by intro a; simp only [id_eq, initializeTable]; cases forget a.1.2 <;> cases forget a.2 <;> rfl)

end Realize
end FastLDMI.Audit.OverlaySteps
