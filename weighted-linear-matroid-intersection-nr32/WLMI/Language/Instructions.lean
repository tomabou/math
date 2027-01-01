import WLMI.Language.Skeleton

/-!
# Semantics of a single instruction after type erasure
Handle selectors are totalized on malformed input. The simulation proof
uses only the equations for well-formed inputs.
-/
noncomputable section
namespace WLMI.Twin
variable {K : Type u}

namespace Value

def fst : Value K → Value K
  | .prod x _ => x
  | _ => .unit
def snd : Value K → Value K
  | .prod _ y => y
  | _ => .unit
def natural : Value K → ℕ
  | .nat x => x
  | _ => 0
def integer : Value K → ℤ
  | .int x => x
  | _ => 0
def weight : Value K → ℝ
  | .real x => x
  | _ => 0
def flag : Value K → Bool
  | .bit x => x
  | _ => false
def scalar [Zero K] : Value K → K
  | .field x => x
  | _ => 0
def items : Value K → List (Value K)
  | .stack xs => xs
  | _ => []
def read (i : ℕ) : Value K → Value K
  | .array (n:=n) a => if h : i < n then a ⟨i,h⟩ else .unit
  | _ => .unit

def out : Value K → Value K ⊕ Value K
  | .left x => .inl x
  | .right x => .inr x
  | _ => .inl .unit

def maybe : Value K → Option (Value K)
  | .full x => some x
  | _ => none

def ofOption : Option (Value K) → Value K
  | some x => .full x
  | none => .empty

def pop : List (Value K) → Value K
  | [] => .empty
  | a::s => .full (.prod a (.stack s))

end Value

namespace Instruction

def ticks : Instruction → ℕ
  | .separate .. | .pop | .push | .kinv | .rinv | .inside _ | .combine .. => 2
  | _ => 1

variable [Field K] [DecidableEq K]

def apply (i : Instruction) (x : Value K) : Value K :=
  match i with
  | .copy => x
  | .fst => x.fst
  | .snd => x.snd
  | .nil => .empty
  | .some => .full x
  | .left => .left x
  | .right => .right x
  | .emptyList => .stack []
  | .push => .stack (x.fst::x.snd.items)
  | .pop => Value.pop x.items
  | .read _ => x.fst.read x.snd.natural
  | .colors _ | .entries _ | .val _ | .front .. | .pack | .unpack => x
  | .len n => .nat n
  | .feq _ | .neq => .bit (decide (x.fst.natural = x.snd.natural))
  | .fle _ | .nle => .bit (decide (x.fst.natural ≤ x.snd.natural))
  | .index _ j => .nat j
  | .inside n => if x.natural < n then .full x else .empty
  | .back m _ => .nat (m+x.natural)
  | .separate m _ =>
    if x.natural < m then .left x else .right (.nat (x.natural-m))
  | .combine _ n => .nat (x.snd.natural + n * x.fst.natural)
  | .quotient _ n => .nat (x.natural / n)
  | .rem _ n => .nat (x.natural % n)
  | .nzero => .nat 0
  | .oneNat => .nat 1
  | .izero => .int 0
  | .ionem => .int (-1)
  | .zero => .real 0
  | .one => .real 1
  | .yes => .bit true
  | .no => .bit false
  | .nadd => .nat (x.fst.natural + x.snd.natural)
  | .nmul => .nat (x.fst.natural * x.snd.natural)
  | .ndiv => .nat (x.fst.natural / x.snd.natural)
  | .nmod => .nat (x.fst.natural % x.snd.natural)
  | .nsub => .nat (x.fst.natural - x.snd.natural)
  | .iadd => .int (x.fst.integer + x.snd.integer)
  | .isub => .int (x.fst.integer - x.snd.integer)
  | .ile => .bit (decide (x.fst.integer ≤ x.snd.integer))
  | .add => .real (x.fst.weight + x.snd.weight)
  | .sub => .real (x.fst.weight - x.snd.weight)
  | .rtimes => .real (x.fst.weight * x.snd.weight)
  | .rinv => .real x.weight⁻¹
  | .le => .bit (decide (x.fst.weight ≤ x.snd.weight))
  | .lt => .bit (decide (x.fst.weight < x.snd.weight))
  | .kzero => .field 0
  | .kone => .field 1
  | .kadd => .field (x.fst.scalar + x.snd.scalar)
  | .ksub => .field (x.fst.scalar - x.snd.scalar)
  | .kmul => .field (x.fst.scalar * x.snd.scalar)
  | .kinv => .field x.scalar⁻¹
  | .test => .bit (decide (x.scalar = 0))

end Instruction
end WLMI.Twin
