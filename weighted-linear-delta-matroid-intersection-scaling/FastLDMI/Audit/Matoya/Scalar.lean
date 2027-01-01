import LDMI.Events

/-!
# Single operations of the two outer reductions

This vocabulary records scalar arithmetic operands. There is no
rational slot, field order, inversion, halving, predicate callback or
comparison on a pair of arrays in the vocabulary. The single array
accesses carry their actual offsets. `word` denotes an index or a bit,
and `move`, `project`, `tag` and `alias` act on single handles.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

inductive Signed where
  | zero
  | plus (a b : ℤ)
  | minus (a b : ℤ)

def Signed.out : Signed → ℤ
  | .zero => 0
  | .plus a b => a+b
  | .minus a b => a-b

def Signed.event : Signed → Event
  | .zero => .wzero
  | .plus _ _ => .plus
  | .minus _ _ => .minus

def Signed.fits (L : ℕ) : Signed → Prop
  | .zero => True
  | .plus a b => a.natAbs ≤ L ∧ b.natAbs ≤ L ∧ (a+b).natAbs ≤ L
  | .minus a b => a.natAbs ≤ L ∧ b.natAbs ≤ L ∧ (a-b).natAbs ≤ L

inductive Step (K : Type) where
  | fzero | fone | add (a b : K) | sub (a b : K) | mul (a b : K) | isZero (a : K)
  | signed (op : Signed)
  | le (a b : ℤ)
  | bit (b : Bool)
  | izero | next (a : ℕ) | prev (a : ℕ)
  | ilt (a b : ℕ) | ieq (a b : ℕ) | imod2 (a : ℕ)
  | first | val (a : ℕ) | eqIdx (a b : ℕ)
  | read (addr : ℕ) | write (addr : ℕ)
  | alias | tag | project | move | branch
  | scaleIndex (a b : ℕ) | addIndex (a b : ℕ)
  | start | test (i n : ℕ) | advance (i : ℕ)

def Step.event : Step K → Event
  | .fzero => .fzero
  | .fone => .fone
  | .add _ _ => .add
  | .sub _ _ => .sub
  | .mul _ _ => .mul
  | .isZero _ => .isZero
  | .signed s => s.event
  | .le _ _ => .le
  | .bit _ => .bit
  | .izero => .izero
  | .next _ => .next
  | .prev _ => .prev
  | .ilt _ _ => .ilt
  | .ieq _ _ => .ieq
  | .imod2 _ => .imod2
  | .first => .first
  | .val _ => .val
  | .eqIdx _ _ => .eqIdx
  | .read _ => .read
  | .write _ => .write
  | .alias => .alias
  | .tag => .tag
  | .project => .project
  | .move => .move
  | .branch => .branch
  | .scaleIndex _ _ => .scaleIndex
  | .addIndex _ _ => .addIndex
  | .start => .start
  | .test _ _ => .test
  | .advance _ => .advance

def Step.fits (L : ℕ) : Step K → Prop
  | .signed s => s.fits L
  | .le a b => a.natAbs ≤ L ∧ b.natAbs ≤ L
  | _ => True

structure Report (K A : Type) where
  value : A
  steps : List (Step K)
  peak : ℕ

namespace Report

def erase (r : Report K A) : Execution A := ⟨r.value,r.steps.map Step.event,r.peak⟩

def Fits (L : ℕ) (r : Report K A) := ∀ s ∈ r.steps, s.fits L

def single (v : A) (step : Step K) : Report K A := ⟨v,[step],3⟩

theorem single_fits {v : A} {op : Step K} {L : ℕ} :
    (single v op).Fits L ↔ op.fits L := by simp [single,Fits]

theorem length (r : Report K A) : r.erase.trace.length = r.steps.length :=
  by simp [erase]

end Report
end FastLDMI.Audit.Matoya
