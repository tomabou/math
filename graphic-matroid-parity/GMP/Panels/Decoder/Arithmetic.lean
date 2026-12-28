import GMP.Panels.Decoder.Indexed

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


def addAt (q : (Registers × Registers) × ℕ) :=
  Cost.bind (Cost.read q.1.1 q.2 0) fun a =>
  Cost.bind (Cost.read q.1.2 q.2 0) fun b =>
  Cost.bind (fadd a b) fun c => ret (q.1,c)

def riseAt (q : (Edges × Registers) × ℕ) :=
  Cost.bind (Cost.read q.1.1 q.2 (0,0)) fun e =>
  Cost.bind (Cost.read q.1.2 e.1 0) fun a =>
  Cost.bind (Cost.read q.1.2 e.2 0) fun b =>
  Cost.bind (fadd a b) fun c => ret (q.1,c)

def singleAt (q : ℕ × ℕ) : Run (ℕ × Bit) :=
  branch (Cost.eq q.1 q.2) (fun _ => ret (q.1,1)) (fun _ => ret (q.1,0))

def flagAt (q : (ℕ × Array ℕ) × ℕ) : Run ((ℕ × Array ℕ) × Bit) :=
  Cost.bind (Cost.read q.1.2 q.2 0) fun v =>
  branch (Cost.eq q.1.1 v) (fun _ => ret (q.1,1)) (fun _ => ret (q.1,0))

def chordAt (q : (Array Bool × Registers) × ℕ) : Run ((Array Bool × Registers) × Bit) :=
  branch (Cost.read q.1.1 q.2 false)
    (fun _ => ret (q.1,0))
    (fun _ => Cost.bind (Cost.read q.1.2 q.2 0) fun a => ret (q.1,a))

theorem add_checked : Checked Bit (fill addAt 0) := by
  exact fill_checked .field (by certify_cost) _

theorem rise_checked : Checked Bit (fill riseAt 0) := by
  exact fill_checked .field (by certify_cost) _

theorem single_checked : Checked Bit (fill singleAt 0) := by
  exact fill_checked .field (by certify_cost) _

theorem flag_checked : Checked Bit (fill flagAt 0) := by
  exact fill_checked .field (by certify_cost) _

theorem chord_checked : Checked Bit (fill chordAt 0) := by
  exact fill_checked .field (by certify_cost) _

end GMP.Panels.Decoder

