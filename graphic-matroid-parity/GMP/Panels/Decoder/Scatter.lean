import GMP.Panels.Decoder.Indexed

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


def bump (q : (ℕ × Bit) × Registers) :=
  Cost.bind (Cost.read q.2 q.1.1 0) fun a =>
  Cost.bind (fadd a q.1.2) fun b => Cost.write q.2 q.1.1 b

theorem bump_checked : Checked Bit bump := by certify_cost

theorem bump_spec (hu : Bits u M) (i : Fin p) (b : Bit) :
    let z := bump ((i.val,b),M)
    Bits (fun j => u j + one i j * b) z.1 ∧ z.2 ≤ 5 := by
  simp only [bump,Cost.bind,Cost.read,fadd,hu.2 i,Option.getD_some,Cost.write]
  refine ⟨⟨by simp [hu.1],?_⟩,le_rfl⟩
  intro j
  by_cases eq : i=j
  · subst j
    simp [hu.1,one]
  simp [one,eq,hu.2 j,show i.val ≠ j.val from fun e => eq (Fin.ext e)]

abbrev Marks := ℕ × Edges × Registers
abbrev Scatter := Marks × Registers

def scatterAt (i : ℕ) (q : Scatter) : Run Scatter :=
  Cost.bind (Cost.read q.1.2.1 i (0,0)) fun e =>
  Cost.bind (Cost.read q.1.2.2 i 0) fun a =>
  Cost.bind (frame bump ((q.1,e.2,a),(e.1,a),q.2)) fun r =>
  frame bump (r.1.1,r.1.2,r.2)

def scatterInit (q : ℕ × Marks) : Run Scatter :=
  let z := Cost.extend q q.1 (0:Bit)
  ((z.1.1.2,z.1.2),z.2)

def scatterLoop (z : Scatter) := loop z.1.1 scatterAt z

def scatter (q : Marks) : Run Scatter :=
  Cost.bind (add q.1 1) fun n =>
  Cost.bind (scatterInit (n,q)) (fun z => scatterLoop z)

theorem scatter_checked : Checked Bit Decoder.scatter := by
  have init : Checked Bit scatterInit := by
    have h : Checked Bit (fun q : ℕ × Marks => Cost.extend q q.1 (0:Bit)) := by certify_cost
    have mv : Move Bit (fun q : (ℕ × Marks) × Registers => (q.1.2,q.2)) := by certify_cost
    have op := Checked.output h mv
    exact op
  have body : Checked Bit scatterLoop := by certify_cost [bump_checked]
  change Checked Bit Decoder.scatter
  certify_cost

end GMP.Panels.Decoder
