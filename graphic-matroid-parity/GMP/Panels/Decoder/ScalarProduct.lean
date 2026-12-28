import GMP.Panels.Decoder.Arithmetic

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev DotState := (ℕ × Registers × Registers) × Bit

def productAt (i : ℕ) (q : DotState) : Run DotState :=
  Cost.bind (Cost.read q.1.2.1 i 0) fun a =>
  Cost.bind (Cost.read q.1.2.2 i 0) fun b =>
  Cost.bind (fmul a b) fun c =>
  Cost.bind (fadd q.2 c) fun d => ret (q.1,d)

def dotLoop (s : DotState) := loop s.1.1 productAt s

def dot (q : ℕ × Registers × Registers) : Run ((Registers × Registers) × Bit) :=
  let r := dotLoop (q,0)
  ((r.1.1.2,r.1.2),r.2)

theorem dot_checked : Checked Bit dot := by
  have h : Checked Bit dotLoop := by certify_cost
  have mv : Move Bit (fun q : ℕ × Registers × Registers => (q,(0:Bit))) := by certify_cost
  have out : Move Bit (fun x : DotState => (x.1.2,x.2)) := by certify_cost
  have ok := Checked.input mv (Checked.output h out)
  exact ok

theorem dot_spec (hf : Bits f L) (hu : Bits u M) :
    let r := dot (p,L,M)
    r.1 = ((L,M),Fragment.score f u) ∧ r.2 ≤ 1+p*10 := by
  let z := fun i => f i * u i
  let P := fun i (s : DotState) => s = ((p,L,M),part z i)
  have init : P 0 ((p,L,M),0) := by simp [P,part_zero]
  have step (i) (hi : i < p) (s : DotState) (old : P i s) :
      P (i+1) (productAt i s).1 ∧ (productAt i s).2 ≤ 8 := by
    let k : Fin p := ⟨i,hi⟩
    rw [old]
    change P (k.val+1) (productAt k.val ((p,L,M),part z k.val)).1 ∧
      (productAt k.val ((p,L,M),part z k.val)).2 ≤ 8
    simp [P,productAt,part_next,Cost.bind,Cost.read,fmul,fadd,ret,hf.2 k,hu.2 k,z]
  obtain ⟨ok,cost⟩ := loop_bound P init step
  simp only [P,part_last] at ok
  simp only [dot,dotLoop,ok,Fragment.score]
  exact ⟨rfl,cost⟩

end GMP.Panels.Decoder
