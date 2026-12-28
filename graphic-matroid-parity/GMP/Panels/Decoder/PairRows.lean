import GMP.Panels.Decoder.Written

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Targets := Array Bool × Array ℕ

def forestAt (q : Targets × ℕ) : Run (Targets × ℕ × ℕ) :=
  branch (Cost.read q.1.1 q.2 false)
    (fun _ =>
      Cost.bind (Cost.add q.2 1) fun x =>
      Cost.bind (Cost.mul 2 q.2) fun i =>
      Cost.bind (Cost.read q.1.2 i 0) fun y => ret (q.1,x,y))
    (fun _ => ret (q.1,0,0))

def extraAt (q : Targets × ℕ) : Run (Targets × ℕ × ℕ) :=
  branch (Cost.read q.1.1 q.2 false)
    (fun _ => ret (q.1,0,0))
    (fun _ =>
      Cost.bind (Cost.mul 2 q.2) fun i =>
      Cost.bind (Cost.add i 1) fun j =>
      Cost.bind (Cost.read q.1.2 i 0) fun x =>
      Cost.bind (Cost.read q.1.2 j 0) fun y => ret (q.1,x,y))

theorem forest_checked : Checked Bit (fill forestAt (0,0)) := by
  exact fill_checked (.pair .index .index) (by certify_cost) _

theorem extra_checked : Checked Bit (fill extraAt (0,0)) := by
  exact fill_checked (.pair .index .index) (by certify_cost) _

variable {S : Stroke p} {B : S.Pins} {src : Array ℕ}

def PinsOf (B : S.Pins) (src : Array ℕ) := ∀ x, src[2*x.val]? = some (B.origin x).val ∧
    src[2*x.val+1]? = some (B.dest x).val

theorem forest_spec (tree : Encodes b₀ S.tree) (pins : PinsOf B src) :
    let z := fill forestAt (0,0) (p,b₀,src)
    z.1.1 = (b₀,src) ∧ EdgesOf B.forest z.1.2 ∧ z.2 ≤ 3+p*15 := by
  apply indexed (k:=8) (g:=fun x => ((B.forest x).1.val,(B.forest x).2.val))
  intro i
  cases h : S.tree i <;>
    simp [forestAt,branch,Cost.read,Cost.bind,ret,tree.2 i,Cost.add,Cost.mul,h,(pins i).1,
      Stroke.Pins.forest]

theorem extra_spec (tree : Encodes b₀ S.tree) (pins : PinsOf B src) :
    let z := fill extraAt (0,0) (p,b₀,src)
    z.1.1 = (b₀,src) ∧ EdgesOf B.extra z.1.2 ∧ z.2 ≤ 3+p*17 := by
  apply indexed (k:=10) (g:=fun x => ((B.extra x).1.val,(B.extra x).2.val))
  intro i
  cases h : S.tree i <;>
    simp [extraAt,branch,Cost.read,Cost.bind,ret,tree.2 i,Cost.add,Cost.mul,h,(pins i).1,
      (pins i).2,Stroke.Pins.extra]

end GMP.Panels.Decoder

