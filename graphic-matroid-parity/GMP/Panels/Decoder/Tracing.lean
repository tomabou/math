import GMP.Panels.Decoder.Ownership

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev SortedEvents := ℕ × Array Bool × Array ℕ
abbrev WalkState := (SortedEvents × ℕ) × Array ℕ

def nextOwner (q : WalkState × ℕ) : Run ℕ :=
  Cost.bind (Cost.div q.2 2) fun x =>
  branch (Cost.read q.1.1.1.2.1 x false)
    (fun _ =>
      Cost.bind (Cost.mul 2 x) fun lo =>
      branch (Cost.eq lo q.2)
        (fun _ => Cost.add x 1)
        (fun _ => Cost.read q.1.2 lo 0))
    (fun _ => ret q.1.1.2)

def walkAt (i : ℕ) (q : WalkState) : Run WalkState :=
  Cost.bind (Cost.read q.1.1.2.2 i 0) fun e =>
  Cost.bind (nextOwner (q,e)) fun v =>
  Cost.edit ((q.1.1,v),q.2) e q.1.2

def trace (q : SortedEvents) : Run WalkState :=
  Cost.bind (Cost.extend q q.1 0) fun r =>
  let z : WalkState := ((r.1,0),r.2)
  loop z.1.1.1 walkAt z

theorem nextOwner_expr : Expr Bit nextOwner := by certify_cost

theorem trace_checked : Checked Bit Decoder.trace := by
  have body : Checked Bit (fun z : WalkState => loop z.1.1.1 walkAt z) := by
    certify_cost [nextOwner_expr]
  have mv : Move Bit (fun r : SortedEvents × Array ℕ => ((r.1,0),r.2)) := by certify_cost
  have init : Checked Bit (fun q : SortedEvents => Cost.extend q q.1 0) := by certify_cost
  have ok := Checked.pipe init (Checked.input mv body)
  exact ok

variable {S : Stroke p} {U : S.Timeline} {i : Fin (2*p)} {src idx : Array ℕ} {z : ℕ}

theorem nextOwner_spec (tree : Encodes b₀ S.tree) (idx : Array ℕ)
    (cursor : U.Cursor i.val z) (old : U.Owners i.val src) :
    let q := nextOwner ((((2*p,b₀,idx),z),src),address (U.pos i))
    U.Cursor (i.val+1) q.1 ∧ q.2 ≤ 9 := by
  obtain ⟨x,b,eq⟩ : ∃ x b, U.pos i = (x,b) := ⟨_,_,rfl⟩
  simp only [nextOwner,Cost.bind,Cost.div,eq,address_div,branch,Cost.read,
    tree.2 x,Option.getD_some]
  cases h : S.tree x
  · simp only [Bool.false_eq_true,ite_false,ret]
    exact ⟨Stroke.Timeline.cursor_off eq h cursor,by decide⟩
  cases b
  · simp only [ite_true,Cost.mul,Cost.eq,address_lo,decide_true,Cost.add]
    exact ⟨Stroke.Timeline.cursor_open eq h,by decide⟩
  simp only [ite_true,Cost.mul,Cost.eq,address_hi]
  simp only [show ¬2*x.val=2*x.val+1 by omega,decide_false,Bool.false_eq_true,ite_false]
  exact ⟨Stroke.Timeline.cursor_close eq h old,by decide⟩

end GMP.Panels.Decoder

